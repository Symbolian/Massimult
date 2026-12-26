||| Enumerations as constructors. Idris compiles a data type whose constructors are
||| all nullary after erasure (`Bool`, `Ordering`, ...) to a `Bits8` tag, and a case
||| on it to a chain of tag tests (`Compiler.Opts.Constructor.enum`); every module's
||| definitions are stored that way. On engine Matrima a constructor and a case on
||| it are one rewrite, where a tag test is an `eqInt` and a case on its Bool. So
||| before the translation reads the definitions, the ones the program reaches are
||| compiled again with the enumerations' constructors left as constructors.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Enums

import Compiler.CaseOpts
import Compiler.Common
import Compiler.CompileExpr
import Compiler.Inline
import Compiler.Opts.ConstantFold
import Compiler.Opts.Identity
import Compiler.Opts.InlineHeuristics
import Core.Case.CaseBuilder
import Core.Case.CaseTree
import Core.CompileExpr
import Core.Context
import Core.Core
import Core.Env
import Core.LinearCheck
import Core.Metadata
import Core.Name
import Core.TT
import Core.Transform
import Core.UnifyState
import Data.List
import Data.Vect
import GeneratedData
import Idris.REPL.Opts
import Idris.Syntax
import Libraries.Data.NameMap
import TTImp.PartialEval

%default covering

isEnumFlag : DefFlag -> Bool
isEnumFlag (ConType (ENUM _)) = True
isEnumFlag _ = False

||| An enumeration's tag: what `enum` makes of a constructor (it picks the width by
||| the number of constructors).
isTag : Constant -> Bool
isTag (B8 _) = True
isTag (B16 _) = True
isTag (B32 _) = True
isTag _ = False

mutual
  ||| Whether `e` holds a constant that may be an enumeration's tag: the definitions
  ||| without one cannot hold a rewritten constructor or case, and are kept as stored.
  hasTag : CExp vars -> Bool
  hasTag (CLam _ _ b) = hasTag b
  hasTag (CLet _ _ _ v b) = hasTag v || hasTag b
  hasTag (CApp _ f as) = hasTag f || anyTag as
  hasTag (CCon _ _ _ _ as) = anyTag as
  hasTag (COp _ _ as) = anyTag (toList as)
  hasTag (CExtPrim _ _ as) = anyTag as
  hasTag (CForce _ _ e) = hasTag e
  hasTag (CDelay _ _ e) = hasTag e
  hasTag (CConCase _ sc alts d) =
    hasTag sc || any (\(MkConAlt _ _ _ _ b) => hasTag b) alts || maybe False hasTag d
  hasTag (CConstCase _ sc alts d) =
    hasTag sc || any (\(MkConstAlt c b) => isTag c || hasTag b) alts || maybe False hasTag d
  hasTag (CPrimVal _ c) = isTag c
  hasTag _ = False

  anyTag : List (CExp vars) -> Bool
  anyTag [] = False
  anyTag (e :: es) = hasTag e || anyTag es

defHasTag : CDef -> Bool
defHasTag (MkFun _ e) = hasTag e
defHasTag (MkError e) = hasTag e
defHasTag _ = False

mutual
  ||| The names `e` uses at run time, as `Compiler.Inline` records them.
  refsOf : NameMap Bool -> CExp vars -> NameMap Bool
  refsOf ds (CRef _ n) = insert n False ds
  refsOf ds (CLam _ _ b) = refsOf ds b
  refsOf ds (CLet _ _ _ v b) = refsOf (refsOf ds v) b
  refsOf ds (CApp _ f as) = refsOfAll (refsOf ds f) as
  refsOf ds (CCon _ n _ _ as) = refsOfAll (insert n False ds) as
  refsOf ds (COp _ _ as) = refsOfAll ds (toList as)
  refsOf ds (CExtPrim _ _ as) = refsOfAll ds as
  refsOf ds (CForce _ _ e) = refsOf ds e
  refsOf ds (CDelay _ _ e) = refsOf ds e
  refsOf ds (CConCase _ sc alts d) =
    foldl (\m, (MkConAlt n _ _ _ b) => refsOf (insert n False m) b)
          (refsOf (maybe ds (refsOf ds) d) sc) alts
  refsOf ds (CConstCase _ sc alts d) =
    foldl (\m, (MkConstAlt _ b) => refsOf m b) (refsOf (maybe ds (refsOf ds) d) sc) alts
  refsOf ds _ = ds

  refsOfAll : NameMap Bool -> List (CExp vars) -> NameMap Bool
  refsOfAll ds [] = ds
  refsOfAll ds (e :: es) = refsOfAll (refsOf ds e) es

||| Record the names `n`'s new definition uses: `getCompileData` collects the
||| definitions to compile by them, and a constructor that was a tag is one now.
updateRefs : {auto c : Ref Ctxt Defs} -> Name -> Core ()
updateRefs n = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact n (gamma defs)
    | Nothing => pure ()
  let Just (MkFun _ e) = compexpr gdef
    | _ => pure ()
  ignore $ addDef n ({ refersToRuntimeM := Just (refsOf empty e) } gdef)

mutual
  ||| The names a case tree mentions: its terms' references and the constructors its
  ||| alternatives match (`CaseTree.getRefs` leaves those out).
  treeNames : CaseTree vars -> List Name
  treeNames (Case _ _ _ alts) = concatMap altNames alts
  treeNames (STerm _ tm) = keys (getRefs (Resolved (-1)) tm)
  treeNames _ = []

  altNames : CaseAlt vars -> List Name
  altNames (ConCase n _ _ sc) = n :: treeNames sc
  altNames (DelayCase _ _ sc) = treeNames sc
  altNames (ConstCase _ sc) = treeNames sc
  altNames (DefaultCase sc) = treeNames sc

defNames : Def -> List Name
defNames (PMDef _ _ _ rt _) = treeNames rt
defNames _ = []

||| If `n` is a constructor of an enumeration, every constructor of its data type
||| loses the `ENUM` flag: `enum` rewrites a case only when all its alternatives
||| have it, and a constructor whenever it has it, so a type is all or nothing.
keepFamily : {auto c : Ref Ctxt Defs} -> Name -> Core ()
keepFamily n = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact n (gamma defs)
    | Nothing => pure ()
  when (any isEnumFlag (flags gdef)) $ do
    Just owner <- constructorOwner !(toFullNames n)
      | Nothing => unflag n
    Just tgdef <- lookupCtxtExact owner (gamma defs)
      | Nothing => unflag n
    case definition tgdef of
      TCon _ _ _ _ _ (Just cons) _ => traverse_ unflag cons
      _ => unflag n
  where
  unflag : Name -> Core ()
  unflag k = do
    defs <- get Ctxt
    Just g <- lookupCtxtExact k (gamma defs)
      | Nothing => pure ()
    when (any isEnumFlag (flags g)) $
      ignore $ addDef k ({ flags $= filter (not . isEnumFlag) } g)

||| The refs Idris's partial evaluator (`applySpecialise`) works in, beside the context.
Spec : Type
Spec = (Ref MD Metadata, Ref UST UState, Ref Syn SyntaxInfo, Ref ROpts REPLOpts)

||| A clause as `TTImp.ProcessDef.mkRunTime` hands it to the case builder: its
||| erased arguments erased (`linearCheck`), the `%transform` rules applied and its
||| right-hand side specialised (`applySpecialise`): a call of a `%spec` function is
||| a call of the copy Idris made for it, and a copy's own body is evaluated with the
||| copy's reduction limits (`spec`, its `PartialEval` flag).
erasedClause : {auto c : Ref Ctxt Defs} -> Spec -> FC -> Maybe (List (Name, Nat)) ->
               (vs ** (Env Term vs, Term vs, Term vs)) -> Core Clause
erasedClause (m, u, s, o) fc spec (_ ** (env, lhs, rhs)) = do
  lhs' <- linearCheck fc linear True env lhs
  rhs' <- applyTransforms env rhs
  rhs'' <- applySpecialise env spec rhs'
  rhs''' <- linearCheck fc linear True env rhs''
  pure (MkClause env lhs' rhs''')

||| For a function that does not cover all its inputs, the clause after the last that
||| matches anything and crashes, as `mkRunTime` adds it.
addErrorCase : FC -> Name -> List Clause -> List Clause
addErrorCase fc n [] = []
addErrorCase fc n [MkClause env lhs rhs] =
  [MkClause env lhs rhs,
   MkClause env (matchAny lhs)
     (apply fc (Ref fc Func (UN (Basic "prim__crash")))
        [Erased fc Placeholder, PrimVal fc (Str ("Unhandled input for " ++ show n ++ " at " ++ show fc))])]
  where
  matchAny : Term vars -> Term vars
  matchAny (App fc' f a) = App fc' (matchAny f) (Erased fc' Placeholder)
  matchAny tm = tm
addErrorCase fc n (x :: xs) = x :: addErrorCase fc n xs

||| The reduction limits of a function Idris made by specialising (`PartialEval`).
specOf : List DefFlag -> Maybe (List (Name, Nat))
specOf [] = Nothing
specOf (PartialEval ns :: _) = Just ns
specOf (_ :: fs) = specOf fs

||| `n`'s definition with its run-time case tree, built again from its clauses as
||| Idris's `mkRunTime` builds it: a `.ttc` keeps the compile-time tree and the
||| clauses, and reads the run-time tree back as `Unmatched`. Nothing for a function
||| this cannot rebuild.
runtimeDef : {auto c : Ref Ctxt Defs} -> Spec -> Name -> GlobalDef -> Core (Maybe Def)
runtimeDef refs n gdef = do
  let PMDef r cargs ct _ pats = definition gdef
    | _ => pure Nothing
  do
    let fc = location gdef
    clauses0 <- traverse (erasedClause refs fc (specOf (flags gdef))) pats
    let clauses = case gdef.totality.isCovering of
                    MissingCases _ => addErrorCase fc (fullname gdef) clauses0
                    _ => clauses0
    (rargs ** (rt, _)) <- getPMDef fc RunTime n (type gdef) clauses
    let Just Refl = scopeEq cargs rargs
      | Nothing => pure Nothing
    pure (Just (PMDef r rargs ct rt pats))

||| The walk of `enumsAsConstructors`: the definitions reachable at run time from the
||| queue, with each one that holds a tag rebuilt (`runtimeDef`). A rebuilt one is
||| followed by the names its new tree mentions, since the stored references are those
||| of the stored definition: it may call a case block that Idris had inlined. Left
||| with the first tagged definition that cannot be rebuilt.
rebuildReachable : {auto c : Ref Ctxt Defs} -> Spec ->
                   NameMap () -> List (Name, GlobalDef) -> List Name ->
                   Core (Either Name (List (Name, GlobalDef)))
rebuildReachable refs seen acc [] = pure (Right (reverse acc))
rebuildReachable refs seen acc (n :: rest) =
  case lookup n seen of
    Just _ => rebuildReachable refs seen acc rest
    Nothing => do
      let seen' = insert n () seen
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact n (gamma defs)
        | Nothing => rebuildReachable refs seen' acc rest
      if multiplicity gdef == erased then rebuildReachable refs seen' acc rest else do
        let tagged = case (definition gdef, compexpr gdef) of
                       (PMDef {}, Just cd) => defHasTag cd
                       _ => False
        if not tagged
          then do
            ns <- traverse toResolvedNames (keys (refersToRuntime gdef))
            rebuildReachable refs seen' acc (ns ++ rest)
          else do
            Just d <- runtimeDef refs n gdef
              | Nothing => pure (Left n)
            ns <- traverse toResolvedNames (defNames d)
            rebuildReachable refs seen' ((n, { definition := d } gdef) :: acc) (ns ++ rest)

||| Recompile the definitions reachable from `term` and `roots` with every enumeration's
||| constructors kept: the `ENUM` flag, which `enum` acts on, is taken off each
||| constructor of an enumeration they use, and each definition holding a tag gets its
||| run-time case tree back (`runtimeDef`), is compiled again and put through the
||| rounds of `Compiler.Inline.compileAndInlineAll`. The rest are left as stored. All
||| or nothing: if one tagged definition cannot be rebuilt, nothing changes and the
||| result names it. Only this run's context changes, not the build's files.
export
enumsAsConstructors : {auto c : Ref Ctxt Defs} -> Ref Syn SyntaxInfo ->
                      ClosedTerm -> List Name -> Core (Maybe Name)
enumsAsConstructors syn term roots = do
  m <- newRef MD (initMetadata (Virtual Interactive))
  u <- newRef UST initUState
  o <- newRef ROpts (defaultOpts Nothing (REPL InfoLvl) [])
  let termRefs = keys (getRefs (Resolved (-1)) term)
  Right rebuilt <- rebuildReachable (m, u, syn, o) empty [] !(traverse toResolvedNames (termRefs ++ roots))
    | Left n => Just <$> toFullNames n
  traverse_ (\(n, g) => addDef n g) rebuilt
  -- compiling a reference to a constructor, or a case on it, reads its flag
  traverse_ keepFamily (termRefs ++ concatMap (\(_, g) => defNames (definition g)) rebuilt)
  let tagged = map fst rebuilt
  traverse_ compileDef tagged
  traverse_ rewriteIdentityFlag tagged
  rounds 3 tagged
  traverse_ updateRefs tagged
  pure Nothing
  where
  rounds : Nat -> List Name -> Core ()
  rounds Z _ = pure ()
  rounds (S k) ns = do
    traverse_ inlineDef ns
    traverse_ mergeLamDef ns
    traverse_ caseLamDef ns
    traverse_ fixArityDef ns
    traverse_ inlineHeuristics ns
    traverse_ constantFold ns
    traverse_ setIdentity ns
    rounds k ns
