module LambdaBase.Transform

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors

import Data.List
import Data.SortedSet

import LambdaBase.Lang

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty

import Lib.Control.EitherSt
import Lib.Control.St
import Lib.Id
import Lib.Other
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default covering

listToLMTuple : Ann -> List Tm -> LMTuple
listToLMTuple ann [] = MkLMUnit
listToLMTuple ann (x :: xs) = MkLMTuple x (listToLMTuple ann xs)

freshVar : EitherSt CompilerError (Stream Id) Id
freshVar = EitherSt.do
  (x :: rest) <- get
  put rest
  pure x

freshVars : Nat -> EitherSt CompilerError (Stream Id) (List Id)
freshVars Z = EitherSt.pure []
freshVars (S k) = EitherSt.do
  v <- freshVar
  vs <- freshVars k
  pure (v :: vs)


mutual
    ||| Translates LambdaMachine to Lambda Base.
    ||| Respond with an error, if the LambdaMachine term contains anything but basic lambda vars, apps and abstractions.
    ||| E.g. Patterns, Let, Cases, ...
    ||| `knownFuncs` names distinct top-level functions (from a whole-program translation,
    ||| see `toLambdaBaseProgram`) that should be referenced via `LCall` rather than `LVar`.
    export
    toLambdaBaseK : SortedSet Id -> Tm -> List LBTm -> EitherSt CompilerError (Stream Id) LBTm
    toLambdaBaseK kf (TmAmbiguous {}) _ = error "toLambdaBase(TmAmbiguous): Not supposed to be here"
    toLambdaBaseK kf (TmUsing {}) _ = error "toLambdaBase(TmUsing): Not supposed to be here"
    toLambdaBaseK kf (TmDo {}) _ = error "toLambdaBase(TmDo): Not supposed to be here"
    toLambdaBaseK kf (TmIdiom {}) _ = error "toLambdaBase(TmIdiom): Not supposed to be here"
    toLambdaBaseK kf (TmBang {}) _ = error "toLambdaBase(TmBang): Not supposed to be here"
    toLambdaBaseK kf t@(TmLiteral ann _ _) _ = throw (Unexpected ann t)
    toLambdaBaseK kf (TmVar ann varId) spine =
        if contains varId kf
          then EitherSt.pure (app (LCall varId) spine)
          else EitherSt.pure (app (LVar varId) spine)
    toLambdaBaseK kf (TmSelect ann n) spine = EitherSt.pure (app (LSelect n) spine)
    toLambdaBaseK kf (TmPick ann n) spine = EitherSt.pure  (app (LSelect n) spine)
    toLambdaBaseK kf (TmHole ann holeId) spine = EitherSt.pure (app (LPrim (MkPrimHole holeId)) spine)
    toLambdaBaseK kf (TmPrim ann (MkPrimY a)) spine = EitherSt.pure (app (LY (cast a)) spine)
    -- Primitive data and primitive operations pass through as LPrim; the spine
    -- stays an ordinary LApp chain (saturation is the engines' business).
    toLambdaBaseK kf (TmPrim ann p@(MkPrimInt _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimDouble _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimStr _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@MkPrimWorld) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimPort _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimSocket _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimIOArray _ _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p@(MkPrimSTWorld _)) spine = EitherSt.pure (app (LPrim p) spine)
    toLambdaBaseK kf (TmPrim ann p) spine =
      if isPrimOp p
        then EitherSt.pure (app (LPrim p) spine)
        else error $ "Unexpected primitive in LambdaBase transform" ++ show p
    toLambdaBaseK kf (TmAbs ann (PatternVar ann2 varId) tm) spine = EitherSt.do
        tm' <- toLambdaBaseK kf tm []
        pure (app (LAbs varId tm') spine)
    toLambdaBaseK kf (TmAbs ann (PatternConstr ann2 constrId []) tm) spine = EitherSt.do
        tm' <- toLambdaBaseK kf tm []
        pure (app (LAbs constrId tm') spine)
    toLambdaBaseK kf t@(TmAbs ann (PatternConstr ann2 constrId patterns) tm) _ = throw (Unexpected ann2 t)
    toLambdaBaseK kf t@(TmAbs ann (PatternTuple ann2 _) _) _ = throw (Unexpected ann2 t)
    toLambdaBaseK kf t@(TmAbs ann (PatternArray ann2 _) _) _ = throw (Unexpected ann2 t)
    toLambdaBaseK kf (TmApp ann head arg) spine = EitherSt.do
        arg <- toLambdaBaseK kf arg []
        toLambdaBaseK kf head (arg :: spine)
    toLambdaBaseK kf (TmTuple ann tuple) spine = EitherSt.do
        tuple' <- toLambdaBaseTupleK kf tuple
        pure (app (LTuple tuple') spine)
    toLambdaBaseK kf t@(TmArray ann array) spine = EitherSt.do
        tuple <- toLambdaBaseArrayK kf array
        pure (app (LTuple tuple) spine)
    toLambdaBaseK kf tm@(TmIf ann {}) spine = throw (Unexpected ann tm)
    toLambdaBaseK kf (TmConstr ann constrId (Just idx) (Just arity)) spine = EitherSt.do
      let spineLen = length spine
      if spineLen < arity
        then do
          let missing = minus arity spineLen
          vars <- freshVars missing
          let spine' = spine ++ map LVar vars
          pure $ abs vars (LInj constrId idx (LTuple $ mkTuple spine'))
        else
          pure $ LInj constrId idx (LTuple $ mkTuple spine)
    toLambdaBaseK kf tm@(TmConstr ann constrId Nothing _) spine = throw (ConstructorIndexMissing ann tm)
    toLambdaBaseK kf tm@(TmConstr ann constrId _ Nothing) spine = throw (ConstructorIndexMissing ann tm)
    toLambdaBaseK kf tm@(TmCase ann scrutinee branches) spine = EitherSt.do
      scrutinee' <- toLambdaBaseK kf scrutinee []
      case branches of
        [MkCase _ (PatternTuple _ pats) rhs] => EitherSt.do
          patVars <- extractPatternVars tm pats
          v <- freshVar
          rhs' <- toLambdaBaseK kf rhs []
          rhs'' <- lift $ subst 0 v patVars rhs'
          pure (app (LApp (LAbs v rhs'') scrutinee') spine)
        [MkCase _ (PatternArray _ pats) rhs] => EitherSt.do
          patVars <- extractPatternVars tm pats
          v <- freshVar
          rhs' <- toLambdaBaseK kf rhs []
          rhs'' <- lift $ subst 0 v patVars rhs'
          pure (app (LApp (LAbs v rhs'') scrutinee') spine)
        _ => do
          branches' <- toLambdaBaseBranchesK kf tm (casesInCanonicalOrder branches)
          pure (app (LCase scrutinee' branches') spine)
    toLambdaBaseK kf t@(TmLet ann bindings tm) spine = throw (Unexpected ann t)

    extractPatternVar : Tm -> Pattern -> EitherSt CompilerError (Stream Id) Id
    extractPatternVar original (PatternVar ann x) = EitherSt.pure x
    extractPatternVar original (PatternConstr ann {}) = throw (Unexpected ann original)
    extractPatternVar original (PatternTuple ann _) = throw (Unexpected ann original)
    extractPatternVar original (PatternArray ann _) = throw (Unexpected ann original)

    extractPatternVars : Tm -> List Pattern -> EitherSt CompilerError (Stream Id) (List Id)
    extractPatternVars original = traverse (extractPatternVar original)

    subst : Nat -> Id -> List Id -> LBTm -> St (Stream Id) LBTm
    subst k v [] tm = St.pure tm
    subst k v (x :: xs) tm = St.do -- TODO:     vvv 1-based numbering of select?
      subst (S k) v xs !(replace tm [(x, LApp (LSelect (S k)) (LVar v))])

    toLambdaBaseBranchesK : SortedSet Id -> Tm -> List CaseExpression -> EitherSt CompilerError (Stream Id) LBBranches
    toLambdaBaseBranchesK kf original [] = EitherSt.pure MkLBNoBranches
    toLambdaBaseBranchesK kf original (MkCase ann (PatternConstr _ constrId pats) rhs :: branches) = EitherSt.do
      patVars <- extractPatternVars original pats
      v <- freshVar
      rhs <- toLambdaBaseK kf rhs []
      rhs <- lift $ subst 0 v patVars rhs
      branches <- toLambdaBaseBranchesK kf original branches
      pure (MkLBBranches (Just constrId) v rhs branches)
    toLambdaBaseBranchesK kf original (MkCase ann {} :: _) = throw (Unexpected ann original)

    mkTuple : List LBTm -> LBTuple
    mkTuple [] = MkLBUnit
    mkTuple (x :: xs) = MkLBTuple x (mkTuple xs)

    toLambdaBaseTupleK : SortedSet Id -> LMTuple -> EitherSt CompilerError (Stream Id) LBTuple
    toLambdaBaseTupleK kf MkLMUnit = pure MkLBUnit
    toLambdaBaseTupleK kf (MkLMTuple tm rest) = EitherSt.do
        tm' <- toLambdaBaseK kf tm []
        rest' <- toLambdaBaseTupleK kf rest
        pure (MkLBTuple tm' rest')

    toLambdaBaseArrayK : SortedSet Id -> LMArray -> EitherSt CompilerError (Stream Id) LBTuple
    toLambdaBaseArrayK kf MkLMEmpty = pure MkLBUnit
    toLambdaBaseArrayK kf (MkLMArray tm rest) = EitherSt.do
        tm' <- toLambdaBaseK kf tm []
        rest' <- toLambdaBaseArrayK kf rest
        pure (MkLBTuple tm' rest')

||| The existing single-term entry point, with no known top-level functions —
||| behaves exactly as before (`TmVar` always becomes `LVar`).
export
toLambdaBase : Tm -> List LBTm -> EitherSt CompilerError (Stream Id) LBTm
toLambdaBase = toLambdaBaseK empty

||| Flattens `MkMutual` groups so mutually-recursive top-level functions are treated
||| as ordinary siblings -- recursion between them is already resolved into `LY` by
||| `removeRecursionY` (one selector function per block), or kept as references between
||| the members by `removeRecursionYUnmerged`, which the `LCall`s below resolve.
flattenDecls : List Decl -> List Decl
flattenDecls [] = []
flattenDecls (MkMutual _ ds :: rest) = flattenDecls ds ++ flattenDecls rest
flattenDecls (d :: rest) = d :: flattenDecls rest

funcName : Decl -> Maybe Id
funcName (MkFunc _ _ _ (MkBind _ name [] _)) = Just name
funcName (MkFunc {}) = Nothing
funcName _ = Nothing

toLambdaBaseDecls : SortedSet Id -> List Decl -> EitherSt CompilerError (Stream Id) LBProgram
toLambdaBaseDecls kf [] = EitherSt.pure []
toLambdaBaseDecls kf (MkFunc _ _ _ (MkBind _ name [] rhs) :: rest) = EitherSt.do
    -- A function's own name is only ever self-referenced through the Y-combinator's
    -- self-binder (wrapWithY names it identically to the function itself), never a
    -- genuine call to a different function -- remove it from kf so toLambdaBaseK
    -- resolves those occurrences via ordinary lexical scoping (LVar) instead of a
    -- superfluous whole-program lookup (LCall).
    body <- toLambdaBaseK (delete name kf) rhs []
    others <- toLambdaBaseDecls kf rest
    pure (LambdaBase.Lang.MkFunc name body :: others)
toLambdaBaseDecls kf (_ :: rest) = toLambdaBaseDecls kf rest

||| Translates a whole (already-compiled) LambdaMachine program into a set of named,
||| non-inlined LambdaBase functions -- one per top-level `MkFunc` -- instead of
||| collapsing everything into a single term reachable from `main` (contrast with
||| `toLambdaBase`, which is what Step 8 of the pipeline still uses, unchanged).
|||
||| Expects `tp` to already have been run through steps 1-7 (unliterate, unpattern,
||| removeUnused, setConstructorIndex, removeRecursionY, removeLetExprs) --
||| i.e. the same `condTransformedProg` the existing single-term Step 8 consumes -- so
||| self/mutual recursion is already resolved into `LY` terms before any `LCall` is
||| synthesized. Reads decls from the synthetic `__COMP__` module (`getCompModule`),
||| the one module every other step actually keeps up to date, not `getAllDecls`.
export
toLambdaBaseProgram : Program -> Either CompilerError LBProgram
toLambdaBaseProgram tp =
  case getCompModule tp of
    Nothing => Left ProgrammMissing
    Just compModule =>
      let ds = flattenDecls compModule.decls
          knownFuncs = SortedSet.fromList (mapMaybe funcName ds)
      in map snd (toLambdaBaseDecls knownFuncs ds toLambdaBaseFreshVars)

mutual
    ||| Translates LambdaBase to LambdaMachine.
    export
    toLambdaMachine : LBTm -> Either CompilerError Tm
    toLambdaMachine t@(LVar varId) = pure (TmVar emptyAnn varId)
    -- A call is a reference to a top-level function name, which in LambdaMachine is
    -- itself just an ordinary `TmVar` -- the exact inverse of toLambdaBaseK's TmVar arm.
    toLambdaMachine (LCall varId) = pure (TmVar emptyAnn varId)
    toLambdaMachine (LSelect n) = Prelude.pure (TmSelect emptyAnn n)
    toLambdaMachine t@(LAbs varId tm) = Prelude.do
        tm' <- toLambdaMachine tm
        pure (TmAbs emptyAnn (PatternVar emptyAnn varId) tm')
    toLambdaMachine (LApp tml tmr) = Prelude.do
        tml' <- toLambdaMachine tml
        tmr' <- toLambdaMachine tmr
        pure (TmApp emptyAnn tml' tmr')
    toLambdaMachine (LTuple tuple) = Prelude.do
        tuple' <- toLambdaMachineTuple tuple
        pure (TmTuple emptyAnn tuple')
    toLambdaMachine (LPrim p) = pure (TmPrim emptyAnn p)
    toLambdaMachine (LY a)    = pure (TmPrim emptyAnn (MkPrimY (cast a)))
    toLambdaMachine (LInj constrId idx (LTuple term)) = Prelude.do
      args <- traverse toLambdaMachine (toList term)
      pure $ app (TmConstr emptyAnn constrId (Just idx) (Just (length args))) args --TODO YUP is this the right assumption?
    toLambdaMachine (LInj constrId _ term) = Left (OtherError emptyAnn "toLambdaMachine: encountered a non-canonical Inj!")
    toLambdaMachine (LCase {}) = Left (OtherError emptyAnn "toLambdaMachine: encountered a case expression (not supported)!")

    toLambdaMachineTuple : LBTuple -> Either CompilerError LMTuple
    toLambdaMachineTuple MkLBUnit = pure MkLMUnit
    toLambdaMachineTuple (MkLBTuple tm rest) = Prelude.do
        tm' <- toLambdaMachine tm
        rest' <- toLambdaMachineTuple rest
        pure (MkLMTuple tm' rest')
