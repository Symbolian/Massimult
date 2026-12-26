
module LambdaMachine.Compile.Patterns

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables
import LambdaMachine.Compile.PatternMatching
import LambdaMachine.Compile.Coverage
import LambdaMachine.Compile.Substitute

import Control.Monad.State.State

import Data.List
import Data.SortedMap
import Data.SortedSet
import Data.Stream

import LambdaMachine.Annotation
import LambdaMachine.Check
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types

import Lib.Extension.Data.String
import Lib.Id
import Lib.Other
%default covering


missingConstructors : Ann -> TypeEnv -> List ConstrId -> Either CompilerError (List ConstrId)
missingConstructors ann tenv (hc::tc) =
  let scheme = schemes tenv
  in case lookup hc scheme of
    Just (Forall vars ty) =>
      let resultType = resultTy ty
          constructorIds = filter (\ id => case unpack (getUnqualified id) of
                                              [] => False
                                              (c :: _) => isUpper c) (keys scheme)
          constructors = filter (\ id => case lookup id scheme of
                                     Just (Forall _ ty') => resultTy ty' == resultType
                                     Nothing => False) -- should never happen
                                constructorIds
          diff1 = (hc::tc) \\ constructors
          diff2 = constructors \\ (hc::tc)
      in case diff1 of
          [] => pure diff2
          (hd::tl) => Left (UnknownConstructor ann hd)
    Nothing => Left (UnknownConstructor ann hc)
missingConstructors ann tenv [] = error "Patterns>>missingConstructors: called with empty constructors"

-- Helpers for structural (tuple/array) pattern expansion in unpatternBinding

firstTupleArity : List Pattern -> Nat
firstTupleArity [] = 0
firstTupleArity (PatternTuple _ ps :: _) = length ps
firstTupleArity (_ :: rest) = firstTupleArity rest

firstArrayArity : List Pattern -> Nat
firstArrayArity [] = 0
firstArrayArity (PatternArray _ ps :: _) = length ps
firstArrayArity (_ :: rest) = firstArrayArity rest

-- Expand a binding's head structural pattern into component sub-patterns.
-- isTuple = True for tuples (TmSelect), False for arrays (TmPick).
expandStructural : VarId -> List VarId -> Bool -> Binding -> Binding
expandStructural hv newVars isTuple (MkBind ann varId (PatternTuple _ ps :: tailPats) tm) =
  MkBind ann varId (ps ++ tailPats) tm
expandStructural hv newVars isTuple (MkBind ann varId (PatternArray _ ps :: tailPats) tm) =
  MkBind ann varId (ps ++ tailPats) tm
expandStructural hv newVars isTuple (MkBind ann varId (PatternVar _ x :: tailPats) tm) =
  MkBind ann varId (map (\vi => PatternVar emptyAnn vi) newVars ++ tailPats) (substitute x (TmVar emptyAnn hv) tm)
expandStructural _ _ _ b = b

-- Build projection let-bindings: let vi = '(i+1) hv or #(i+1) hv
mkProjBindings : Bool -> Nat -> List VarId -> VarId -> List Binding
mkProjBindings _ _ [] _ = []
mkProjBindings isTuple i (vi :: vis) hv =
  let proj = if isTuple
               then TmApp emptyAnn (TmSelect emptyAnn (i + 1)) (TmVar emptyAnn hv)
               else TmApp emptyAnn (TmPick emptyAnn (i + 1)) (TmVar emptyAnn hv)
  in MkBind emptyAnn vi [] proj :: mkProjBindings isTuple (i + 1) vis hv

wrapProjLet : VarId -> List VarId -> Bool -> Tm -> Tm
wrapProjLet hv [] _ body = body
wrapProjLet hv newVars isTuple body =
  TmLet emptyAnn (mkProjBindings isTuple 0 newVars hv) body


mutual
  ||| This basically wraps the recursive call to match for the constructor case
  unpatternCase : TypeEnv -> List VarId -> (Stream VarId, List CaseExpression) -> (ConstrId, List (Id, List Pattern, Binding)) ->
                          Either CompilerError (Stream VarId, List CaseExpression)
  unpatternCase tenv (hv::tv) (stv,acc) (id, caseList) =
    case caseList of
      [] => error "Patterns>>unpatternCase: impossible empty caseList"
      (hdId, hdPatterns, hBinding) :: tlCaseList =>
        let patternLength = length hdPatterns
            newVars = take patternLength stv
            newStream = drop patternLength stv
            vars' = newVars ++ tv
            bindings' = map adoptBinding caseList
        in do
          body <- assert_total $ unpatternBinding tenv newStream vars' bindings'
          pure (newStream, MkCase emptyAnn (PatternConstr emptyAnn id (map (\vi => PatternVar emptyAnn vi) newVars)) body :: acc)
    where
      adoptBinding : (Id, List Pattern, Binding) -> Binding
      adoptBinding (_, newPatterns, MkBind ann varId (hdPattern :: tailPatterns) tm) =
        MkBind ann varId (newPatterns ++ tailPatterns) tm
      adoptBinding (_, newPatterns, MkBind ann varId [] tm) = error "Patterns>>adoptBinding: impossible empty"
  unpatternCase tenv [] (stv,acc) (id, caseList) = error ("Patterns>>unpatternCase: impossible empty")

  ||| Simple pattern matching compiler Algorithm from SJP
  ||| @ tenv typing environment
  ||| @ svars stream of free variables
  ||| @ vars variables list, the length needs to be equal to patterns length
  ||| @ bindings list of bindings
  unpatternBinding :
       (tenv : TypeEnv)
    -> (svars : Stream VarId)
    -> (vars: List VarId)
    -> (bindings: List Binding)
    -> Either CompilerError Tm
  unpatternBinding tenv stv (hv::tv) bindings@(bh::bt) =
    case bh of
      MkBind ann varId p tm =>
        let bindingsLength = length bindings
            patternLength = length p
            patterns = map getPattern bindings
            terms = map getTerm bindings
        in if not (all (\e => length e == patternLength) patterns)
              then Left (PatternSizeDiffers ann)
              else
                if not (length (hv::tv) == patternLength)
                  then error ("Patterns>>unpatternBinding: wrong var ids size. vars " ++ show (hv::tv) ++ " patterns " ++ show patterns)
                  else
                    let headPatterns = mapMaybe head' patterns
                    in case headPatterns of
                      [] => error "Patters>>unpatternBinding: impossible1"
                      hp::thp =>
                        if all (== True) (map isVarPattern headPatterns)
                          then
            -- variable case
                            let vt : List (Id,Binding) =
                                              zip (map (\pv => case pv of
                                                                  PatternVar _ varId => varId
                                                                  PatternConstr _ _ _ => error "Patterns>>unpatternBinding: impossible2"
                                                                  PatternTuple _ _ => error "Patterns>>unpatternBinding: impossible2-tuple"
                                                                  PatternArray _ _ => error "Patterns>>unpatternBinding: impossible2-array")
                                                      (hp::thp))
                                                  bindings
                                bindings' = map (\(v,bind) => case bind of
                                              (MkBind ann varId (hp::tp) t) => MkBind ann varId tp (substitute v (TmVar emptyAnn hv) t)
                                              _ => error "Patterns>>unpatternBinding: impossible3") vt
                            in unpatternBinding tenv stv tv bindings'
                          else
                -- constructory case
                -- Check that all constructors are present
                -- Check that it is not mixed with variables or handle this case
                            if all (== True) (map isConstrPattern headPatterns)
                              then
                                let const : List (Id, List Pattern, Binding) =
                                      mapMaybe  (\ (pattern,b) => case pattern of
                                                                      PatternConstr ann id patterns => Just (id,patterns,b)
                                                                      PatternVar _ _ => Nothing
                                                                      PatternTuple _ _ => Nothing
                                                                      PatternArray _ _ => Nothing) (zip headPatterns bindings)
                                    constructors = nub (map fst const)
                                    constructorGroups : List (Id, List (Id, List Pattern, Binding)) = map (\ c =>
                                                                    let consts = filter (\(id,ps) => id == c) const
                                                                    in (c,consts)) constructors
                                in do
                                  missing <- missingConstructors ann tenv constructors
                                  case missing of
                                    [] => do
                                      (stv', caseExpressions) <- foldlM (unpatternCase tenv (hv::tv)) (stv,[]) constructorGroups
                                      pure (TmCase emptyAnn (TmVar emptyAnn hv) (reverse caseExpressions))
                                    l => Left (ConstructorsMissing ann l)
                              else
                -- structural tuple case: all head patterns are PatternTuple (same arity) or PatternVar
                                if any isTuplePattern headPatterns
                                  then
                                    let tupleArity = firstTupleArity headPatterns
                                        newVars = take tupleArity stv
                                        newStream = drop tupleArity stv
                                        vars' = newVars ++ tv
                                        bindings' = map (expandStructural hv newVars True) bindings
                                    in do
                                      body <- unpatternBinding tenv newStream vars' bindings'
                                      pure (wrapProjLet hv newVars True body)
                                  else
                -- structural array case: all head patterns are PatternArray (same arity) or PatternVar
                                    if any isArrayPattern headPatterns
                                      then
                                        let arrayArity = firstArrayArity headPatterns
                                            newVars = take arrayArity stv
                                            newStream = drop arrayArity stv
                                            vars' = newVars ++ tv
                                            bindings' = map (expandStructural hv newVars False) bindings
                                        in do
                                          body <- unpatternBinding tenv newStream vars' bindings'
                                          pure (wrapProjLet hv newVars False body)
                                      else
                -- Mixture rule: variable clauses act as catch-all for missing constructors.
                -- Expand each variable clause into explicit constructor bindings for
                -- every constructor not already covered, then delegate to the all-constructor path.
                                        let constrPairsHP = filter (isConstrPattern . fst) (zip headPatterns bindings)
                                            varPairsHP    = filter (isVarPattern   . fst) (zip headPatterns bindings)
                                            const2 = mapMaybe (\ (p, b) => case p of
                                                                               PatternConstr _ cid cps => Just (cid, cps, b)
                                                                               _ => Nothing) constrPairsHP
                                            constructors2 = nub (map fst const2)
                                            consumeVarHead : Binding -> Binding
                                            consumeVarHead (MkBind ann2 varId2 (PatternVar _ vid :: rest) tm2) =
                                              MkBind ann2 varId2 rest (substitute vid (TmVar emptyAnn hv) tm2)
                                            consumeVarHead b = b
                                            varBindings' = map consumeVarHead (map snd varPairsHP)
                                        in do
                                          missing <- missingConstructors ann tenv constructors2
                                          let expandForConstr : Id -> List Binding
                                              expandForConstr constrId =
                                                let arity = case lookup constrId (schemes tenv) of
                                                               Nothing => 0
                                                               Just (Forall _ ty) => cast (typeArity ty)
                                                    dummyVars = take arity stv
                                                    dummyPats = map (\v => PatternVar emptyAnn v) dummyVars
                                                    newHead = PatternConstr emptyAnn constrId dummyPats
                                                in map (\(MkBind ann3 varId3 rest3 tm3) =>
                                                          MkBind ann3 varId3 (newHead :: rest3) tm3) varBindings'
                                          let expandedBindings = concatMap expandForConstr missing
                                              allBindings = map snd constrPairsHP ++ expandedBindings
                                              allHeadPats = mapMaybe (head' . getPattern) allBindings
                                              allConst = mapMaybe (\ (p, b) => case p of
                                                                                   PatternConstr _ cid2 cps2 => Just (cid2, cps2, b)
                                                                                   _ => Nothing) (zip allHeadPats allBindings)
                                              allConstructors = nub (map fst allConst)
                                              allConstructorGroups = map (\ c => (c, filter (\ (cid3,_,_) => cid3 == c) allConst)) allConstructors
                                          (stv', caseExpressions) <- foldlM (unpatternCase tenv (hv::tv)) (stv, []) allConstructorGroups
                                          pure (TmCase emptyAnn (TmVar emptyAnn hv) (reverse caseExpressions))
  unpatternBinding tenv stv [] [(MkBind ann varId p tm)] = pure tm
  unpatternBinding tenv stv vars bindings = error ("Patters>>unpatternBinding: impossible2 vars " ++ show vars ++ " bindings " ++ show bindings)


||| Unpatterns a function definition by calling unpatternBinding
||| @ id is the name of all decls
||| @ decls are all wrapped functions
partial
unpatternFunc : TypeEnv -> (id : Id) -> (decls: List Decl) -> Either CompilerError Decl
unpatternFunc tenv id decls@(bh::bt) =
  case bh of
    MkFunc ann1 arity mbT (MkBind ann2 varId p _) =>
      let svars = mvarIds
          vars = take (length p) svars
          newSVars = drop (length p) svars
          bindings = mapMaybe getBinding decls
      in do
          term <- unpatternBinding tenv newSVars vars bindings
          let term' = foldl (\ tm, id => TmAbs emptyAnn (PatternVar emptyAnn id) tm) term (reverse vars)
          pure (MkFunc ann1 arity mbT (MkBind ann2 varId [] term'))
    MkData _ _ => error "Patters>>unpatternFunc: impossible1"
unpatternFunc tenv id [] = error "Patterns>>unpatternFunc: impossible2"

mutual
 partial
 unpatternMutual : TypeEnv -> Decl -> Either CompilerError Decl
 unpatternMutual tenv (MkMutual ann decls) = Prelude.do
   decls' <- unpatternDecls tenv decls
   pure (MkMutual ann decls')
 unpatternMutual _ _ = assert_total $ idris_crash "impossible unpatternMutual"

 ||| Fold through decls. Collects consecutive functions to call unpatternFunc,
 ||| when all definitions are provided (a different definition appears)
 partial
 unpatternDecl : TypeEnv -> (Maybe (Id, List Decl), List Decl) -> Decl
                 -> Either CompilerError (Maybe (Id, List Decl), List Decl)
 unpatternDecl tenv (Nothing,res) d@(MkData _ _) = Prelude.pure (Nothing, d :: res)
 unpatternDecl tenv (Just (id, fdecls),res) d@(MkData _ _) = Prelude.do
   funcDecl <- unpatternFunc tenv id (reverse fdecls)
   pure (Nothing, d :: funcDecl :: res)
 unpatternDecl tenv (Nothing,res) f@(MkFunc a1 arity mbT (MkBind a2 varId patterns term)) =
   Prelude.pure (Just (varId,[f]), res)
 unpatternDecl tenv (Just (id,fdecls),res) f@(MkFunc a1 arity mbT (MkBind a2 varId patterns term)) =
   if id == varId
     then Prelude.pure (Just (id, f :: fdecls), res)
     else Prelude.do
       funcDecl <- unpatternFunc tenv id (reverse fdecls)
       pure (Just (varId,[f]), funcDecl :: res)
 unpatternDecl tenv (Nothing,res) ft@(MkFuncType _ _ _) = Prelude.pure (Nothing, ft :: res)
 unpatternDecl tenv (Just (id,fdecls),res) ft@(MkFuncType _ _ _) = Prelude.do
   funcDecl <- unpatternFunc tenv id (reverse fdecls)
   pure (Nothing, ft :: funcDecl :: res)
 unpatternDecl tenv (Nothing,res) m@(MkMutual ann decls) = Prelude.do
   unpatternM <- unpatternMutual tenv m
   pure (Nothing, unpatternM :: res)
 unpatternDecl tenv (Just (id,fdecls),res) m@(MkMutual ann decls) = Prelude.do
   funcDecl <- unpatternFunc tenv id (reverse fdecls)
   unpatternM <- unpatternMutual tenv m
   pure (Nothing, unpatternM :: funcDecl :: res)

 partial
 unpatternDecls : TypeEnv -> List Decl -> Either CompilerError (List Decl)
 unpatternDecls tenv decls = do
   res <- foldlM (unpatternDecl tenv) (Nothing,[]) decls
   decls' <- case res of
               (Nothing, decls') => Right $ reverse decls'
               (Just (id,fdecls), decls') => do
                  lastDecl <- unpatternFunc tenv id (reverse fdecls)
                  Right $ reverse (lastDecl :: decls')
   pure decls'

partial
unpatternModule : TypeEnv -> Module -> Either CompilerError Module
unpatternModule tenv (MkModule ann name imps decls) = do
  res <- foldlM (unpatternDecl tenv) (Nothing,[]) decls
  decls' <- case res of
    (Nothing, decls') => Right $ reverse decls'
    (Just (id,fdecls), decls') => do
      lastDecl <- unpatternFunc tenv id (reverse fdecls)
      Right $ reverse (lastDecl :: decls')
  pure (MkModule ann name imps decls')


||| Replace all patterns in a program, with simple case expressions.
||| Simple case expressions only match on single constructors.
||| This is valid for:
||| 1. Top level function definitions
||| 2. Let definitions
||| 3. Lambda definitons
||| Checks as well for completeness and unreachable code, and returns an Error
||| if it find this
partial
unpatternTop : TypeEnv -> Program -> Either CompilerError Program
unpatternTop tenv prog@(MkProgram ann mainModuleName modules)  = do
   modules' <- traverse (\mod => if mod.name == compModuleNamespace
     then unpatternModule tenv mod
     else pure mod) modules
   pure (MkProgram ann mainModuleName modules')

--- === UNpatternLet

||| Unpatterns a function definition in a let expression by calling unpatternBinding
||| @ id is the name of all decls
||| @ binds are all wrapped functions
unpatternLetFunc : TypeEnv -> (svars : Stream VarId) -> (id : Id) -> (binds: List Binding) -> Either CompilerError (Stream VarId, Binding)
unpatternLetFunc tenv svars id binds@(bh::bt) =
  case bh of
    (MkBind ann2 varId p _) =>
      let vars = take (length p) svars
          newSVars = drop (length p) svars
      in do
          term <- unpatternBinding tenv newSVars vars binds
          let term' = foldl (\ tm, id => TmAbs emptyAnn (PatternVar emptyAnn id) tm) term (reverse vars)
          pure (newSVars, MkBind ann2 varId [] term')
unpatternLetFunc tenv svars id [] = error "Patters>>unpatternLetFunc: impossible2"

||| Fold through decls. Collects consecutive functions to call unpatternFunc,
||| when all definitions are provided (a different definition appears)
unpatternLetBind : TypeEnv -> (Stream VarId, Maybe (Id, List Binding), List Binding) -> Binding ->
                      Either CompilerError (Stream VarId, Maybe (Id, List Binding), List Binding)
unpatternLetBind tenv (svars, Nothing,res) b@(MkBind a2 varId patterns term) =
  pure (svars, Just (varId,[b]), res)
unpatternLetBind tenv (svars, Just (id,binds),res) b@(MkBind a2 varId patterns term) =
  if id == varId
    then pure (svars, Just (id, b :: binds), res)
    else do
      (svars', newBind) <- unpatternLetFunc tenv svars id (reverse binds)
      pure (svars', Just (varId,[b]), newBind :: res)

unpatternLetBindings : TypeEnv -> (svars : Stream VarId) -> List Binding -> Either CompilerError (Stream VarId, List Binding)
unpatternLetBindings tenv svars bindings = do
  (svars', condLast, bindings') <- foldlM (unpatternLetBind tenv) (svars, Nothing,[]) bindings
  case condLast of
    Nothing => pure (svars', reverse bindings')
    Just (id,bindings2) => do
      (svars'', lastBind) <- unpatternLetFunc tenv svars' id (reverse bindings2)
      pure (svars'', reverse (lastBind :: bindings'))

simplifyCase' : (svars : Stream VarId) -> List (VarId,Pattern) ->  Tm -> Either CompilerError (Stream VarId, Tm)
simplifyCase' svars [] tm = pure (svars,tm)
simplifyCase' svars ((varId,pattern) :: tail) tm = do
  (svars', tm') <- simplifyCase' svars tail tm
  pure (svars', TmCase emptyAnn (TmVar emptyAnn varId) [MkCase emptyAnn pattern tm'])

simplifyCase : (svars : Stream VarId) -> CaseExpression -> Either CompilerError (Stream VarId, CaseExpression)
simplifyCase svars c@(MkCase ann (PatternVar ann2 varId) tm) = pure (svars,c)
simplifyCase svars c@(MkCase ann (PatternConstr ann2 constrId patterns) tm) =
  if all (== True) (map isVarPattern patterns)
    then pure (svars,c)
    else
      let toReplace = filter (not  . isVarPattern) patterns
          varPatterns = zip (take (length toReplace) svars) toReplace
          (svars', newPatterns) = foldl foldf (svars, []) patterns
      in do
        (svars'', newTerm) <- simplifyCase' svars' varPatterns tm
        pure (svars'', MkCase ann (PatternConstr ann constrId (reverse newPatterns)) newTerm)

   where foldf : (Stream VarId, List Pattern) -> Pattern -> (Stream VarId, List Pattern)
         foldf (vars, ps) pattern = if isVarPattern pattern
           then (vars, pattern :: ps)
           else (tail vars, (PatternVar ann (head vars)) :: ps)
simplifyCase svars c@(MkCase ann (PatternTuple _ _) _) = pure (svars, c)
simplifyCase svars c@(MkCase ann (PatternArray _ _) _) = pure (svars, c)

unpatternAbs : (svars : Stream VarId) -> Pattern -> Tm -> Either CompilerError (Stream VarId, Pattern, Tm)
unpatternAbs svars p@(PatternVar ann varId) term =  pure (svars, p, term)
unpatternAbs svars p@(PatternConstr ann constrId patterns) term =
  let newVar = head svars
      newSVars = tail svars
  in do
    (svars'',ce) <- simplifyCase newSVars (MkCase emptyAnn p term)
    pure (svars'', PatternVar ann newVar, TmCase emptyAnn (TmVar emptyAnn newVar) [ce])
unpatternAbs svars p@(PatternTuple ann ps) term =
  let newVar  = head svars
      svars1  = tail svars
      (svars2, ps', body') = simplifyTupleSubs svars1 ps term
  in pure (svars2, PatternVar ann newVar,
           TmCase emptyAnn (TmVar emptyAnn newVar) [MkCase emptyAnn (PatternTuple ann ps') body'])
  where
    -- Replace non-var sub-patterns with fresh vars, wrapping body in nested single-branch cases.
    simplifyTupleSubs : Stream VarId -> List Pattern -> Tm -> (Stream VarId, List Pattern, Tm)
    simplifyTupleSubs sv [] body = (sv, [], body)
    simplifyTupleSubs sv (p :: rest) body =
      let (sv', rest', body') = simplifyTupleSubs sv rest body
      in case p of
           PatternVar _ _ => (sv', p :: rest', body')
           _ => let v = head sv'
                in (tail sv', PatternVar emptyAnn v :: rest',
                    TmCase emptyAnn (TmVar emptyAnn v) [MkCase emptyAnn p body'])
unpatternAbs svars p@(PatternArray ann ps) term =
  let newVar = head svars
      newSVars = tail svars
  in pure (newSVars, PatternVar ann newVar, TmCase emptyAnn (TmVar emptyAnn newVar) [MkCase emptyAnn p term])

caseExpressionToBinding : Id -> CaseExpression -> Binding
caseExpressionToBinding caseId (MkCase ann pattern tm) =
  MkBind ann caseId [pattern] tm

caseHasDuplicateConstructors : List CaseExpression -> Bool
caseHasDuplicateConstructors cases =
  let ctorIds = mapMaybe getCtorId cases in
  length ctorIds /= length (nub ctorIds)
  where
    getCtorId : CaseExpression -> Maybe Id
    getCtorId (MkCase _ (PatternConstr _ constrId _) _) = Just constrId
    getCtorId (MkCase _ (PatternVar _ _) _) = Nothing
    getCtorId (MkCase _ (PatternTuple _ _) _) = Nothing
    getCtorId (MkCase _ (PatternArray _ _) _) = Nothing

-- A case on tuples or arrays that the branch-wise lowering cannot take: it reads one tuple or
-- array branch of variables (a variable branch after it is subsumed), so several structural
-- branches, or one with a constructor inside, go through the clause compiler instead.
caseNeedsStructuralSplit : List CaseExpression -> Bool
caseNeedsStructuralSplit cases =
  let pats = map casePattern cases
      isStructural = \p => isTuplePattern p || isArrayPattern p
      structural = filter isStructural pats
      others = filter (not . isStructural) pats in
  case structural of
    [] => False
    [p] => not (all isVarPattern (subPatterns p)) || any (not . isVarPattern) others
    _ => True
  where
    casePattern : CaseExpression -> Pattern
    casePattern (MkCase _ p _) = p
    subPatterns : Pattern -> List Pattern
    subPatterns (PatternTuple _ ps) = ps
    subPatterns (PatternArray _ ps) = ps
    subPatterns _ = []

-- The scrutinee behind the variable the clause compiler matched on: substituted where the
-- variable occurs once (a case tree reads it once), bound once where the projections of a
-- tuple read it several times and it is not a variable itself.
bindScrutinee : VarId -> Tm -> Tm -> Tm
bindScrutinee caseVar tm@(TmVar _ _) body = substitute caseVar tm body
bindScrutinee caseVar tm body =
  if count (== caseVar) (freeVariables [] body) <= 1
    then substitute caseVar tm body
    else TmLet emptyAnn [MkBind emptyAnn caseVar [] tm] body

mutual
  unpatternLetCaseLowered : (Stream VarId, List CaseExpression, List CaseExpression) -> CaseExpression -> Either CompilerError (Stream VarId, List CaseExpression, List CaseExpression)
  unpatternLetCaseLowered (svars, rawAcc, simplifiedAcc) loweredCase@(MkCase ann pattern tm) = do
    (svars', ce) <- simplifyCase svars loweredCase
    pure (svars', loweredCase :: rawAcc, ce :: simplifiedAcc)

  unpatternLetCase : TypeEnv -> (Stream VarId, List CaseExpression, List CaseExpression) -> CaseExpression ->  Either CompilerError (Stream VarId, List CaseExpression, List CaseExpression)
  unpatternLetCase tenv (svars, rawAcc, simplifiedAcc) (MkCase ann pattern tm) = do
    (svars', tm') <- assert_total $ unpatternLet tenv svars tm
    unpatternLetCaseLowered (svars', rawAcc, simplifiedAcc) (MkCase ann pattern tm')

  unpatternLetList : TypeEnv -> (svars : Stream VarId) -> List Tm -> Either CompilerError (Stream VarId, List Tm)
  unpatternLetList tenv svars [] = pure (svars, [])
  unpatternLetList tenv svars (tm :: tms) = do
    (svars', tms') <- unpatternLetList tenv svars tms
    (svars'', tm') <- unpatternLet tenv svars' tm
    pure (svars'', tm' :: tms')

  unpatternLet : TypeEnv -> (svars : Stream VarId) -> Tm -> Either CompilerError (Stream VarId, Tm)
  unpatternLet tenv svars (TmLet ann bindings tm) = do
    (svars',bindings') <- unpatternLetBindings tenv svars bindings
    (svars'', tm') <- unpatternLet tenv svars' tm
    pure (svars'', TmLet ann bindings' tm')
  unpatternLet tenv svars t@(TmVar _ _) = pure (svars, t)
  unpatternLet tenv svars t@(TmSelect ann n) = pure (svars, t)
  unpatternLet tenv svars t@(TmPick ann n) = pure (svars, t)
  unpatternLet tenv svars t@(TmHole _ _) = pure (svars, t)
  unpatternLet tenv svars (TmAbs a1 (PatternVar a2 vid) tm) = do
    (svars', tm') <- unpatternLet tenv svars tm
    pure (svars', TmAbs a1 (PatternVar a2 vid) tm')
  unpatternLet tenv svars (TmAbs a1 p@(PatternConstr a2 cid patterns) tm) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', pattern, tm'') <- unpatternAbs svars' p tm'
    pure (svars'', TmAbs a1 pattern tm'')
  unpatternLet tenv svars (TmAbs a1 p@(PatternTuple a2 ps) tm) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', pattern, tm'') <- unpatternAbs svars' p tm'
    pure (svars'', TmAbs a1 pattern tm'')
  unpatternLet tenv svars (TmAbs a1 p@(PatternArray a2 ps) tm) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', pattern, tm'') <- unpatternAbs svars' p tm'
    pure (svars'', TmAbs a1 pattern tm'')
  unpatternLet tenv svars (TmApp ann tl tr) = do
    (svars', tl') <- unpatternLet tenv svars tl
    (svars'', tr') <- unpatternLet tenv svars' tr
    pure (svars'', TmApp ann tl' tr')
  unpatternLet tenv svars (TmTuple ann tuple) = do
    (svars', tuple') <- unpatternLetTuple tenv svars tuple
    pure (svars', TmTuple ann tuple')
  unpatternLet tenv svars (TmArray ann array) = do
    (svars', array') <- unpatternLetArray tenv svars array
    pure (svars', TmArray ann array')
   -- (svars', tms') <- unpatternLetList tenv svars tms
   -- pure (svars', TmArray ann tms')
  unpatternLet tenv svars (TmIf ann tc tp tn) = do
    (svars', tc') <- unpatternLet tenv svars tc
    (svars'', tp') <- unpatternLet tenv svars' tp
    (svars''', tn') <- unpatternLet tenv svars'' tn
    pure (svars''', TmCase ann tc'
      [MkCase emptyAnn (PatternConstr emptyAnn (MkId "True") []) tp',
       MkCase emptyAnn (PatternConstr emptyAnn (MkId "False") []) tn'])
  unpatternLet tenv svars t@(TmConstr ann cid _ _) = pure (svars, t)
  unpatternLet tenv svars t@(TmLiteral ann l _) = pure (svars, t)
  unpatternLet tenv svars t@(TmPrim ann p) = pure (svars, t)
  unpatternLet tenv svars (TmCase ann tm caseExpressions) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', rawCaseExpressions, caseExpressions') <- foldlM (unpatternLetCase tenv) (svars',[],[]) caseExpressions
    if caseHasDuplicateConstructors caseExpressions' || caseNeedsStructuralSplit caseExpressions'
      then do
        let caseVar = head svars''
        let bodySVars = tail svars''
        let caseId = MkId "__case"
        body <- unpatternBinding tenv bodySVars [caseVar] (map (caseExpressionToBinding caseId) (reverse rawCaseExpressions))
        pure (bodySVars, bindScrutinee caseVar tm' body)
      else pure (svars'', TmCase ann tm' caseExpressions')
  unpatternLet tenv svars t@(TmAmbiguous {}) = pure (svars, t)
  unpatternLet tenv svars (TmUsing {}) = error "TmUsing should have been handled before unpatternLet"
  unpatternLet tenv svars (TmDo {}) = error "TmDo block can't reach this stage"
  unpatternLet tenv svars (TmIdiom {}) = error "TmIdiom should have been handled before unpatternLet"
  unpatternLet tenv svars (TmBang {}) = error "TmBang should have been handled before unpatternLet"

  unpatternLetTuple : TypeEnv -> (svars : Stream VarId) -> LMTuple -> Either CompilerError (Stream VarId, LMTuple)
  unpatternLetTuple tenv svars MkLMUnit = pure (svars, MkLMUnit)
  unpatternLetTuple tenv svars (MkLMTuple tm rest) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', tuple') <- unpatternLetTuple tenv svars rest
    pure (svars'', MkLMTuple tm' tuple')

  unpatternLetArray : TypeEnv -> (svars : Stream VarId) -> LMArray -> Either CompilerError (Stream VarId, LMArray)
  unpatternLetArray tenv svars MkLMEmpty = pure (svars, MkLMEmpty)
  unpatternLetArray tenv svars (MkLMArray tm rest) = do
    (svars', tm') <- unpatternLet tenv svars tm
    (svars'', array') <- unpatternLetArray tenv svars rest
    pure (svars'', MkLMArray tm' array')

partial
unpatternLetsModule : TypeEnv -> Module -> Either CompilerError Module
unpatternLetsModule tenv (MkModule ann name imp decls) = do
  decls' <- traverse unpatternI decls
  pure  (MkModule ann name imp decls')
    where unpatternI : Decl -> Either CompilerError Decl
          unpatternI d@(MkData _ _) = pure d
          unpatternI d@(MkFunc ann1 arity mbT (MkBind ann2 varId patterns tm)) = do
            let svars = mvarIds2
            (_, tm') <- unpatternLet tenv svars tm
            pure (MkFunc ann1 arity mbT (MkBind ann2 varId patterns tm'))
          unpatternI d@(MkMutual ann decls'') = do
            decls''' <- traverse unpatternI decls''
            pure (MkMutual ann decls''')

partial
unpatternLets : TypeEnv -> Program -> Either CompilerError Program
unpatternLets tenv (MkProgram ann mainModuleName modules) = do
  modules' <- traverse (\mod => if mod.name == compModuleNamespace
    then unpatternLetsModule tenv mod
    else pure mod) modules
  pure (MkProgram ann mainModuleName modules')

------------

-- introduce fresh variable stream
addFreshVariables : TypeEnv -> Either CompilerError Environment
addFreshVariables tenv = Right (MkEnv tenv mvarIds00)

stripEnvironmentOfVariables : Environment -> Either CompilerError TypeEnv
stripEnvironmentOfVariables (MkEnv types freshvars) = Right types

-- Code for finding a repeat Var error in a Program. Assumes __COMP__ is present and first in List
errorOnRepeatVarProg : Environment -> Program -> Either CompilerError (Environment, Program)
errorOnRepeatVarProg environment prog@(MkProgram annotation mainModuleName []) = Right (environment, prog)
errorOnRepeatVarProg environment prog@(MkProgram annotation mainModuleName (x :: xs)) =
  case errorOnRepeatVarModule x of
    Just error => Left error
    Nothing => Right (environment, prog)

covering
coverageCheckerDecl : TypeEnv -> Decl -> Maybe CompilerError
coverageCheckerDecl tenv (MkFunc ann arity mbty (MkBind ann' varid pttns tm)) =
  case badTerm tm of
    True =>  Just (CoverageFailure ann' varid)
    False => Nothing
coverageCheckerDecl tenv (MkFuncType _ _ _) = Nothing
coverageCheckerDecl tenv (MkData ann ddecl) = Nothing
coverageCheckerDecl tenv (MkMutual _ []) = Nothing
coverageCheckerDecl tenv (MkMutual ann (decl :: decls)) =
  case coverageCheckerDecl tenv decl of
    Just err => Just err
    Nothing => coverageCheckerDecl tenv (MkMutual ann decls)
coverageCheckerDecl tenv (MkUsing {}) = error "coverageCheckerDecl(MkUsing)"

covering
coverageCheckerDecls : TypeEnv -> List Decl -> Maybe CompilerError
coverageCheckerDecls tenv [] = Nothing
coverageCheckerDecls tenv (decl :: decls) = case coverageCheckerDecls tenv decls of
  Just x => Just x
  Nothing => coverageCheckerDecl tenv decl

covering
testCoveringError : Environment -> Program -> Either CompilerError (Environment, Program)
testCoveringError environment prog@(MkProgram annotation mainModuleName []) = Right (environment, prog)
testCoveringError environment prog@(MkProgram annotation mainModuleName ((MkModule x name imports decls) :: xs)) =
  case coverageCheckerDecls environment.types (reverse decls) of
    Nothing => Right (environment, prog)
    Just error => Left error

mutual
  coverageCaseCheckerDecl : TypeEnv -> Decl -> Maybe CompilerError
  coverageCaseCheckerDecl tenv (MkFunc ann arity mbty (MkBind ann' varid pttns tm)) =
    case badTerm' tm of
      True =>  Just (CoverageFailure ann' varid)
      False => Nothing
  coverageCaseCheckerDecl tenv (MkFuncType _ _ _) = Nothing
  coverageCaseCheckerDecl tenv (MkData ann ddecl) = Nothing
  coverageCaseCheckerDecl tenv (MkMutual ann decls) = coverageCaseCheckerDecls tenv decls
  coverageCaseCheckerDecl tenv (MkUsing {}) = error "coverageCaseCheckerDecl(MkUsing)"

  coverageCaseCheckerDecls : TypeEnv -> List Decl -> Maybe CompilerError
  coverageCaseCheckerDecls tenv [] = Nothing
  coverageCaseCheckerDecls tenv (decl :: decls) =
    case coverageCaseCheckerDecl tenv decl of
      Just x => Just x
      Nothing => coverageCaseCheckerDecls tenv decls

testCaseCoveringError : Environment -> Program -> Either CompilerError (Environment, Program)
testCaseCoveringError environment prog@(MkProgram annotation mainModuleName []) = Right (environment, prog)
testCaseCoveringError environment prog@(MkProgram annotation mainModuleName ((MkModule x name imports decls) :: xs)) =
  case coverageCaseCheckerDecls environment.types decls of
    Nothing => Right (environment, prog)
    Just error => Left error

-- Code for doing pattern matching using PatternMatching.idr
covering
splitAndRemoveProg : Environment -> Program -> Either CompilerError (Environment, Program)
splitAndRemoveProg environment prog = Right (assert_total $ applyToCompOfProg environment prog splitAndRemoveBunchST)

covering
applyCoveringToCases : Environment -> Program -> Either CompilerError (Environment, Program)
applyCoveringToCases environment prog = Right (applyToDeclsOfComp environment prog addCoveringToCases)

covering
splitAndRemoveProgCase : Environment -> Program -> Either CompilerError (Environment, Program)
splitAndRemoveProgCase environment prog = Right (applyToDeclsOfComp environment prog splitAndRemoveCases)

-- Implements pattern matching, using PatternMatching.idr, then runs unpatterns
-- EXPLANATION OF STEP-BY-STEP PROCESS:
-- addFreshVariables gets a fresh Stream of variables ready.
-- add covering clauses adds a generic line to all MkFuncs, such as f _x _y _z = badTerm,
-- where badTerm is a custom Crash Literal for this purpose.
-- repeat variable error checks that there are no repeat variables in a clause - this is not a dependent language.
-- SplitAndRemove then iterates pattern matching and removes subsumed clauses (See PatternMatching.idr for explanation).
-- coverage checking then tests to see if any badTerms remain. If they do the function was not covering in
-- the first place.
export partial
unpattern : TypeEnv -> Program -> Program -> Either CompilerError Program
unpattern tenv prog _ = do
  environment <- addFreshVariables tenv
  (environment, prog) <- Right (applyToCompOfProg environment prog addCoveringClauseBunchST)
  (environment, prog) <- errorOnRepeatVarProg environment prog
  (environment, prog) <- splitAndRemoveProg environment prog
  (environment, prog) <- testCoveringError environment prog
  (environment, prog) <- applyCoveringToCases environment prog
  (environment, prog) <- splitAndRemoveProgCase environment prog
  (environment, prog) <- testCaseCoveringError environment prog
  tenv' <- stripEnvironmentOfVariables environment
  prog <- unpatternTop tenv' prog
  prog <- unpatternLets tenv prog
  pure prog