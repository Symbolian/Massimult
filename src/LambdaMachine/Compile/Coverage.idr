
module LambdaMachine.Compile.Coverage

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.PatternMatching

import Data.Bool
import Data.List
import Data.String

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id
import Lib.Other
%default covering

-----------------------
-- Coverage Checking --
-----------------------

-- Explanation:
-- This code adds a covering clause to each MkFunc with a 'badTerm' on the RHS, and then after 'split and remove' pattern
-- matching tests for the presence of the badTerm on the RHS of any such clause. If such remains after pattern matching
-- then the function is not covering.

mutual
  freshPattern : Ann -> Stream VarId -> Pattern -> (Stream VarId, Pattern)
  freshPattern ann (varid :: freshvars) (PatternConstr ann' y xs) = (freshvars , PatternVar ann varid)
  freshPattern ann (varid :: freshvars) (PatternVar ann' y) = (freshvars , PatternVar ann varid)
  freshPattern ann freshvars (PatternTuple ann' xs) =
    let (freshvars', xs') = freshPatterns ann freshvars xs
    in  (freshvars', PatternTuple ann xs')
  freshPattern ann freshvars (PatternArray ann' xs) =
    let (freshvars', xs') = freshPatterns ann freshvars xs
    in  (freshvars', PatternArray ann xs')

  freshPatterns : Ann -> Stream VarId -> List Pattern -> (Stream VarId, List Pattern)
  freshPatterns ann freshvars [] = (freshvars, [])
  freshPatterns ann freshvars (pttn :: pttns) =
    let (freshvars', pttns') = freshPatterns ann freshvars pttns
        (freshvars'', pttn') = freshPattern ann freshvars' pttn
    in  (freshvars'', pttn' :: pttns')

||| Takes a singleton Decl and generates the covering clause using the singleton's data.
||| The '_' is here reserved as a special Crash symbol not to be used in user-defined crashes
makeCoveringClause : Stream VarId -> Decl -> (Stream VarId, Decl)
makeCoveringClause freshvars (MkFunc ann arity typexpr (MkBind ann' varid@(MkId str) pttns tm)) =
  let (freshvars', pttns') = freshPatterns ann freshvars pttns
  in  (freshvars', MkFunc ann arity typexpr (MkBind ann' varid pttns' (TmLiteral ann (MkCrash ("_")) emptyLid)))
makeCoveringClause _ (MkFuncType {}) = assert_total $ idris_crash "impossible MkFuncType in makeCoveringClause"
makeCoveringClause _ (MkData _ _) =  assert_total $ idris_crash "impossible Decl in makeCoverageClause"
makeCoveringClause _ (MkMutual ann decls) = assert_total $ idris_crash "impossible Decl in makeCoverageClause"
makeCoveringClause _ (MkUsing {}) = error "makeCoveringClause(MkUsing)"

emptyBinding : Binding -> Bool
emptyBinding (MkBind ann varid pttns tm) = length pttns == 0

-- this goes through the decls of a mutual, adding covering clauses only where needed
runThroughClauses : Stream VarId -> Decls -> (Stream VarId, Decls)
runThroughClauses freshvars [] = (freshvars, [])
runThroughClauses _ (MkFuncType {} :: _) = assert_total $ idris_crash "impossible MkFuncType in runThroughClauses"
runThroughClauses _ (MkUsing {} :: _) = error "runThroughClauses(MkUsing)"
runThroughClauses _ (MkData x y :: decls) = error "impossible Decl in runThroughClauses"
runThroughClauses _ (MkMutual x xs :: decls) = error "impossible Decl in runThroughClauses"
runThroughClauses freshvars (x@(MkFunc ann arity id binding) :: decls) =
  let (freshvars', decls') = runThroughClauses freshvars decls in

  let withoutCoveringClause : (Stream VarId, Decls)
      withoutCoveringClause = (freshvars', x :: decls')

      withCoveringClause : (Stream VarId, Decls)
      withCoveringClause =
         case emptyBinding binding of
          True => withoutCoveringClause -- no binding patterns => no covering clause
          False => let (freshvars'', x') = makeCoveringClause freshvars' x
                   in (freshvars'', x :: x' :: decls') in

  case decls' of
    [] => withCoveringClause
    y :: _ => case declId x == declId y of
        True => withoutCoveringClause  -- covering clause already added to function of declId y
        False => withCoveringClause

||| Takes a mutual Decl and generates the covering clauses internally. The decls of the MkMutual
||| are required to be grouped together, and only MkFuncs should be present.
||| The '_' is here reserved as a special Crash symbol not to be used in user-defined crashes.
makeCoveringClausesMutual : Stream VarId -> Decl -> (Stream VarId, Decl)
makeCoveringClausesMutual _ (MkFunc ann arity typexpr (MkBind ann' varid@(MkId str) pttns tm)) = error "impossible Decl in makeCoverageClause"
makeCoveringClausesMutual _ (MkFuncType {}) = assert_total $ idris_crash "impossible MkFuncType in makeCoveringClausesMutual"
makeCoveringClausesMutual _ (MkData _ _) = error "impossible Decl in makeCoverageClause"
makeCoveringClausesMutual _ (MkUsing {}) = error "makeCoveringClauses(MkUsing)"
makeCoveringClausesMutual freshvars (MkMutual ann decls) =
  let (freshvars', decls') = runThroughClauses freshvars decls
  in  (freshvars', MkMutual ann decls')

-- Makes a case that is covering
makeCoveringCaseExpression : Ann -> Environment -> (Environment, CaseExpression)
makeCoveringCaseExpression ann (MkEnv types freshvars) =
  let newvar = head freshvars
      environment' = MkEnv types (tail freshvars)
      covercase = MkCase ann (PatternVar ann newvar) (TmLiteral ann (MkCrash ("_")) emptyLid)
  in (environment' , covercase)

||| adds a covering clause to a BunchST
addCoveringClauseBunchSTHlp : BunchST -> BunchST
addCoveringClauseBunchSTHlp (environment, []) = (environment, [])
addCoveringClauseBunchSTHlp (environment, (clause@(MkFunc {}) :: [])) =
  let (freshvars', clause') = makeCoveringClause environment.freshvars clause
  in  (MkEnv environment.types freshvars', clause :: clause' :: [])
addCoveringClauseBunchSTHlp (environment, (clause@(MkFunc {}) :: x :: xs)) =
  let (environment', contents') = addCoveringClauseBunchSTHlp (environment, x :: xs)
  in  (environment', clause :: contents')
addCoveringClauseBunchSTHlp (environment, MkFuncType {} :: xs) = assert_total $ idris_crash "impossible MkFuncType in addCoveringClauseBunchSTHlp"
addCoveringClauseBunchSTHlp (environment, MkData x y :: xs) = (environment, MkData x y :: xs)
addCoveringClauseBunchSTHlp (environment, MkUsing {} :: decls') =
  error "addCoveringClauseBunchSTHlp(MkUsing)"
addCoveringClauseBunchSTHlp (environment, MkMutual ann decls :: decl :: decls') =
  error "impossible mutual in extended bunchst in addCoveringClauseBunchSTHlp"
addCoveringClauseBunchSTHlp (environment, MkMutual ann decls :: []) =
  let sortedDecls = sortDecls decls
      (freshvars', mutualblock) = makeCoveringClausesMutual environment.freshvars (MkMutual ann sortedDecls)
  in (MkEnv environment.types freshvars', mutualblock :: [])
  -- this ensures the mutual decls are not mixed up, ie all the same ids are together

||| adds a covering clause to a BunchSt, if non-empty Binding
export
addCoveringClauseBunchST : BunchST -> BunchST
addCoveringClauseBunchST (environment, []) =  error "impossible empty function in addCoveringClauseBunchST"
addCoveringClauseBunchST bunchst@(environment, MkFunc ann arity typexpr binding :: xs) =
  case emptyBinding binding of
    True => bunchst
    False => addCoveringClauseBunchSTHlp bunchst
addCoveringClauseBunchST bunchst@(environment, MkFuncType {} :: xs) =
  assert_total $ idris_crash "impossible MkFuncType in addCoveringClauseBunchST"
addCoveringClauseBunchST bunchst@(environment, MkData x y :: xs) =
  error "impossible datadecl in addCoveringClauseBunchST"
addCoveringClauseBunchST bunchst@(environment, MkUsing {} :: xs) =
  error "addCoveringClauseBunchST(MkUsing)"
addCoveringClauseBunchST bunchst@(environment, MkMutual ann decls :: dec :: decls') =
  error "impossible mutual in extended bunchst in addCoveringClauseBunchST"
addCoveringClauseBunchST bunchst@(environment, MkMutual ann decls :: []) =
  case decls of
    [] => bunchst  -- removes empty mutual case from concern
    _ :: _ => addCoveringClauseBunchSTHlp bunchst

-- This mutual block adds covering clauses on the RHS, ie cases.
mutual
  -- ignores pttn, but add coverings recursively to tm
  addCoveringInsideCasexpr : Environment -> CaseExpression -> (Environment, CaseExpression)
  addCoveringInsideCasexpr  environment (MkCase ann' pttn tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm
    in (environment', MkCase ann' pttn tm')

  -- this adds a covering case by recursion on the RHS of cases
  addCoveringInsideCasexprs : Environment -> List CaseExpression -> (Environment, List CaseExpression)
  addCoveringInsideCasexprs environment [] = (environment, [])
  addCoveringInsideCasexprs environment (x :: xs) =
    let (environment', x') = addCoveringInsideCasexpr environment x
        (environment'', xs') = addCoveringInsideCasexprs environment' xs
    in  (environment'', x' :: xs')

  -- this adds the covering case to a case by adding to a List of CaseExpression
  addCoveringToCasexprs : Ann -> Environment -> List CaseExpression -> (Environment, List CaseExpression)
  addCoveringToCasexprs ann environment casexprs =
    let (environment', casexprs') = addCoveringInsideCasexprs environment casexprs
        (environment'', covercase') = makeCoveringCaseExpression ann environment'
    in  (environment'', casexprs' ++ [covercase'])

  addCoveringToBindings : Environment -> List Binding -> (Environment, List Binding)
  addCoveringToBindings environment [] = (environment, [])
  addCoveringToBindings environment (MkBind ann varid pttns tm :: xs) =
    let (environment', xs') = addCoveringToBindings environment xs
        (environment'', tm') = addCoveringToCasesHlp environment' tm in
    (environment'', MkBind ann varid pttns tm' :: xs')

  addCoveringToCasesListHlp : Environment -> List Tm -> (Environment, List Tm)
  addCoveringToCasesListHlp environment [] = (environment, [])
  addCoveringToCasesListHlp environment (tm :: tms) =
    let (environment', tms') = addCoveringToCasesListHlp environment tms
        (environment'', tm') = addCoveringToCasesHlp environment' tm in
    (environment'', tm' :: tms')

  addCoveringToCasesHlp : Environment -> Tm -> (Environment, Tm)
  addCoveringToCasesHlp environment tm'@(TmVar x y) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmHole x y) = (environment, tm')
  addCoveringToCasesHlp environment (TmAbs ann pttn tm1) =
    let (environment', tm1') = addCoveringToCasesHlp environment tm1 in
    (environment', TmAbs ann pttn tm1')
  addCoveringToCasesHlp environment (TmApp ann tm1 tm2) =
    let (environment', tm1') = addCoveringToCasesHlp environment tm1
        (environment'', tm2') = addCoveringToCasesHlp environment' tm2 in
    (environment'', TmApp ann tm1' tm2')
  addCoveringToCasesHlp environment (TmTuple ann tpl) =
    let (environment', tpl') = addCoveringToCasesTupleHlp environment tpl in
    (environment', TmTuple ann tpl')
  addCoveringToCasesHlp environment (TmArray ann arr) =
    let (environment', arr') = addCoveringToCasesArrayHlp environment arr in
    (environment', TmArray ann arr')
  addCoveringToCasesHlp environment (TmLet ann bindings tm1) =
    let (environment', bindings') = addCoveringToBindings environment bindings
        (environment'', tm1') = addCoveringToCasesHlp environment' tm1 in
    (environment'', TmLet ann bindings' tm1')
  addCoveringToCasesHlp environment (TmIf ann tm0 tm1 tm2) =
    let tm0' = addCoveringToCasesHlp environment tm0
        tm0'' = contentsOf tm0'
        tm1' = addCoveringToCasesHlp (environmentOf tm0') tm1
        tm1'' = contentsOf tm1'
        tm2' = addCoveringToCasesHlp (environmentOf tm1') tm2
        tm2'' = contentsOf tm2' in
    (environmentOf tm2', TmIf ann tm0'' tm1'' tm2'')
  addCoveringToCasesHlp environment tm'@(TmConstr ann cid _ _) = (environment, tm')
  addCoveringToCasesHlp environment (TmCase ann tm casexprs) =
    let (environment', tm') = addCoveringToCasesHlp environment tm
        (environment'', casexprs') = addCoveringToCasexprs ann environment' casexprs in
    (environment'', TmCase ann tm' casexprs')
  addCoveringToCasesHlp environment tm'@(TmLiteral x y z) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmPrim x y) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmSelect x y) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmPick x y) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmAmbiguous _ _) = (environment, tm')
  addCoveringToCasesHlp environment tm'@(TmUsing ann names nums scope) =
    let (environment', scope') = addCoveringToCasesHlp environment scope in
    (environment', TmUsing ann names nums scope')
  addCoveringToCasesHlp environment (TmIdiom ann tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', TmIdiom ann tm')
  addCoveringToCasesHlp environment (TmBang ann tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', TmBang ann tm')
  addCoveringToCasesHlp environment (TmDo ann block) =
    let (environment', block') = addCoveringToCasesDoBlockHlp environment block in
    (environment', TmDo ann block')

  addCoveringToCasesDoClauseHlp : Environment -> DoClause -> (Environment, DoClause)
  addCoveringToCasesDoClauseHlp environment (DoBinder ann varid tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', DoBinder ann varid tm')
  addCoveringToCasesDoClauseHlp environment (DoLet ann varid tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', DoLet ann varid tm')
  addCoveringToCasesDoClauseHlp environment (DoExpr ann tm) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', DoExpr ann tm')

  addCoveringToCasesDoBlockHlp : Environment -> DoBlock -> (Environment, DoBlock)
  addCoveringToCasesDoBlockHlp environment (MkDoBlock ann init (ann', last)) =
    let (environment', init') = addCoveringToCasesDoClausesHlp environment init
        (environment'', last') = addCoveringToCasesHlp environment' last in
    (environment'', MkDoBlock ann init' (ann', last'))

  addCoveringToCasesDoClausesHlp : Environment -> List DoClause -> (Environment, List DoClause)
  addCoveringToCasesDoClausesHlp environment [] = (environment, [])
  addCoveringToCasesDoClausesHlp environment (c :: cs) =
    let (environment', c')   = addCoveringToCasesDoClauseHlp environment c
        (environment'', cs') = addCoveringToCasesDoClausesHlp environment' cs
    in  (environment'', c' :: cs')

  addCoveringToCasesTupleHlp : Environment -> LMTuple -> (Environment, LMTuple)
  addCoveringToCasesTupleHlp environment MkLMUnit = (environment, MkLMUnit)
  addCoveringToCasesTupleHlp environment (MkLMTuple tm tpl) =
    let (environment', tm') = addCoveringToCasesHlp environment tm
        (environment'', tpl') = addCoveringToCasesTupleHlp environment' tpl
    in (environment'', MkLMTuple tm' tpl')

  addCoveringToCasesArrayHlp : Environment -> LMArray -> (Environment, LMArray)
  addCoveringToCasesArrayHlp environment MkLMEmpty = (environment, MkLMEmpty)
  addCoveringToCasesArrayHlp environment (MkLMArray tm tpl) =
    let (environment', tm') = addCoveringToCasesHlp environment tm
        (environment'', tpl') = addCoveringToCasesArrayHlp environment' tpl
    in  (environment'', MkLMArray tm' tpl')

mutual
  covering
  addCoveringToCasesDecls : Environment -> List Decl -> (Environment, List Decl)
  addCoveringToCasesDecls environment [] = (environment, [])
  addCoveringToCasesDecls environment (decl :: decls) =
    let (environment', decls') = addCoveringToCasesDecls environment decls
        (environment'', decl') = addCoveringToCases environment' decl
    in  (environment'', decl' :: decls')

  covering
  export
  addCoveringToCases : Environment -> Decl -> (Environment, Decl)
  addCoveringToCases environment (MkData ann dd) = (environment, MkData ann dd)
  addCoveringToCases environment (MkFunc ann arity mbty (MkBind ann' varid pttns tm)) =
    let (environment', tm') = addCoveringToCasesHlp environment tm in
    (environment', (MkFunc ann arity mbty (MkBind ann' varid pttns tm')))
  addCoveringToCases environment (MkMutual ann decls) =
    let (environment', decls') = addCoveringToCasesDecls environment decls
    in  (environment', MkMutual ann decls')
  addCoveringToCases environment ft@(MkFuncType _ _ _) = (environment, ft)
  addCoveringToCases environment (MkUsing {}) = error "addCoveringToCases(MkUsing)"

-- Bad Term Coverage Testing starts here
export
badTerm : Tm -> Bool
badTerm (TmLiteral _ (MkCrash "_") _) = True
badTerm _ = False

mutual
  badCasexpr : CaseExpression -> Bool
  badCasexpr (MkCase ann pttn tm) = badTerm' tm

  badCasexprs : List CaseExpression -> Bool
  badCasexprs [] = False
  badCasexprs (x :: xs) = badCasexpr x || badCasexprs xs

  badBinding : Binding -> Bool
  badBinding (MkBind ann varid pttns tm) = badTerm' tm

  badBindings : List Binding -> Bool
  badBindings [] = False
  badBindings (x :: xs) = badBinding x || badBindings xs

  export
  badTerm' : Tm -> Bool
  badTerm' (TmAbs ann pttn tm) = badTerm' tm
  badTerm' (TmApp ann tm1 tm2) = badTerm' tm1 || badTerm' tm2
  badTerm' (TmLet ann bindings tm) = badTerm' tm || badBindings bindings
  badTerm' (TmIf ann tm0 tm1 tm2) = badTerm' tm0 || badTerm' tm1 || badTerm' tm2
  badTerm' (TmCase ann tm casexprs) = badTerm' tm || badCasexprs casexprs
  badTerm' tm@(TmLiteral ann (MkCrash "_") _)  = badTerm tm
  badTerm' _ = False
