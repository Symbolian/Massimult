module LambdaMachine.Compile.Substitute

import LambdaBase.Prim
import Data.SortedSet
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang

import Lib.Id
%default total

mutual
  export
  covering
  substituteDoClause : VarId -> (withTm: Tm) -> SortedSet VarId -> DoClause -> DoClause
  substituteDoClause var withTm bound (DoBinder ann x t) =
    DoBinder ann x (if contains var bound then t else substitute var withTm t)
  substituteDoClause var withTm bound (DoLet ann x t) =
    DoLet ann x (if contains var bound then t else substitute var withTm t)
  substituteDoClause var withTm bound (DoExpr ann t) =
    DoExpr ann (if contains var bound then t else substitute var withTm t)

  export
  covering
  substituteDoClauses : VarId -> (withTm: Tm) -> SortedSet VarId -> List DoClause -> (SortedSet VarId, List DoClause)
  substituteDoClauses var withTm bound [] = (bound, [])
  substituteDoClauses var withTm bound (clause :: clauses) =
    mapSnd (substituteDoClause var withTm bound clause ::) $ substituteDoClauses var withTm
       (case clause of
         DoExpr {} => bound
         DoLet _ x _ => insert x bound
         DoBinder _ x _ => insert x bound
       )
       clauses

  export
  covering
  substituteDoBlock : VarId -> (withTm: Tm) -> DoBlock -> DoBlock
  substituteDoBlock var withTm (MkDoBlock ann init (ann', last)) =
    let (bound, init) = substituteDoClauses var withTm empty init in
    MkDoBlock ann init (ann', if contains var bound then last else substitute var withTm last)

  ||| Substitute a variable in a term with another term
  export
  covering
  substitute : VarId -> (withTm: Tm) -> (inTm: Tm) -> Tm
  substitute var withTm inTm@(TmVar ann varId) =
    if varId == var
      then withTm
      else inTm
  substitute var withTm inTm@(TmHole ann varId) =
    inTm
  substitute var withTm inTm@(TmAbs ann (PatternVar ann' varId) tm) =
    if varId == var
      then inTm
      else (TmAbs ann (PatternVar ann' varId) (substitute var withTm tm))
  substitute var withTm inTm@(TmAbs ann p@(PatternConstr ann' _ patterns) tm) =
    if elem var (concatMap allPatternVars patterns)
      then inTm
      else (TmAbs ann p (substitute var withTm tm))
  substitute var withTm inTm@(TmAbs ann p@(PatternTuple _ ps) tm) =
    if elem var (allPatternVars p)
      then inTm
      else (TmAbs ann p (substitute var withTm tm))
  substitute var withTm inTm@(TmAbs ann p@(PatternArray _ ps) tm) =
    if elem var (allPatternVars p)
      then inTm
      else (TmAbs ann p (substitute var withTm tm))
  substitute var withTm inTm@(TmApp ann tml tmr) =
    TmApp ann (substitute var withTm tml) (substitute var withTm tmr)
  substitute var withTm inTm@(TmTuple ann tuple) =
    TmTuple ann (substituteTuple var withTm tuple)
  substitute var withTm inTm@(TmArray ann array) =
    TmArray ann (substituteArray var withTm array)
  --  TmArray ann (map (substitute var withTm) tms)
  substitute var withTm inTm@(TmLet ann bindings tm) =
    let (b,bindings') = foldl (substituteBinding var withTm) (True,[]) bindings
    in if b
          then (TmLet ann (reverse bindings') (substitute var withTm tm))
          else (TmLet ann (reverse bindings') tm)
  substitute var withTm inTm@(TmIf ann tmc tmp tmn) =
    (TmIf ann (substitute var withTm tmc) (substitute var withTm tmp) (substitute var withTm tmn))
  substitute var withTm inTm@(TmConstr ann constrId _ _) = inTm
  substitute var withTm inTm@(TmLiteral ann lit _) = inTm
  substitute var withTm inTm@(TmPrim ann p) = inTm
  substitute var withTm inTm@(TmSelect ann n) = inTm
  substitute var withTm inTm@(TmPick ann n) = inTm
  substitute var withTm inTm@(TmAmbiguous _ _) = inTm
  substitute var withTm (TmUsing ann names nums scope) = TmUsing ann names nums (substitute var withTm scope)
  substitute var withTm (TmDo ann block) = TmDo ann (substituteDoBlock var withTm block)
  substitute var withTm (TmIdiom ann tm) = TmIdiom ann (substitute var withTm tm)
  substitute var withTm (TmBang ann tm) = TmBang ann (substitute var withTm tm)
  substitute var withTm inTm@(TmCase ann tm caseExpressions) =
    let tm' = substitute var withTm tm
        caseExpressions' = map (substituteCases var withTm) caseExpressions
    in  (TmCase ann tm' caseExpressions')

  covering
  substituteTuple : VarId -> Tm -> LMTuple -> LMTuple
  substituteTuple _ _ MkLMUnit = MkLMUnit
  substituteTuple var withTm (MkLMTuple tm rest) =
    MkLMTuple (substitute var withTm tm) (substituteTuple var withTm rest)

  covering
  substituteArray : VarId -> Tm -> LMArray -> LMArray
  substituteArray _ _ MkLMEmpty = MkLMEmpty
  substituteArray var withTm (MkLMArray tm rest) =
    MkLMArray (substitute var withTm tm) (substituteArray var withTm rest)

  substituteBinding : VarId -> Tm -> (Bool,List Binding) -> Binding -> (Bool, List Binding)
  substituteBinding var withTm (False,acc) binding = (False, binding :: acc)
  substituteBinding var withTm (True,acc) b@(MkBind ann varId patterns tm) = assert_total $
    if varId == var
      then (False, b :: acc)
      else if elem var (concatMap allPatternVars patterns)
              then (True, b :: acc)
              else (True, MkBind ann varId patterns (substitute var withTm tm) :: acc)

  substituteCases : VarId -> Tm -> CaseExpression -> CaseExpression
  substituteCases var withTm (MkCase ann pattern tm) = assert_total $
    if elem var (allPatternVars pattern)
      then (MkCase ann pattern tm)
      else (MkCase ann pattern (substitute var withTm tm))
