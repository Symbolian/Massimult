module LambdaMachine.Transform.EliminateIf

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import Lib.Id
import Lib.Other

mutual
  export
  eliminateIfTm : Tm -> Tm
  eliminateIfTm tm@(TmVar x y) = tm
  eliminateIfTm tm@(TmHole x y) = tm
  eliminateIfTm (TmAbs x y t1) = TmAbs x y (eliminateIfTm t1)
  eliminateIfTm (TmApp x t1 t2) = TmApp x (eliminateIfTm t1) (eliminateIfTm t2)
  eliminateIfTm (TmLet x xs t1) = TmLet x (map eliminateIfBinding xs) (eliminateIfTm t1)
  eliminateIfTm (TmIf x scrutinee yes no) =
    TmCase
      x
      (eliminateIfTm scrutinee)
      (
        [ MkCase x (PatternConstr emptyAnn (MkId "Data.Bool.True") []) (eliminateIfTm yes)
        , MkCase x (PatternConstr emptyAnn (MkId "Data.Bool.False") []) (eliminateIfTm no)
        ]
      )
  eliminateIfTm tm@(TmConstr {}) = tm
  eliminateIfTm (TmCase x t1 xs) = TmCase x (eliminateIfTm t1) (map eliminateIfCase xs)
  eliminateIfTm tm@(TmLiteral x y z) = tm
  eliminateIfTm tm@(TmPrim x y) = tm
  eliminateIfTm (TmTuple x y) = TmTuple x (eliminateIfLMTuple y)
  eliminateIfTm tm@(TmSelect x k) = tm
  eliminateIfTm (TmArray x y) = TmArray x (eliminateIfLMArray y)
  eliminateIfTm tm@(TmPick x k) = tm
  eliminateIfTm tm@(TmAmbiguous {}) = tm
  eliminateIfTm (TmUsing ann names nums scope) = TmUsing ann names nums (eliminateIfTm scope)
  eliminateIfTm (TmIdiom ann tm) = TmIdiom ann (eliminateIfTm tm)
  eliminateIfTm (TmBang {}) = error "eliminateIfTm(TmBang): must not occur here"
  eliminateIfTm (TmDo ann (MkDoBlock ann' init (ann'', last))) =
    TmDo ann (MkDoBlock ann' (map eliminateIfDoClause init) (ann'', eliminateIfTm last))

  eliminateIfDoClause : DoClause -> DoClause
  eliminateIfDoClause (DoBinder ann varid tm) = DoBinder ann varid (eliminateIfTm tm)
  eliminateIfDoClause (DoLet ann varid tm) = DoLet ann varid (eliminateIfTm tm)
  eliminateIfDoClause (DoExpr ann tm) = DoExpr ann (eliminateIfTm tm)

  export
  eliminateIfLMArray : LMArray -> LMArray
  eliminateIfLMArray (MkLMArray x y) = MkLMArray (eliminateIfTm x) (eliminateIfLMArray y)
  eliminateIfLMArray MkLMEmpty = MkLMEmpty

  export
  eliminateIfLMTuple : LMTuple -> LMTuple
  eliminateIfLMTuple (MkLMTuple x y) = MkLMTuple (eliminateIfTm x) (eliminateIfLMTuple y)
  eliminateIfLMTuple MkLMUnit = MkLMUnit

  export
  eliminateIfCase : CaseExpression -> CaseExpression
  eliminateIfCase (MkCase x y z) = MkCase x y (eliminateIfTm z)

  export
  eliminateIfBinding : Binding -> Binding
  eliminateIfBinding (MkBind x y xs z) = MkBind x y xs (eliminateIfTm z)

export
eliminateIfDecl : Decl -> Decl
eliminateIfDecl ft@(MkFuncType _ _ _) = ft
eliminateIfDecl (MkUsing ann ids nums) = MkUsing ann ids nums
eliminateIfDecl (MkFunc x mk y z) = MkFunc x mk y (eliminateIfBinding z)
eliminateIfDecl md@(MkData x y) = md
eliminateIfDecl (MkMutual x xs) = MkMutual x (map eliminateIfDecl xs)

export
eliminateIfModule : Module -> Module
eliminateIfModule (MkModule annotation name imports decls) = (MkModule annotation name imports (map eliminateIfDecl decls))

export
eliminateIfProgram : Program -> Program
eliminateIfProgram prog@(MkProgram annotation mainModuleName modules) =
  MkProgram annotation mainModuleName (map eliminateIfModule modules)
