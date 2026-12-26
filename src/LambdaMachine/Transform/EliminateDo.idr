module LambdaMachine.Transform.EliminateDo

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import Lib.Id
import Lib.Other

mutual
  ||| ⟦do x <- t; c̅l̅a̅u̅s̅e̅; e⟧ = bind t (\x. ⟦do c̅l̅a̅u̅s̅e̅; e⟧)
  ||| ⟦do let x = t; c̅l̅a̅u̅s̅e̅; e⟧ = let x = t in ⟦do c̅l̅a̅u̅s̅e̅; e⟧
  ||| ⟦do t; c̅l̅a̅u̅s̅e̅; e⟧ = bind t (\_. ⟦do c̅l̅a̅u̅s̅e̅; e⟧)
  eliminateDoClause : Ann -> DoClause -> List DoClause -> Ann -> Tm -> Tm
  eliminateDoClause ann (DoBinder annb x t) clauses ann' last =
    let innerAnn = mergeAnnotations annb ann' in
    TmApp
      innerAnn
      (TmApp innerAnn (TmVar innerAnn (MkId "bind")) (eliminateDoTm t))
      (TmAbs annb (PatternVar annb x) (eliminateDoBlock ann clauses ann' last))
  eliminateDoClause ann (DoLet annb x t) clauses ann' last =
    let innerAnn = mergeAnnotations annb ann' in
    TmLet innerAnn [MkBind annb x [] (eliminateDoTm t)] (eliminateDoBlock ann clauses ann' last)
  eliminateDoClause ann (DoExpr annt t) clauses ann' last =
    let innerAnn = mergeAnnotations annt ann' in
    TmApp
      innerAnn
      (TmApp innerAnn (TmVar innerAnn (MkId "bind")) (eliminateDoTm t))
      (TmAbs annt (PatternVar annt (MkId "_")) (eliminateDoBlock ann clauses ann' last))

  ||| ⟦do c̅l̅a̅u̅s̅e̅; t⟧
  ||| ⟦do ·; t⟧ = t
  ||| ⟦do (clause c̅l̅a̅u̅s̅e̅); t⟧ = ⟦do clause; c̅l̅a̅u̅s̅e̅; t⟧
  eliminateDoBlock : Ann -> List DoClause -> Ann -> Tm -> Tm
  eliminateDoBlock ann [] ann' last = eliminateDoTm last
  eliminateDoBlock ann (clause :: clauses) ann' last = eliminateDoClause ann clause clauses ann' last

  export
  eliminateDoTm : Tm -> Tm
  eliminateDoTm tm@(TmVar {}) = tm
  eliminateDoTm tm@(TmHole {}) = tm
  eliminateDoTm (TmAbs x y t1) = TmAbs x y (eliminateDoTm t1)
  eliminateDoTm (TmApp x t1 t2) = TmApp x (eliminateDoTm t1) (eliminateDoTm t2)
  eliminateDoTm (TmLet x xs t1) = TmLet x (map eliminateDoBinding xs) (eliminateDoTm t1)
  eliminateDoTm (TmIf x scrutinee yes no) = TmIf x (eliminateDoTm scrutinee) (eliminateDoTm yes) (eliminateDoTm no)
  eliminateDoTm tm@(TmConstr {}) = tm
  eliminateDoTm (TmCase x t1 xs) = TmCase x (eliminateDoTm t1) (map eliminateDoCase xs)
  eliminateDoTm tm@(TmLiteral {}) = tm
  eliminateDoTm tm@(TmPrim {}) = tm
  eliminateDoTm (TmTuple x y) = TmTuple x (eliminateDoLMTuple y)
  eliminateDoTm tm@(TmSelect {}) = tm
  eliminateDoTm (TmArray x y) = TmArray x (eliminateDoLMArray y)
  eliminateDoTm tm@(TmPick {}) = tm
  eliminateDoTm tm@(TmAmbiguous {}) = tm
  eliminateDoTm (TmUsing ann names nums scope) = TmUsing ann names nums (eliminateDoTm scope)
  eliminateDoTm (TmIdiom ann tm) = TmIdiom ann (eliminateDoTm tm)
  eliminateDoTm (TmBang {}) = error "eliminateDoTm(TmBang): must not occur here"
  eliminateDoTm (TmDo ann (MkDoBlock ann' init (ann'', last))) =
    eliminateDoBlock ann' init ann'' last

  export
  eliminateDoLMArray : LMArray -> LMArray
  eliminateDoLMArray (MkLMArray x y) = MkLMArray (eliminateDoTm x) (eliminateDoLMArray y)
  eliminateDoLMArray MkLMEmpty = MkLMEmpty

  export
  eliminateDoLMTuple : LMTuple -> LMTuple
  eliminateDoLMTuple (MkLMTuple x y) = MkLMTuple (eliminateDoTm x) (eliminateDoLMTuple y)
  eliminateDoLMTuple MkLMUnit = MkLMUnit

  export
  eliminateDoCase : CaseExpression -> CaseExpression
  eliminateDoCase (MkCase x y z) = MkCase x y (eliminateDoTm z)

  export
  eliminateDoBinding : Binding -> Binding
  eliminateDoBinding (MkBind x y xs z) = MkBind x y xs (eliminateDoTm z)

export
eliminateDoDecl : Decl -> Decl
eliminateDoDecl ft@(MkFuncType _ _ _) = ft
eliminateDoDecl (MkUsing ann ids nums) = MkUsing ann ids nums
eliminateDoDecl (MkFunc x mk y z) = MkFunc x mk y (eliminateDoBinding z)
eliminateDoDecl md@(MkData x y) = md
eliminateDoDecl (MkMutual x xs) = MkMutual x (map eliminateDoDecl xs)

export
eliminateDoModule : Module -> Module
eliminateDoModule (MkModule annotation name imports decls) = (MkModule annotation name imports (map eliminateDoDecl decls))

export
eliminateDoProgram : Program -> Program
eliminateDoProgram prog@(MkProgram annotation mainModuleName modules) =
  MkProgram annotation mainModuleName (map eliminateDoModule modules)
