module LambdaMachine.Transform.EliminateIdiom

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import Lib.Id

||| Decompose an application spine into head and arguments.
||| appSpine (f e1 e2 ... en) = (f, [e1, e2, ..., en])
appSpine : Tm -> (Tm, List Tm)
appSpine (TmApp _ f x) =
  let (hd, args) = appSpine f
  in (hd, args ++ [x])
appSpine tm = (tm, [])

||| ⟦[| f e1 ... en |]⟧ = ap (... (ap (pure f) e1) ...) en
||| where `ap` stands in for `<*>`
eliminateIdiom : Ann -> Tm -> Tm
eliminateIdiom ann tm =
  let (hd, args) = appSpine tm
      pureHd = TmApp ann (TmVar ann (MkId "pure")) hd
  in foldl (\acc, arg => TmApp ann (TmApp ann (TmVar ann (MkId "ap")) acc) arg) pureHd args

mutual
  export
  eliminateIdiomTm : Tm -> Tm
  eliminateIdiomTm tm@(TmVar {}) = tm
  eliminateIdiomTm tm@(TmHole {}) = tm
  eliminateIdiomTm (TmAbs x y t1) = TmAbs x y (eliminateIdiomTm t1)
  eliminateIdiomTm (TmApp x t1 t2) = TmApp x (eliminateIdiomTm t1) (eliminateIdiomTm t2)
  eliminateIdiomTm (TmLet x xs t1) = TmLet x (map eliminateIdiomBinding xs) (eliminateIdiomTm t1)
  eliminateIdiomTm (TmIf x scrutinee yes no) = TmIf x (eliminateIdiomTm scrutinee) (eliminateIdiomTm yes) (eliminateIdiomTm no)
  eliminateIdiomTm tm@(TmConstr {}) = tm
  eliminateIdiomTm (TmCase x t1 xs) = TmCase x (eliminateIdiomTm t1) (map eliminateIdiomCase xs)
  eliminateIdiomTm tm@(TmLiteral {}) = tm
  eliminateIdiomTm tm@(TmPrim {}) = tm
  eliminateIdiomTm (TmTuple x y) = TmTuple x (eliminateIdiomLMTuple y)
  eliminateIdiomTm tm@(TmSelect {}) = tm
  eliminateIdiomTm (TmArray x y) = TmArray x (eliminateIdiomLMArray y)
  eliminateIdiomTm tm@(TmPick {}) = tm
  eliminateIdiomTm tm@(TmAmbiguous {}) = tm
  eliminateIdiomTm (TmUsing ann names nums scope) = TmUsing ann names nums (eliminateIdiomTm scope)
  eliminateIdiomTm (TmDo ann block) = TmDo ann (eliminateIdiomDoBlock block)
  eliminateIdiomTm (TmIdiom ann tm) = eliminateIdiom ann (eliminateIdiomTm tm)
  eliminateIdiomTm (TmBang ann tm) = TmBang ann (eliminateIdiomTm tm)

  eliminateIdiomDoClause : DoClause -> DoClause
  eliminateIdiomDoClause (DoBinder ann varid tm) = DoBinder ann varid (eliminateIdiomTm tm)
  eliminateIdiomDoClause (DoLet ann varid tm) = DoLet ann varid (eliminateIdiomTm tm)
  eliminateIdiomDoClause (DoExpr ann tm) = DoExpr ann (eliminateIdiomTm tm)

  eliminateIdiomDoBlock : DoBlock -> DoBlock
  eliminateIdiomDoBlock (MkDoBlock ann init (ann', last)) =
    MkDoBlock ann (map eliminateIdiomDoClause init) (ann', eliminateIdiomTm last)

  export
  eliminateIdiomLMArray : LMArray -> LMArray
  eliminateIdiomLMArray (MkLMArray x y) = MkLMArray (eliminateIdiomTm x) (eliminateIdiomLMArray y)
  eliminateIdiomLMArray MkLMEmpty = MkLMEmpty

  export
  eliminateIdiomLMTuple : LMTuple -> LMTuple
  eliminateIdiomLMTuple (MkLMTuple x y) = MkLMTuple (eliminateIdiomTm x) (eliminateIdiomLMTuple y)
  eliminateIdiomLMTuple MkLMUnit = MkLMUnit

  export
  eliminateIdiomCase : CaseExpression -> CaseExpression
  eliminateIdiomCase (MkCase x y z) = MkCase x y (eliminateIdiomTm z)

  export
  eliminateIdiomBinding : Binding -> Binding
  eliminateIdiomBinding (MkBind x y xs z) = MkBind x y xs (eliminateIdiomTm z)

export
eliminateIdiomDecl : Decl -> Decl
eliminateIdiomDecl ft@(MkFuncType _ _ _) = ft
eliminateIdiomDecl (MkUsing ann ids nums) = MkUsing ann ids nums
eliminateIdiomDecl (MkFunc x mk y z) = MkFunc x mk y (eliminateIdiomBinding z)
eliminateIdiomDecl md@(MkData x y) = md
eliminateIdiomDecl (MkMutual x xs) = MkMutual x (map eliminateIdiomDecl xs)

export
eliminateIdiomModule : Module -> Module
eliminateIdiomModule (MkModule annotation name imports decls) =
  MkModule annotation name imports (map eliminateIdiomDecl decls)

export
eliminateIdiomProgram : Program -> Program
eliminateIdiomProgram (MkProgram annotation mainModuleName modules) =
  MkProgram annotation mainModuleName (map eliminateIdiomModule modules)
