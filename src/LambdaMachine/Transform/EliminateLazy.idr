module LambdaMachine.Transform.EliminateLazy

import LambdaMachine.Compile.FreeVariables
import Data.List
import Data.String

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id
import Lib.Other

%default covering

-- Compiles the abstract `Lazy a` away after inference (Step 1.7 of
-- the pipeline, the REPL's re-inference): `Lazy a ~>
-- Unit -> a`, `Delay e ~> Internal.Lazy.delay e` (a partial application: `e`
-- is its one field, evaluated once when forced), `Force l ~> l {}`; a bare
-- `Delay`/`Force` becomes the function. The two functions are synthesized
-- into the comp module when a rewrite refers to them: no library module.
-- The same walk compiles `IORef a` away: `IORef t
-- ~> IOArray t`, the coercions `RefOfArray e` and `ArrayOfRef e` ~> `e` (a bare
-- one ~> `Internal.IORef.coerce`, the identity), a coercion pattern ~> its one
-- sub-pattern; so an IORef is a one-slot IOArray from here on.

lazyTypeId : Id
lazyTypeId = MkId "Internal.Lazy"

delayConstr, forceConstr, delayFun, forceFun : Id
delayConstr = MkId "Internal.Lazy.Delay"
forceConstr = MkId "Internal.Lazy.Force"
delayFun = MkId "Internal.Lazy.delay"
forceFun = MkId "Internal.Lazy.force"

ioRefTypeId : Id
ioRefTypeId = MkId "Internal.IORef"

ioArrayTypeId : Id
ioArrayTypeId = MkId "Internal.IOArray"

refOfArray, arrayOfRef, coerceFun : Id
refOfArray = MkId "Internal.IORef.RefOfArray"
arrayOfRef = MkId "Internal.IORef.ArrayOfRef"
coerceFun = MkId "Internal.IORef.coerce"

isCoercion : Id -> Bool
isCoercion c = c == refOfArray || c == arrayOfRef

-- STRef takes the same road: `STRef s t ~> STArray s t`, Data.STRef's coercions dropped
stRefTypeId, stArrayTypeId, stRefOfArray, stArrayOfRef : Id
stRefTypeId = MkId "Internal.STRef"
stArrayTypeId = MkId "Internal.STArray"
stRefOfArray = MkId "Internal.STRef.STRefOfArray"
stArrayOfRef = MkId "Internal.STRef.STArrayOfRef"

isSTCoercion : Id -> Bool
isSTCoercion c = c == stRefOfArray || c == stArrayOfRef

||| `Lazy t ~> Unit -> t` and `IORef t ~> IOArray t`, everywhere in a type.
export
eliminateLazyTy : Ty -> Ty
eliminateLazyTy (TCon ann c [t]) =
  if c == lazyTypeId then TArrow ann unitType (eliminateLazyTy t)
  else if c == ioRefTypeId then TCon ann ioArrayTypeId [eliminateLazyTy t]
  else TCon ann c [eliminateLazyTy t]
eliminateLazyTy (TCon ann c [s, t]) =
  if c == stRefTypeId then TCon ann stArrayTypeId [eliminateLazyTy s, eliminateLazyTy t]
  else TCon ann c [eliminateLazyTy s, eliminateLazyTy t]
eliminateLazyTy (TCon ann c ts) = TCon ann c (map eliminateLazyTy ts)
eliminateLazyTy (TArrow ann a b) = TArrow ann (eliminateLazyTy a) (eliminateLazyTy b)
eliminateLazyTy t@(TVar {}) = t

mutual
  eliminateLazyTm : Tm -> Tm
  eliminateLazyTm (TmApp ann (TmConstr cann c i a) x) =
    if c == forceConstr then TmApp ann (eliminateLazyTm x) (TmTuple ann MkLMUnit)
    else if c == delayConstr then TmApp ann (TmVar ann delayFun) (eliminateLazyTm x)
    else if isCoercion c || isSTCoercion c then eliminateLazyTm x
    else TmApp ann (TmConstr cann c i a) (eliminateLazyTm x)
  eliminateLazyTm (TmConstr ann c i a) =
    if c == delayConstr then TmVar ann delayFun
    else if c == forceConstr then TmVar ann forceFun
    else if isCoercion c || isSTCoercion c then TmVar ann coerceFun
    else TmConstr ann c i a
  eliminateLazyTm tm@(TmVar {}) = tm
  eliminateLazyTm tm@(TmHole {}) = tm
  eliminateLazyTm (TmAbs ann p t) = TmAbs ann (eliminateLazyPat p) (eliminateLazyTm t)
  eliminateLazyTm (TmApp ann f x) = TmApp ann (eliminateLazyTm f) (eliminateLazyTm x)
  eliminateLazyTm (TmLet ann bs t) =
    TmLet ann (map eliminateLazyBinding bs) (eliminateLazyTm t)
  eliminateLazyTm (TmIf ann c t e) =
    TmIf ann (eliminateLazyTm c) (eliminateLazyTm t) (eliminateLazyTm e)
  eliminateLazyTm (TmCase ann t cs) =
    TmCase ann (eliminateLazyTm t) (map eliminateLazyCase cs)
  eliminateLazyTm tm@(TmLiteral {}) = tm
  eliminateLazyTm tm@(TmPrim {}) = tm
  eliminateLazyTm (TmTuple ann tpl) = TmTuple ann (eliminateLazyLMTuple tpl)
  eliminateLazyTm tm@(TmSelect {}) = tm
  eliminateLazyTm (TmArray ann arr) = TmArray ann (eliminateLazyLMArray arr)
  eliminateLazyTm tm@(TmPick {}) = tm
  eliminateLazyTm tm@(TmAmbiguous {}) = tm
  eliminateLazyTm (TmUsing ann ns np t) = TmUsing ann ns np (eliminateLazyTm t)
  eliminateLazyTm (TmDo ann (MkDoBlock ann' init (ann'', last))) =
    TmDo ann (MkDoBlock ann' (map eliminateLazyDoClause init) (ann'', eliminateLazyTm last))
  eliminateLazyTm (TmIdiom ann t) = TmIdiom ann (eliminateLazyTm t)
  eliminateLazyTm (TmBang ann t) = TmBang ann (eliminateLazyTm t)

  eliminateLazyBinding : Binding -> Binding
  eliminateLazyBinding (MkBind ann v ps t) = MkBind ann v (map eliminateLazyPat ps) (eliminateLazyTm t)

  eliminateLazyCase : CaseExpression -> CaseExpression
  eliminateLazyCase (MkCase ann p t) = MkCase ann (eliminateLazyPat p) (eliminateLazyTm t)

  -- a coercion pattern (refused outside Data.IORef by CheckWorld) is its one sub-pattern
  eliminateLazyPat : Pattern -> Pattern
  eliminateLazyPat (PatternConstr ann c [p]) = if isCoercion c || isSTCoercion c then eliminateLazyPat p else PatternConstr ann c [eliminateLazyPat p]
  eliminateLazyPat (PatternConstr ann c ps) = PatternConstr ann c (map eliminateLazyPat ps)
  eliminateLazyPat (PatternTuple ann ps) = PatternTuple ann (map eliminateLazyPat ps)
  eliminateLazyPat (PatternArray ann ps) = PatternArray ann (map eliminateLazyPat ps)
  eliminateLazyPat p = p

  eliminateLazyLMTuple : LMTuple -> LMTuple
  eliminateLazyLMTuple MkLMUnit = MkLMUnit
  eliminateLazyLMTuple (MkLMTuple t rest) = MkLMTuple (eliminateLazyTm t) (eliminateLazyLMTuple rest)

  eliminateLazyLMArray : LMArray -> LMArray
  eliminateLazyLMArray MkLMEmpty = MkLMEmpty
  eliminateLazyLMArray (MkLMArray t rest) = MkLMArray (eliminateLazyTm t) (eliminateLazyLMArray rest)

  eliminateLazyDoClause : DoClause -> DoClause
  eliminateLazyDoClause (DoBinder ann v t) = DoBinder ann v (eliminateLazyTm t)
  eliminateLazyDoClause (DoLet ann v t) = DoLet ann v (eliminateLazyTm t)
  eliminateLazyDoClause (DoExpr ann t) = DoExpr ann (eliminateLazyTm t)

eliminateLazyConstr : Constr -> Constr
eliminateLazyConstr (MkConstr ann c tys) = MkConstr ann c (map eliminateLazyTy tys)

eliminateLazyDecl : Decl -> Decl
eliminateLazyDecl (MkFuncType ann x ty) = MkFuncType ann x (eliminateLazyTy ty)
eliminateLazyDecl (MkUsing ann ids nums) = MkUsing ann ids nums
eliminateLazyDecl (MkFunc ann mk ty b) = MkFunc ann mk (map eliminateLazyTy ty) (eliminateLazyBinding b)
eliminateLazyDecl (MkData ann (MkDataDecl dann tid tvs cs)) =
  MkData ann (MkDataDecl dann tid tvs (map eliminateLazyConstr cs))
eliminateLazyDecl (MkMutual ann xs) = MkMutual ann (map eliminateLazyDecl xs)

eliminateLazyModule : Module -> Module
eliminateLazyModule (MkModule ann name imports decls) =
  MkModule ann name imports (map eliminateLazyDecl decls)

||| The functions the rewrites refer to: `delay x u = x` (a partial
||| application holds `x` as its one field), `force l = l {}` and the identity
||| `coerce x = x` a bare IORef coercion becomes.
lazyLib : List Decl
lazyLib =
  [ MkFunc emptyAnn (Just 1) Nothing
      (MkBind emptyAnn coerceFun [PatternVar emptyAnn (MkId "x")] (TmVar emptyAnn (MkId "x")))
  , MkFunc emptyAnn (Just 2) Nothing
      (MkBind emptyAnn delayFun [PatternVar emptyAnn (MkId "x"), PatternVar emptyAnn (MkId "u")]
                                (TmVar emptyAnn (MkId "x")))
  , MkFunc emptyAnn (Just 1) Nothing
      (MkBind emptyAnn forceFun [PatternVar emptyAnn (MkId "l")]
                                (TmApp emptyAnn (TmVar emptyAnn (MkId "l")) (TmTuple emptyAnn MkLMUnit))) ]

||| Prepend the functions to the comp module -- the one module every later
||| stage reads -- when a rewrite left them free (first: a definition
||| precedes its uses). Idempotent.
withLazyLib : Program -> Program
withLazyLib prog = case getCompModule prog of
  Nothing => prog
  Just _ =>
    let fv = freeVariablesProg prog in
    if not (elem delayFun fv || elem forceFun fv || elem coerceFun fv) then prog
    else { modules $= map addLib } prog
  where
    addLib : Module -> Module
    addLib m = if m.name == compModuleNamespace then { decls := lazyLib ++ m.decls } m else m

||| `Lazy a ~> Unit -> a`, `Delay e ~> delay e`, `Force l ~> l {}`, the two
||| functions added when needed. Idempotent: nothing of `Lazy` survives, so
||| the result re-infers.
export
eliminateLazyProgram : Program -> Program
eliminateLazyProgram (MkProgram ann mainNs modules) =
  withLazyLib (MkProgram ann mainNs (map eliminateLazyModule modules))
