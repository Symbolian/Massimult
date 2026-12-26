module LambdaMachine.Transform.RunMain

import Data.List
import Data.Maybe

import LambdaBase.Prim
import LambdaMachine.Annotation
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id

%default covering

-- `main : IO t` is run by the compiler: after inference the body `e` becomes
-- `case e of MkIO act => case act *FakeWorld of MkIORes x w => x`, the one
-- World mint, and main's type becomes `t` in the program and the environment.
-- Nothing else can mint a World: the literal has no surface syntax.

ioTypeId : TypeId
ioTypeId = MkId "Control.PrimIO.IO"

mkIOId, mkIOResId : ConstrId
mkIOId = MkId "Control.PrimIO.MkIO"
mkIOResId = MkId "Control.PrimIO.MkIORes"

actVar, resVar, worldVar : VarId
actVar = MkId "io_act"
resVar = MkId "io_res"
worldVar = MkId "io_world"

||| The payload of an `IO t`.
export
payloadOfIO : Ty -> Maybe Ty
payloadOfIO (TCon _ c [t]) = if c == ioTypeId then Just t else Nothing
payloadOfIO _ = Nothing

||| The action of a wrapped main, for emitting it as source.
export
unwrapMainTm : Tm -> Maybe Tm
unwrapMainTm (TmCase _ e [MkCase _ (PatternConstr _ c [PatternVar _ a])
                           (TmCase _ (TmApp _ (TmVar _ a') (TmPrim _ MkPrimWorld))
                                     [MkCase _ (PatternConstr _ c' [PatternVar _ x, PatternVar _ _]) (TmVar _ x')])]) =
  if c == mkIOId && c' == mkIOResId && a == a' && x == x' then Just e else Nothing
unwrapMainTm _ = Nothing

||| `case e of MkIO act => case act *FakeWorld of MkIORes x w => x`.
export
runMainTm : Tm -> Tm
runMainTm e =
  TmCase emptyAnn e
    [MkCase emptyAnn (PatternConstr emptyAnn mkIOId [PatternVar emptyAnn actVar])
      (TmCase emptyAnn (TmApp emptyAnn (TmVar emptyAnn actVar) (TmPrim emptyAnn MkPrimWorld))
        [MkCase emptyAnn (PatternConstr emptyAnn mkIOResId [PatternVar emptyAnn resVar, PatternVar emptyAnn worldVar])
                         (TmVar emptyAnn resVar)])]

runMainDecl : Id -> Decl -> Decl
runMainDecl mainId (MkFunc ann arity ty b@(MkBind bann x ps rhs)) =
  if x == mainId then MkFunc ann arity (ty >>= payloadOfIO) (MkBind bann x ps (runMainTm rhs))
                 else MkFunc ann arity ty b
runMainDecl mainId d@(MkFuncType ann x ty) =
  if x == mainId then MkFuncType ann x (fromMaybe ty (payloadOfIO ty)) else d
runMainDecl mainId (MkMutual ann ds) = MkMutual ann (map (runMainDecl mainId) ds)
runMainDecl _ d = d

||| Wrap `main` when its inferred type is `IO t`: the program's definition and
||| signature and the environment's scheme then say `t`. Idempotent.
export
runMainProgram : TypeEnv -> Program -> (TypeEnv, Program)
runMainProgram env prog =
  let mainId = withQualifiers prog.mainModuleName (MkId "main") in
  case the (Maybe Ty) (findType env mainId >>= payloadOfIO) of
    Nothing => (env, prog)
    Just t => ( extendSchemes env (mainId, typeToScheme t)
              , { modules $= map (\m => { decls $= map (runMainDecl mainId) } m) } prog )

||| The inverse on declarations, for emitting a wrapped program as source:
||| main's action and its `IO t` signature. A separate signature (a forward
||| declaration) is restored only when main's body is wrapped: a pure main keeps its type.
export
unwrapMainDecls : Id -> List Decl -> List Decl
unwrapMainDecls mainId decls = map unwrap decls
  where
    wrappedMain : Decl -> Bool
    wrappedMain (MkFunc _ _ _ (MkBind _ x _ rhs)) = x == mainId && isJust (unwrapMainTm rhs)
    wrappedMain (MkMutual _ ds) = any wrappedMain ds
    wrappedMain _ = False

    ioTy : Ty -> Ty
    ioTy t = TCon emptyAnn ioTypeId [t]

    unwrap : Decl -> Decl
    unwrap (MkFunc ann arity ty (MkBind bann x ps rhs)) =
      if x == mainId then case unwrapMainTm rhs of
                            Just e => MkFunc ann arity (map ioTy ty) (MkBind bann x ps e)
                            Nothing => MkFunc ann arity ty (MkBind bann x ps rhs)
                     else MkFunc ann arity ty (MkBind bann x ps rhs)
    unwrap (MkFuncType ann x ty) =
      if x == mainId && any wrappedMain decls then MkFuncType ann x (ioTy ty) else MkFuncType ann x ty
    unwrap (MkMutual ann ds) = MkMutual ann (map unwrap ds)
    unwrap d = d
