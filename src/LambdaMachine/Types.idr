-- LambdaMachine.Types: Type inference for LambdaMachine

module LambdaMachine.Types

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors

import Data.Fin
import Data.List
import Data.List1
import Data.Vect
import Data.SortedMap
import Data.SortedSet
import Data.Stream
import Data.String

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty

import Lib.Control.EitherSt
import Lib.Id
import Lib.Other
import Lib.Pretty
import Lib.Directory

import Me.Russoul.Text.Range

import Text.PrettyPrint.Prettyprinter

%default covering

||| A type with the free variables listed first
public export
record Scheme where
  constructor Forall
  vars : List TypeVarId
  type : Ty

export
covering
Show Scheme where
  show (Forall [] ty) = show (prettyTy {ann = ()} 0 ty)
  show (Forall vars ty) = "forall " ++ unwords (map show vars) ++ " . " ++ show (prettyTy {ann = ()} 0 ty)

public export
TypeFunc : Type
TypeFunc = Ty -> Ty

||| A mapping from Variables (VarId and ConstrId) to Schemes
||| and a mapping from TypeId to DataDecls
public export
record TypeEnv where
   constructor MkEnv
   schemes : SortedMap Id Scheme
   kinds : SortedMap TypeId (List TypeVarId)

export
typeVarsOf : Ty -> List TypeVarId
typeVarsOf (TVar ann typeVarId _) =
  [typeVarId]
typeVarsOf (TArrow ann typeExprL typeExprR) =
  typeVarsOf typeExprL ++ typeVarsOf typeExprR
typeVarsOf (TCon ann typeId typeExprs) =
  concatMap typeVarsOf typeExprs

export
typeToScheme : Ty -> Scheme
typeToScheme ty = Forall ((sort . nub) $ typeVarsOf ty) ty

-- === Primitives

export
natType : Ty
natType = TCon emptyAnn (MkId "Num.Nat.Nat") []

export
intType : Ty
intType = TCon emptyAnn (MkId "Num.Int.Int") []

export
doubleType : Ty
doubleType = TCon emptyAnn (MkId "Num.Double.Double") []

export
boolType : Ty
boolType = TCon emptyAnn (MkId "Data.Bool.Bool") []

export
unitType : Ty
unitType = TCon emptyAnn (MkId "Internal.Unit") []

export
stringType : Ty
stringType = TCon emptyAnn (MkId "Data.String.String") []

export
worldType : Ty
worldType = TCon emptyAnn (MkId "Control.PrimIO.World") []

export
portType : Ty
portType = TCon emptyAnn (MkId "Control.PrimIO.Port") []

export
socketType : Ty
socketType = TCon emptyAnn (MkId "Control.Socket.Socket") []

||| The homogeneous, length-erased `Array a` of #[..] literals and the tuple operations.
export
arrayTy : Ty -> Ty
arrayTy t = TCon emptyAnn (MkId "Internal.Array") [t]

||| The mutable `IOArray a` of Data.IOArray: a handle to a store.
export
ioArrayTy : Ty -> Ty
ioArrayTy t = TCon emptyAnn (MkId "Internal.IOArray") [t]

||| The `IORef a` of Data.IORef: a one-slot IOArray, compiled away after inference
||| (the recipe of Lazy).
export
ioRefTy : Ty -> Ty
ioRefTy t = TCon emptyAnn (MkId "Internal.IORef") [t]

||| The ST region token, its arrays and its references (Control.ST): the
||| token is a type of its own, never World; an STRef is a one-slot STArray after inference.
export
stWorldTy : Ty -> Ty
stWorldTy s = TCon emptyAnn (MkId "Internal.STWorld") [s]

export
stArrayTy : Ty -> Ty -> Ty
stArrayTy s t = TCon emptyAnn (MkId "Internal.STArray") [s, t]

export
stRefTy : Ty -> Ty -> Ty
stRefTy s t = TCon emptyAnn (MkId "Internal.STRef") [s, t]

||| The typed channel `Chan a` of Control.Process: a handle datum.
export
chanTy : Ty -> Ty
chanTy t = TCon emptyAnn (MkId "Internal.Chan") [t]

||| Nested Internal.Tuple type with a Unit tail, as inferTuple builds for {a, b}.
export
tupleTy : List Ty -> Ty
tupleTy [] = TCon emptyAnn (MkId "Internal.Unit") []
tupleTy (t :: ts) = TCon emptyAnn (MkId "Internal.Tuple") [t, tupleTy ts]

||| The abstract `Lazy a` of the source language; EliminateLazy compiles it
||| to `Unit -> a` after inference.
export
lazyType : Ty -> Ty
lazyType t = TCon emptyAnn (MkId "Internal.Lazy") [t]

export
alphaVar : Ty
alphaVar = TVar emptyAnn (MkId "alpha") True

asyncType : Ty -> Ty
asyncType a = TCon emptyAnn "Internal.Async" [a]

tyvar : Id -> Ty
tyvar x = TVar emptyAnn x False

export
primSchemes : SortedMap Id Scheme
primSchemes = fromList [
  -- The bare-keyed rows below are unreachable by design: Qualify fully
  -- qualifies every surviving TmVar, and the live primops (arithmetic,
  -- comparisons, division) are reserved lexer tokens typed directly in
  -- InferTypes.infer. Kept as documentation of intent (prim_* mark future steps).
  (MkId "plusInt", Forall [] (intType :=> intType :=> intType)),
  (MkId "mulInt", Forall [] (intType :=> intType :=> intType)),
  (MkId "eqInt", Forall [] (intType :=> intType :=> boolType)),
  (MkId "subInt", Forall [] (intType :=> intType :=> intType)),
  -- prim_putStr/prim_getLine are LIVE reserved tokens now (InferTypes has the
  -- real World-threading signatures); rows kept only as documentation.
  (MkId "prim_putStr", Forall [] (stringType :=> worldType :=> worldType)),
  -- `Delay`/`Force`: the only way in and out of the abstract `Lazy a`.
  (MkId "Internal.Lazy.Delay", Forall [MkId "alpha"] (alphaVar :=> lazyType alphaVar)),
  (MkId "Internal.Lazy.Force", Forall [MkId "alpha"] (lazyType alphaVar :=> alphaVar)),
  -- the IORef coercions: Data.IORef's own way in and out of the abstract `IORef a`; EliminateLazy drops them
  (MkId "Internal.IORef.RefOfArray", Forall [MkId "alpha"] (ioArrayTy alphaVar :=> ioRefTy alphaVar)),
  (MkId "Internal.IORef.ArrayOfRef", Forall [MkId "alpha"] (ioRefTy alphaVar :=> ioArrayTy alphaVar)),
  -- the STRef coercions: Data.STRef's own
  (MkId "Internal.STRef.STRefOfArray", Forall [MkId "alpha", MkId "sigma"] (stArrayTy (tyvar "sigma") alphaVar :=> stRefTy (tyvar "sigma") alphaVar)),
  (MkId "Internal.STRef.STArrayOfRef", Forall [MkId "alpha", MkId "sigma"] (stRefTy (tyvar "sigma") alphaVar :=> stArrayTy (tyvar "sigma") alphaVar)),
  (MkId "Internal.Async.Pure", Forall ["alpha"] (tyvar "alpha" :=> asyncType (tyvar "alpha"))),
  (MkId "Internal.Async.Map", Forall ["alpha", "beta"] $
    (tyvar "alpha" :=> tyvar "beta") :=> asyncType (tyvar "alpha") :=> asyncType (tyvar "beta")
  ),
  (MkId "Internal.Async.Join", Forall ["alpha", "beta", "gamma"] $
    (tyvar "alpha" :=> tyvar "beta" :=> tyvar "gamma")
     :=>
    asyncType (tyvar "alpha")
     :=>
    asyncType (tyvar "beta")
      :=>
    asyncType (tyvar "gamma")
  ),
  (MkId "Internal.Async.await", Forall ["alpha"] $
    asyncType (tyvar "alpha") :=> tyvar "alpha"
  ),
  (MkId "Internal.Async.Bind", Forall ["alpha", "beta"] $
    asyncType (tyvar "alpha") :=> (tyvar "alpha" :=> asyncType (tyvar "beta")) :=> asyncType (tyvar "beta")
  )
]

export
primKinds : SortedMap TypeId (List TypeVarId)
primKinds = fromList [(MkId "Num.Int.Int",[]),
                      (MkId "Num.Double.Double",[]),
                      (MkId "Data.Bool.Bool",[]),
                      (MkId "Num.Nat.Nat",[]),
                      (MkId "Internal.Unit",[]),
                      (MkId "Internal.Tuple",[MkId "alpha", MkId "beta"]),
                      (MkId "Internal.Array",[MkId "alpha"]),
                      (MkId "Internal.IOArray",[MkId "alpha"]),
                      (MkId "Internal.IORef",[MkId "alpha"]),
                      (MkId "Internal.STWorld",[MkId "alpha"]),
                      (MkId "Internal.STArray",[MkId "alpha", MkId "beta"]),
                      (MkId "Internal.STRef",[MkId "alpha", MkId "beta"]),
                      (MkId "Internal.Chan",[MkId "alpha"]),
                      (MkId "Control.PrimIO.World",[]),
                      (MkId "Control.PrimIO.Port",[]),
                      (MkId "Control.Socket.Socket",[]),
                      (MkId "Data.String.String",[]),
                      (MkId "Internal.Lazy", [MkId "alpha"]),
                      (MkId "Internal.Async", [MkId "alpha"])]

export
emptyEnv : TypeEnv
emptyEnv = MkEnv empty empty

export
primEnv : TypeEnv
primEnv = MkEnv primSchemes primKinds

--
export
covering
Show TypeEnv where
  show env = unlines ((map show (Data.SortedMap.toList (schemes env)) ++ map show (Data.SortedMap.toList (kinds env))))

export
prettyPrintTypeEnv : TypeEnv -> String
prettyPrintTypeEnv env =
  let theSchemes = Data.SortedMap.toList (schemes env)
      filteresSchemes = filter (\(key,value) => case Data.SortedMap.lookup key primSchemes of
                                                  Nothing => True
                                                  Just _ => False) theSchemes
      schemesString = map (\(k,v) => show k ++ " : " ++ show v) filteresSchemes
      theKinds = Data.SortedMap.toList (kinds env)
      filteredKinds = filter (\(key,value) => case Data.SortedMap.lookup key primKinds of
                                                  Nothing => True
                                                  Just _ => False) theKinds
      kindsString = map (\(k,v) => show k ++ " : " ++ show v) filteredKinds
  in unlines schemesString ++ "\n" ++ unlines kindsString

export
extendSchemes : TypeEnv -> (VarId, Scheme) -> TypeEnv
extendSchemes env (x, s) = { schemes $= insert x s} env

export
extendKinds : TypeEnv -> (TypeId, List TypeVarId) -> TypeEnv
extendKinds env (x, s) = { kinds $= insert x s} env

export
findType : TypeEnv -> Id -> Maybe Ty
findType tenv id = do
  Forall ltv ty <- lookup id (schemes tenv)
  pure ty

export
typeVarsFor : TypeEnv -> TypeId -> Maybe (List TypeVarId)
typeVarsFor tenv tid = lookup tid (kinds tenv)

||| A substitution from type variables to types
public export
Subst : Type
Subst = SortedMap TypeVarId Ty

export
nullSubst : Subst
nullSubst = empty

||| Apply a substitution to a type
export
applySubstTy : Subst -> Ty -> Ty
applySubstTy s t@(TCon ann a args)  =
  let args' = map (applySubstTy s) args
  in TCon ann a args'
applySubstTy s t@(TVar ann a _) =
  case lookup a s of
    Just v => applySubstTy s v
    Nothing => t
applySubstTy s (TArrow ann t1 t2) = TArrow ann (applySubstTy s t1) (applySubstTy s t2)

||| Apply a substitution to a `TypeVarId`.
||| Assumes that this type variable has a solution in Σ.
export
applySubstTypeVarId : Subst -> TypeVarId -> Maybe Ty
applySubstTypeVarId s a =
  case lookup a s of
    Just v => Just (applySubstTy s v)
    Nothing => Nothing


||| Apply a substitution to a scheme
export
applySubstScheme : Subst -> Scheme -> Scheme
applySubstScheme s (Forall ltv ty) =
  let s' = foldr delete s ltv
  in Forall ltv $ applySubstTy s' ty

||| Apply a substitution to an environment
export
applySubstEnv : Subst -> TypeEnv -> TypeEnv
applySubstEnv s env = {schemes $= map (applySubstScheme s)} env

export
typeVarProvider : Stream TypeVarId
typeVarProvider = typeVarIds

||| Returns a set of free type variables of this type.
||| Does not unfold solved type-variables!
export
ftvTy : Ty -> SortedSet TypeVarId
ftvTy (TCon _ a args)   = foldr union empty (map ftvTy args)
ftvTy (TVar _ a _)      = insert a empty
ftvTy (TArrow _ t1 t2)  = union (ftvTy t1) (ftvTy t2)

||| Returns a set of free type variables of this scheme
export
ftvScheme : Scheme -> SortedSet TypeVarId
ftvScheme (Forall as t) = difference (ftvTy t) (fromList as)

||| Returns a set of free type variables of this environment
export
ftvEnv : TypeEnv -> SortedSet TypeVarId
ftvEnv env = foldr (union . ftvScheme) empty (values (schemes env))

||| The numeric types that integer literals can resolve to. The first six are
||| expanded into constructor spines by literalIntToNum; Num.Int.Int is the
||| machine-level 64-bit primitive, whose literal survives as it is.
export
numericLiteralTypes : List Ty
numericLiteralTypes = map (\id => TCon emptyAnn (MkId id) [])
  [ "Num.Nat.Nat"
  , "Num.BinNat.BinNat"
  , "Num.BinInt.BinInt"
  , "Num.BinPos.BinPos"
  , "Num.BinRat.BinRat"
  , "Num.Ternary.Ternary"
  , "Num.Int.Int"
  ]

||| True if `ty` is one of the numeric literal target types.
export
isNumericLiteralType : Ty -> Bool
isNumericLiteralType (TCon _ (MkId s) []) = s `elem` (the (List String)
  [ "Num.Nat.Nat"
  , "Num.BinNat.BinNat"
  , "Num.BinInt.BinInt"
  , "Num.BinPos.BinPos"
  , "Num.BinRat.BinRat"
  , "Num.Ternary.Ternary"
  , "Num.Int.Int"
  -- Double/String/World are deliberately NOT in numericLiteralTypes (integer
  -- literals never become them); they are here so bindH's narrowing filter
  -- accepts the singleton candidate set their literals carry.
  , "Num.Double.Double"
  , "Control.PrimIO.World"
  , "Data.String.String"
  ])
isNumericLiteralType _ = False

public export
record InferSt where
  constructor MkInferSt
  subst : Subst
  variables : Stream TypeVarId
  symbolTypes : List (FileName, Range, Ty)
  literalTypes : SortedMap LiteralId TypeVarId
  candidates : SortedMap TypeVarId (List Ty)
  overloadedSites : SortedMap Ann TypeVarId
  overloadedCands : SortedMap TypeVarId (Ann, List VarId)

InferM = EitherSt CompilerError InferSt

namespace One
  export
  fresh : InferM TypeVarId
  fresh = EitherSt.do
    st <- EitherSt.get
    let x :: xs = st.variables
    EitherSt.put ({variables := xs} st)
    pure x

namespace Many
  export
  fresh : (n : Nat) -> InferM (Vect n TypeVarId)
  fresh n = traverse (const One.fresh) (replicate n ())

-- `ann` is the use site: a type constant carries no annotation of its own, so the error
-- would otherwise print without a position
bindH : Ann -> TypeVarId -> Ty -> InferM ()
bindH ann a t = EitherSt.do
  --  We must apply the substitution here (unfolding all solved holes in the term recursively),
  --   otherwise we may miss the case where the to-be-solved type-var occurs in the solution somewhere behind a solve hole.
  --                    vvvvvvvvvvvvvvvvvvvvvvvvvvvvvvv
  if contains a (ftvTy (applySubstTy !(get <&> subst) t))
    then throw (InfiniteType ann a t)
    else EitherSt.do
      update {subst $= insert a t}
      -- Candidate narrowing: when binding to a ground type, check and filter the candidate set.
      -- If t still has free type variables the check is deferred until the chain resolves.
      st <- get
      case lookup a st.candidates of
        Nothing => unit
        Just cands =>
          let tResolved = applySubstTy st.subst t
          in if not (null (ftvTy tResolved))
               then unit
               else
                 let matching = filter (\c => isNumericLiteralType c && c == tResolved) cands
                 in case matching of
                      [] => throw (UnificationFail ann (TVar emptyAnn a False) t)
                      _  => update {candidates $= insert a matching}

export
setCandidates : TypeVarId -> List Ty -> InferM ()
setCandidates tv cands = update {candidates $= insert tv cands}

||| Create a singleton substitution that instantiates the given type-variable, unless:
|||  — Throws if the type-variable occurs in RHS "rigidly".
|||  — Returns an empty substitution if RHS is equal to the type-variable.
export
bind : Ann -> TypeVarId -> Ty -> InferM ()
bind ann a rhs@(TVar _ a' _) =
  if a == a'
    then EitherSt.unit
    else bindH ann a rhs
bind ann a rhs = bindH ann a rhs

resolve : Subst -> Ty -> Ty
resolve subst (TVar ann a r) = fromMaybe (TVar ann a r) (lookup a subst <&> resolve subst)
resolve subst other = other

mutual
  ||| Unification of types generates a substitution (or an error)
  export
  unify : Ann -> Ty -> Ty -> InferM ()
  unify ann lhs rhs = EitherSt.do
    unifyNu ann (resolve !(get <&> subst) lhs) (resolve !(get <&> subst) rhs)

  export
  unifyNu : Ann -> Ty -> Ty -> InferM ()
  unifyNu ann lhs@(TVar _ a rigida) rhs@(TVar _ b rigidb) =
    if rigida
    then
      if rigidb
      then
        if a == b
          then EitherSt.unit
          else throw (UnificationFail ann lhs rhs)
      else
        bind ann b lhs
    else
      bind ann a rhs
  unifyNu ann lhs@(TVar _ a rigida) t = EitherSt.do
    if rigida
      then throw (UnificationFail ann lhs t)
      else bind ann a t
  unifyNu ann t rhs@(TVar _ a rigida) = EitherSt.do
    if rigida
      then throw (UnificationFail ann t rhs)
      else bind ann a t
  unifyNu ann t1@(TCon _ a typesl) t2@(TCon _ b typesr) = EitherSt.do
    if a == b && length typesl == length typesr
      then unifyList ann typesl typesr
      else throw (UnificationFail ann t1 t2)
  unifyNu ann t1@(TArrow _ l r) t2@(TArrow _ l' r') = EitherSt.do
    unify ann l l'
    unify ann r r'
  unifyNu ann t1 t2 = throw (UnificationFail ann t1 t2)

  unifyList : Ann -> List Ty -> List Ty -> InferM ()
  unifyList ann (lh :: lt) (rh :: rt) = EitherSt.do
    unify ann lh rh
    unifyList ann lt rt
  unifyList _ [] [] = unit
  unifyList ann (lh :: lt) [] = error "unifyList"
  unifyList ann [] (rh :: rt) = error "unifyList"

||| Converting a scheme into a type by creating fresh names for each type variable,
||| that does not appear in the current typing environment.
export
instantiate : Scheme -> InferM Ty
instantiate (Forall as t) = EitherSt.do
  vars <- fresh (length as)
  let s = fromList $ zip as (map (flip (TVar emptyAnn) False) (toList vars))
  pure $ applySubstTy s t

||| Converting a type into a scheme by closing over all free type variables in a type scheme,
||| where free is not just not in the environment but also not in literals.
export
generalize : TypeEnv -> SortedMap LiteralId TypeVarId -> Subst -> Ty -> Scheme
generalize env literals subst t =
  let as = difference (ftvTy (applySubstTy subst t)) (ftvEnv (applySubstEnv subst env))
      as' = Prelude.toList $ difference as (fromList (values literals))
  in Forall as' t

||| Lookup a var in the environment
export
lookupEnvScheme : Ann -> TypeEnv -> TypeVarId -> InferM Ty
lookupEnvScheme ann env x = EitherSt.do
 case lookup x (schemes env) of
   Nothing => throw (UnboundVariable ann x)
   Just s => instantiate s

export
closeOver : (Subst, Ty) -> Scheme
closeOver (sub, ty) =
  let sc = generalize primEnv empty sub ty
  in {- TODO normalize-} sc
