module LambdaMachine.CheckWorld

import LambdaBase.Prim
import LambdaMachine.Compile.Errors
import Data.List
import Data.Maybe
import Data.String
import Data.SortedMap

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Emit
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types

import Lib.Directory
import Lib.Id
import Lib.Other
import Lib.Pretty
import Me.Russoul.Text.Position
import Me.Russoul.Text.Range
import Text.PrettyPrint.Prettyprinter

%default covering

-- The World is linear (Control.PrimIO): a World-typed binder is used at most
-- once (dropping one is fine); checked after inference, binder by binder.

worldTy : TypeId
worldTy = MkId "Control.PrimIO.World"

||| The ST region token (Control.ST) is linear too.
stWorldTy : TypeId
stWorldTy = MkId "Internal.STWorld"

isWorld : Ty -> Bool
isWorld (TCon _ c []) = c == worldTy
isWorld (TCon _ c [_]) = c == stWorldTy
isWorld _ = False

||| The recorded, substituted type at a position, if it is World.
worldAt : Subst -> List (FileName, Range, Ty) -> Ann -> Bool
worldAt subst tys ann =
  any (\(f, r, t) => f == ann.file && r == toRange ann && isWorld (applySubstTy subst t)) tys

||| The declared field types of a constructor.
constrFields : TypeEnv -> Id -> List Ty
constrFields env c = case lookup c (schemes env) of
  Just (Forall _ ty) => args ty
  Nothing => []
  where
    args : Ty -> List Ty
    args (TArrow _ a b) = a :: args b
    args _ = []

||| The World-typed variables a pattern binds, with their positions.
worldVars : Subst -> TypeEnv -> List (FileName, Range, Ty) -> Pattern -> List (Ann, VarId)
worldVars subst env tys = go Nothing
  where
    go : Maybe Ty -> Pattern -> List (Ann, VarId)
    go declared (PatternVar ann v) =
      if worldAt subst tys ann || maybe False isWorld declared then [(ann, v)] else []
    go _ (PatternConstr _ c ps) = concat (zipWith go (map Just (constrFields env c) ++ replicate (length ps) Nothing) ps)
    go _ (PatternTuple _ ps) = concatMap (go Nothing) ps
    go _ (PatternArray _ ps) = concatMap (go Nothing) ps

||| Does the pattern bind `v`?
binds : VarId -> Pattern -> Bool
binds v (PatternVar _ x) = x == v
binds v (PatternConstr _ _ ps) = any (binds v) ps
binds v (PatternTuple _ ps) = any (binds v) ps
binds v (PatternArray _ ps) = any (binds v) ps

mutual
  ||| The uses of `v` in a term, up to a rebinding of `v`.
  uses : VarId -> Tm -> Nat
  uses v (TmVar _ x) = if x == v then 1 else 0
  uses v (TmAbs _ p t) = if binds v p then 0 else uses v t
  uses v (TmApp _ f x) = uses v f + uses v x
  uses v (TmLet _ bs t) =
    let shadowed = any (\b => b.x == v) bs
    in sum (map (usesB v) bs) + (if shadowed then 0 else uses v t)
  -- branches exclude each other: the most used one counts
  uses v (TmIf _ c t e) = uses v c + max (uses v t) (uses v e)
  uses v (TmCase _ s cs) = uses v s + foldl max 0 (map (\(MkCase _ p t) => if binds v p then 0 else uses v t) cs)
  uses v (TmTuple _ tpl) = usesTpl v tpl
  uses v (TmArray _ arr) = usesArr v arr
  uses v (TmUsing _ _ _ t) = uses v t
  uses v (TmIdiom _ t) = uses v t
  uses v (TmBang _ t) = uses v t
  uses v (TmDo _ (MkDoBlock _ init (_, last))) = usesDos v init last
  uses _ _ = 0

  -- a do binder of `v` hides it for the rest of the block
  usesDos : VarId -> List DoClause -> Tm -> Nat
  usesDos v [] last = uses v last
  usesDos v (DoBinder _ x t :: rest) last = uses v t + (if x == v then 0 else usesDos v rest last)
  usesDos v (DoLet _ x t :: rest) last = uses v t + (if x == v then 0 else usesDos v rest last)
  usesDos v (DoExpr _ t :: rest) last = uses v t + usesDos v rest last

  usesB : VarId -> Binding -> Nat
  usesB v (MkBind _ _ ps t) = if any (binds v) ps then 0 else uses v t

  usesTpl : VarId -> LMTuple -> Nat
  usesTpl _ MkLMUnit = 0
  usesTpl v (MkLMTuple t rest) = uses v t + usesTpl v rest

  usesArr : VarId -> LMArray -> Nat
  usesArr _ MkLMEmpty = 0
  usesArr v (MkLMArray t rest) = uses v t + usesArr v rest


record Ctx where
  constructor MkCtx
  subst : Subst
  env : TypeEnv
  tys : List (FileName, Range, Ty)

reused : (Ann, VarId) -> Nat -> List CompilerError
reused (ann, v) n =
  if n > 1
    then [OtherError ann ("World " ++ show v ++ " is used " ++ show n
                          ++ " times: a World is used at most once (Control.PrimIO)")]
    else []

mutual
  ||| Every World binder of a term, with the body it scopes over.
  checkTm : Ctx -> Tm -> List CompilerError
  checkTm c (TmAbs _ p t) = concatMap (\wv => reused wv (uses (snd wv) t)) (worldVars c.subst c.env c.tys p) ++ checkTm c t
  checkTm c (TmApp _ f x) = checkTm c f ++ checkTm c x
  checkTm c (TmLet _ bs t) = concatMap (checkLet c bs t) bs ++ concatMap (checkBinding c) bs ++ checkTm c t
  checkTm c (TmIf _ x y z) = checkTm c x ++ checkTm c y ++ checkTm c z
  checkTm c (TmCase _ s cs) =
    checkTm c s ++ concatMap (\(MkCase _ p t) => concatMap (\wv => reused wv (uses (snd wv) t)) (worldVars c.subst c.env c.tys p) ++ checkTm c t) cs
  checkTm c (TmTuple _ tpl) = checkTpl c tpl
  checkTm c (TmArray _ arr) = checkArr c arr
  checkTm c (TmUsing _ _ _ t) = checkTm c t
  checkTm c (TmIdiom _ t) = checkTm c t
  checkTm c (TmBang _ t) = checkTm c t
  checkTm c (TmDo _ (MkDoBlock _ init (_, last))) = concatMap (checkDo c) init ++ checkTm c last
  checkTm _ _ = []

  -- a plain let: the variable has its right-hand side's type and scopes
  -- over the body and the sibling bindings
  checkLet : Ctx -> List Binding -> Tm -> Binding -> List CompilerError
  checkLet c bs body (MkBind ann v [] rhs) =
    if worldAt c.subst c.tys (annotationTm rhs)
      then reused (ann, v) (uses v body + sum (map (usesB v) bs))
      else []
  checkLet _ _ _ _ = []

  checkBinding : Ctx -> Binding -> List CompilerError
  checkBinding c (MkBind _ _ ps t) =
    concatMap (\wv => reused wv (uses (snd wv) t)) (concatMap (worldVars c.subst c.env c.tys) ps) ++ checkTm c t

  checkTpl : Ctx -> LMTuple -> List CompilerError
  checkTpl _ MkLMUnit = []
  checkTpl c (MkLMTuple t rest) = checkTm c t ++ checkTpl c rest

  checkArr : Ctx -> LMArray -> List CompilerError
  checkArr _ MkLMEmpty = []
  checkArr c (MkLMArray t rest) = checkTm c t ++ checkArr c rest

  checkDo : Ctx -> DoClause -> List CompilerError
  checkDo c (DoBinder _ _ t) = checkTm c t
  checkDo c (DoLet _ _ t) = checkTm c t
  checkDo c (DoExpr _ t) = checkTm c t

checkDecl : Ctx -> Decl -> List CompilerError
checkDecl c (MkFunc _ _ _ b) = checkBinding c b
checkDecl c (MkMutual _ ds) = concatMap (checkDecl c) ds
checkDecl _ _ = []

-- No World inside a store (Data.IOArray): a world read
-- out of an array twice would make two chains. Reached through data only.

ioArrayTy : TypeId
ioArrayTy = MkId "Internal.IOArray"

||| An IORef is a one-slot store (Data.IORef): the same rule.
ioRefTy : TypeId
ioRefTy = MkId "Internal.IORef"

||| The ST stores (Control.ST): the element type is the last argument; the
||| region variable, a type variable, reaches nothing.
isStoreTy : TypeId -> Bool
isStoreTy c = c == ioArrayTy || c == ioRefTy || c == MkId "Internal.STArray" || c == MkId "Internal.STRef" || c == MkId "Internal.Chan"

||| The data declarations: a type's parameters and its constructors' field types.
DataDecls : Type
DataDecls = SortedMap TypeId (List TypeVarId, List Ty)

dataDecls : Program -> DataDecls
dataDecls prog = case getCompModule prog of
  Just m => fromList (mapMaybe decl m.decls)
  Nothing => empty
  where
    decl : Decl -> Maybe (TypeId, (List TypeVarId, List Ty))
    decl (MkData _ (MkDataDecl _ tid vs cs)) = Just (tid, (vs, concatMap (\(MkConstr _ _ fs) => fs) cs))
    decl _ = Nothing

||| One-shot replacement of a declaration's parameters (applySubstTy would re-apply
||| the substitution, and a parameter may be instantiated by a variable of its own name).
instantiate : SortedMap TypeVarId Ty -> Ty -> Ty
instantiate s t@(TVar _ v _) = fromMaybe t (lookup v s)
instantiate s (TArrow ann a b) = TArrow ann (instantiate s a) (instantiate s b)
instantiate s (TCon ann c args) = TCon ann c (map (instantiate s) args)

||| What a type holds: its constructors' fields at these arguments, and the
||| arguments themselves (a builtin container has no declaration; a phantom is over-approximated).
holds : DataDecls -> TypeId -> List Ty -> List Ty
holds ds c args = case lookup c ds of
  Just (vs, fs) => args ++ map (instantiate (fromList (zip vs args))) fs
  Nothing => args

||| Does the type name the store type directly?
mentionsStore : Ty -> Bool
mentionsStore (TCon _ c args) = isStoreTy c || any mentionsStore args
mentionsStore (TArrow _ a b) = mentionsStore a || mentionsStore b
mentionsStore _ = False

||| Structural equality, annotations ignored.
sameTy : Ty -> Ty -> Bool
sameTy (TVar _ a _) (TVar _ b _) = a == b
sameTy (TArrow _ a b) (TArrow _ c d) = sameTy a c && sameTy b d
sameTy (TCon _ c as) (TCon _ d bs) = c == d && length as == length bs && all (uncurry sameTy) (zip as bs)
sameTy _ _ = False

||| The walk below ends at a type already entered (a type, not a constructor: a
||| nested `Box (Box World)` is one constructor at two arguments) or at this depth,
||| which ends a non-regular recursion.
depthBound : Nat
depthBound = 64

||| Is a World reachable through data (never through a function)?
reachesWorld : DataDecls -> Nat -> List Ty -> Ty -> Bool
reachesWorld ds Z _ _ = False
reachesWorld ds (S k) seen t@(TCon _ c args) =
  c == worldTy || c == stWorldTy || (not (any (sameTy t) seen) && any (reachesWorld ds k (t :: seen)) (holds ds c args))
reachesWorld _ _ _ _ = False

||| Is a store whose elements reach a World reachable through data?
storeHoldsWorld : DataDecls -> Nat -> List Ty -> Ty -> Bool
storeHoldsWorld ds Z _ _ = False
storeHoldsWorld ds (S k) seen t@(TCon _ c args) =
  not (any (sameTy t) seen) &&
    ((isStoreTy c && any (reachesWorld ds depthBound []) args)
     || any (storeHoldsWorld ds k (t :: seen)) (holds ds c args))
storeHoldsWorld _ _ _ _ = False

||| Rule (a) over every recorded type, once per position.
checkStores : Subst -> Program -> List (FileName, Range, Ty) -> List CompilerError
checkStores subst prog tys =
  let ds = dataDecls prog
      tys' = map (\(f, r, t) => (f, r, applySubstTy subst t)) tys
      -- a program without the type anywhere (a position, a field) has nothing to check
      anyStore = any (\(_, _, t) => mentionsStore t) tys'
                 || any (\(_, fs) => any mentionsStore fs) (values ds)
      hits = if anyStore then filter (\(_, _, t) => storeHoldsWorld ds depthBound [] t) tys' else []
  in map err (nubBy (\(f1, r1, _), (f2, r2, _) => f1 == f2 && r1 == r2) hits)
  where
    err : (FileName, Range, Ty) -> CompilerError
    err (f, r, t) = OtherError (fromLoc f (Left r))
      ("a World inside a store or a channel: " ++ showPretty t
       ++ " -- a world kept in a store or sent in a message could be used twice (Data.IOArray, Control.Process)")

-- The IORef coercions RefOfArray and ArrayOfRef are Data.IORef's own,
-- the STRef coercions Data.STRef's, the mint prim_stWorld and the close prim_stClose
-- Control.ST's: anywhere else, or in a pattern, they would leak the
-- one-slot array behind a ref, or forge a region.

||| The file a private name belongs to, by the suffix of its path.
ownerOf : Id -> Maybe String
ownerOf c =
  if c == MkId "Internal.IORef.RefOfArray" || c == MkId "Internal.IORef.ArrayOfRef" then Just "Data/IORef.lm"
  else if c == MkId "Internal.STRef.STRefOfArray" || c == MkId "Internal.STRef.STArrayOfRef" then Just "Data/STRef.lm"
  else Nothing

isCoercion : Id -> Bool
isCoercion c = isJust (ownerOf c)

ownerOfPrim : Prim -> Maybe String
ownerOfPrim (MkPrimSTWorld _) = Just "Control/ST.lm"
ownerOfPrim MkPrimSTClose = Just "Control/ST.lm"
ownerOfPrim _ = Nothing

patConstrs : Pattern -> List (Ann, Id)
patConstrs (PatternConstr ann c ps) = (ann, c) :: concatMap patConstrs ps
patConstrs (PatternTuple _ ps) = concatMap patConstrs ps
patConstrs (PatternArray _ ps) = concatMap patConstrs ps
patConstrs _ = []

||| Every coercion of a declaration: in a term, or in a pattern (a case, a lambda, a clause).
coercionUses : Decl -> List (Ann, Id, Bool)
coercionUses (MkFunc _ _ _ (MkBind _ _ ps rhs)) =
  map (\(a, c) => (a, c, True)) (filter (isCoercion . snd) (concatMap patConstrs ps ++ concatMap inPats (allTerms rhs)))
  ++ mapMaybe inTerm (allTerms rhs)
  where
    inPats : Tm -> List (Ann, Id)
    inPats (TmCase _ _ cs) = concatMap (\(MkCase _ p _) => patConstrs p) cs
    inPats (TmAbs _ p _) = patConstrs p
    inPats _ = []
    inTerm : Tm -> Maybe (Ann, Id, Bool)
    inTerm (TmConstr ann c _ _) = if isCoercion c then Just (ann, c, False) else Nothing
    inTerm (TmPrim ann p) = if isJust (ownerOfPrim p) then Just (ann, MkId (show p), False) else Nothing
    inTerm _ = Nothing
coercionUses (MkMutual _ ds) = concatMap coercionUses ds
coercionUses _ = []

checkCoercions : Program -> List CompilerError
checkCoercions prog = case getCompModule prog of
  Nothing => []
  Just m => map err (filter foreign (concatMap coercionUses m.decls))
  where
    owner : Id -> String
    owner c = fromMaybe "Control/ST.lm" (ownerOf c)
    foreign : (Ann, Id, Bool) -> Bool
    foreign (ann, c, inPat) = inPat || not (isSuffixOf (owner c) ann.file)
    describe : String -> (String, String)
    describe "Control/ST.lm" = ("Control.ST", "a region is made and closed by runST (Control.ST)")
    describe "Data/STRef.lm" = ("Data.STRef", "an STRef is made by newSTRef and read by readSTRef (Data.STRef)")
    describe _ = ("Data.IORef", "an IORef is made by newIORef and read by readIORef (Data.IORef)")
    err : (Ann, Id, Bool) -> CompilerError
    err (ann, c, inPat) =
      let d = describe (owner c)
      in OtherError ann
           (getUnqualified c ++ (if inPat then " is not a pattern: " else " is " ++ fst d ++ "'s own: ") ++ snd d)

||| The World reuses of a program, after inference (the comp module holds
||| every declaration once), the stores no World may be reachable from, and
||| the IORef coercions kept inside Data.IORef.
export
checkWorld : Subst -> TypeEnv -> List (FileName, Range, Ty) -> Program -> List CompilerError
checkWorld subst env tys prog =
  let ctx = MkCtx subst env (filter (\(_, _, t) => isWorld (applySubstTy subst t)) tys)
  in case getCompModule prog of
       Just m => concatMap (checkDecl ctx) m.decls ++ checkStores subst prog tys ++ checkCoercions prog
       Nothing => []
