-- Algorithm W for a small lambda calculus with let-polymorphism, Int and Bool.
-- Self-contained (Prelude, Data.List and Data.String only), for the lambda-base codegen:
-- `main` returns the inferred type of each example, one per line.
module HindleyMilner

import Data.List
import Data.String

%default covering

public export
data Ty = TVar Int | TInt | TBool | TArr Ty Ty

public export
data Scheme = Forall (List Int) Ty

public export
data Expr
  = Var String
  | Lam String Expr
  | App Expr Expr
  | Let String Expr Expr
  | LitI Int
  | LitB Bool
  | If Expr Expr Expr

-- *** Substitutions

public export
Subst : Type
Subst = List (Int, Ty)

-- First-order versions of the Prelude's `elem`, `lookup` and `nub`: the generic
-- ones go through Foldable and Eq dictionaries at run time.
export
elemInt : Int -> List Int -> Bool
elemInt v [] = False
elemInt v (w :: ws) = if v == w then True else elemInt v ws

export
lookupInt : Int -> List (Int, a) -> Maybe a
lookupInt v [] = Nothing
lookupInt v ((w, t) :: rest) = if v == w then Just t else lookupInt v rest

export
lookupStr : String -> List (String, a) -> Maybe a
lookupStr x [] = Nothing
lookupStr x ((y, t) :: rest) = if x == y then Just t else lookupStr x rest

-- First-order `map`, `filter` and `++`: the Prelude's build a SnocList
-- accumulator and reverse it, two traversals and two allocations per element.
export
mapL : (a -> b) -> List a -> List b
mapL f [] = []
mapL f (x :: xs) = f x :: mapL f xs

export
filterL : (a -> Bool) -> List a -> List a
filterL p [] = []
filterL p (x :: xs) = if p x then x :: filterL p xs else filterL p xs

export
appendL : List a -> List a -> List a
appendL [] ys = ys
appendL (x :: xs) ys = x :: appendL xs ys

export
nubInt : List Int -> List Int
nubInt = go []
  where
    go : List Int -> List Int -> List Int
    go seen [] = []
    go seen (v :: vs) = if elemInt v seen then go seen vs else v :: go (v :: seen) vs

export
apply : Subst -> Ty -> Ty
apply s (TVar v) = case lookupInt v s of
  Just t => t
  Nothing => TVar v
apply s (TArr a b) = TArr (apply s a) (apply s b)
apply s t = t

-- `compose s2 s1` applies s1, then s2.
export
compose : Subst -> Subst -> Subst
compose s2 s1 = appendL (mapL (\(v, t) => (v, apply s2 t)) s1) s2

export
ftv : Ty -> List Int
ftv (TVar v) = [v]
ftv (TArr a b) = appendL (ftv a) (ftv b)
ftv _ = []

ftvScheme : Scheme -> List Int
ftvScheme (Forall vs t) = filterL (\v => not (elemInt v vs)) (ftv t)

applyScheme : Subst -> Scheme -> Scheme
applyScheme s (Forall vs t) = Forall vs (apply (filterL (\(v, _) => not (elemInt v vs)) s) t)

public export
Env : Type
Env = List (String, Scheme)

export
applyEnv : Subst -> Env -> Env
applyEnv s = mapL (\(x, sc) => (x, applyScheme s sc))

export
ftvEnv : Env -> List Int
ftvEnv [] = []
ftvEnv ((_, sc) :: rest) = appendL (ftvScheme sc) (ftvEnv rest)

-- *** Printing

indexOf : Int -> List Int -> Int
indexOf v [] = 0
indexOf v (w :: ws) = if v == w then 0 else 1 + indexOf v ws

showTy : (Int -> String) -> Ty -> String
showTy nm (TVar v) = nm v
showTy nm TInt = "Int"
showTy nm TBool = "Bool"
showTy nm (TArr a b) = left a ++ " -> " ++ showTy nm b
  where
    left : Ty -> String
    left t@(TArr _ _) = "(" ++ showTy nm t ++ ")"
    left t = showTy nm t

-- The type variables renamed a, b, c, ... in order of appearance.
export
pretty : Ty -> String
pretty t = showTy name t
  where
    name : Int -> String
    name v =
      let i = indexOf v (nubInt (ftv t)) in
      if i < 26 then cast (chr (97 + i)) else "t" ++ show i

-- *** Unification

bindVar : Int -> Ty -> Either String Subst
bindVar v t@(TVar w) = if v == w then Right [] else Right [(v, t)]
bindVar v t =
  if elemInt v (ftv t)
    then Left "occurs check: an infinite type"
    else Right [(v, t)]

export
unify : Ty -> Ty -> Either String Subst
unify (TArr a b) (TArr c d) = case unify a c of
  Left e => Left e
  Right s1 => case unify (apply s1 b) (apply s1 d) of
    Left e => Left e
    Right s2 => Right (compose s2 s1)
unify (TVar v) t = bindVar v t
unify t (TVar v) = bindVar v t
unify TInt TInt = Right []
unify TBool TBool = Right []
unify a b = Left ("cannot unify " ++ pretty a ++ " with " ++ pretty b)

-- *** Inference

-- Fresh variables n, n+1, ... for the quantified ones.
freshVars : List Int -> Int -> (Subst, Int)
freshVars [] n = ([], n)
freshVars (v :: vs) n = let (s, n') = freshVars vs (n + 1) in ((v, TVar n) :: s, n')

export
instantiate : Scheme -> Int -> (Ty, Int)
instantiate (Forall vs t) n = let (s, n') = freshVars vs n in (apply s t, n')

export
generalize : Env -> Ty -> Scheme
generalize env t = Forall (nubInt (filterL (\v => not (elemInt v (ftvEnv env))) (ftv t))) t

-- The next fresh variable is threaded through: infer env e n = (s, t, n').
infer : Env -> Expr -> Int -> Either String (Subst, Ty, Int)
infer env (Var x) n = case lookupStr x env of
  Nothing => Left ("unbound variable " ++ x)
  Just sc => let (t, n') = instantiate sc n in Right ([], t, n')
infer env (Lam x e) n = do
  let a = TVar n
  (s, t, n') <- infer ((x, Forall [] a) :: env) e (n + 1)
  pure (s, TArr (apply s a) t, n')
infer env (App f e) n = do
  let r = TVar n
  (s1, tf, n1) <- infer env f (n + 1)
  (s2, te, n2) <- infer (applyEnv s1 env) e n1
  s3 <- unify (apply s2 tf) (TArr te r)
  pure (compose s3 (compose s2 s1), apply s3 r, n2)
infer env (Let x e body) n = do
  (s1, t1, n1) <- infer env e n
  let env1 = applyEnv s1 env
  (s2, t2, n2) <- infer ((x, generalize env1 t1) :: env1) body n1
  pure (compose s2 s1, t2, n2)
infer env (LitI _) n = Right ([], TInt, n)
infer env (LitB _) n = Right ([], TBool, n)
infer env (If c a b) n = do
  (s1, tc, n1) <- infer env c n
  s2 <- unify tc TBool
  let s21 = compose s2 s1
  (s3, ta, n2) <- infer (applyEnv s21 env) a n1
  let s321 = compose s3 s21
  (s4, tb, n3) <- infer (applyEnv s321 env) b n2
  s5 <- unify (apply s4 ta) tb
  pure (compose s5 (compose s4 s321), apply s5 tb, n3)

export
typeOf : Expr -> String
typeOf e = case infer [] e 0 of
  Left err => "error: " ++ err
  Right (s, t, _) => pretty (apply s t)

-- *** Examples

export
lams : List String -> Expr -> Expr
lams xs e = foldr Lam e xs

export
apps : Expr -> List Expr -> Expr
apps = foldl App

export
examples : List (String, Expr)
examples =
  [ ("id", Lam "x" (Var "x"))
  , ("const", lams ["x", "y"] (Var "x"))
  , ("compose", lams ["f", "g", "x"] (App (Var "f") (App (Var "g") (Var "x"))))
  , ("twice", lams ["f", "x"] (App (Var "f") (App (Var "f") (Var "x"))))
  , ("S", lams ["x", "y", "z"] (apps (Var "x") [Var "z", App (Var "y") (Var "z")]))
  , ("let-poly", Let "id" (Lam "x" (Var "x"))
      (If (App (Var "id") (LitB True)) (App (Var "id") (LitI 1)) (LitI 0)))
  , ("two two", Let "two" (lams ["f", "x"] (App (Var "f") (App (Var "f") (Var "x"))))
      (App (Var "two") (Var "two")))
  , ("lambda-mono", Lam "f" (If (App (Var "f") (LitB True)) (App (Var "f") (LitI 1)) (LitI 0)))
  , ("self-apply", Lam "x" (App (Var "x") (Var "x")))
  ]

-- The lambda-base codegen observes the returned value: it has no printing FFI.
main : IO String
main = pure (unlines (map (\(name, e) => name ++ " : " ++ typeOf e) examples))
