-- A parallel variant of the checker in HindleyMilner: the sub-terms of an
-- application or an `if` are checked independently and their results merged.
--
-- Algorithm W threads two things from one sub-term to the next: the fresh
-- variable counter and the substitution. Here neither is threaded:
--   - a node's type variables are numbered by its position in the term (node n
--     owns n * slot up to (n + 1) * slot - 1), and the term carries its sizes, so
--     a node knows where its children's numbers start without visiting them;
--   - each sub-term returns its own substitution, and the parent merges them by
--     unifying their bindings. A substitution is cut down to the variables of the
--     environment, the only ones another sub-term can share, so it stays small.
-- A `let` is still sequential: its body needs the scheme of the bound term.
--
-- `mode` picks the checker for the big term (0: W, 1: this one), `depth` its
-- size: 2^depth examples joined by `const`, a balanced tree.
module HindleyMilnerPar

import Data.List
import Data.String
import HindleyMilner

%default covering

mode : Int
mode = 1

depth : Nat
depth = 6

slot : Int
slot = 1024

-- *** The term with its sizes

data SExpr
  = SVar String
  | SLam Int String SExpr
  | SApp Int SExpr SExpr
  | SLet Int String SExpr SExpr
  | SLitI
  | SLitB
  | SIf Int SExpr SExpr SExpr

size : SExpr -> Int
size (SLam n _ _) = n
size (SApp n _ _) = n
size (SLet n _ _ _) = n
size (SIf n _ _ _) = n
size _ = 1

sized : Expr -> SExpr
sized (Var x) = SVar x
sized (Lam x e) = let e' = sized e in SLam (1 + size e') x e'
sized (App f e) =
  let f' = sized f
      e' = sized e
  in SApp (1 + size f' + size e') f' e'
sized (Let x e b) =
  let e' = sized e
      b' = sized b
  in SLet (1 + size e' + size b') x e' b'
sized (LitI _) = SLitI
sized (LitB _) = SLitB
sized (If c a b) =
  let c' = sized c
      a' = sized a
      b' = sized b
  in SIf (1 + size c' + size a' + size b') c' a' b'

-- *** Merging

-- Both results, matched on both on every path: a caller is strict in both, so
-- the machine may evaluate them at the same time. A caller cases on `both`
-- applied to the two calls themselves: under a `>>=` or a `Lazy` they would be
-- thunks in an argument, which do not run at the same time.
both : Either String a -> Either String b -> Either String (a, b)
both (Right a) (Right b) = Right (a, b)
both (Right _) (Left e) = Left e
both (Left e) (Right _) = Left e
both (Left e) (Left _) = Left e

-- The most general unifier of the equations of both substitutions.
merge : Subst -> Subst -> Either String Subst
merge s1 [] = Right s1
merge s1 ((v, t) :: rest) = case unify (apply s1 (TVar v)) (apply s1 t) of
  Left e => Left e
  Right s => merge (compose s s1) rest

restrict : Env -> Subst -> Subst
restrict env s = let vs = ftvEnv env in filterL (\(v, _) => elemInt v vs) s

-- *** Inference

inferP : Env -> SExpr -> Int -> Either String (Subst, Ty)
inferP env (SVar x) n = case lookupStr x env of
  Nothing => Left ("unbound variable " ++ x)
  Just sc => Right ([], fst (instantiate sc (n * slot + 1)))
inferP env (SLam _ x e) n =
  let a = TVar (n * slot) in
  case inferP ((x, Forall [] a) :: env) e (n + 1) of
    Left err => Left err
    Right (s, t) => Right (restrict env s, TArr (apply s a) t)
inferP env (SApp _ f e) n =
  case both (inferP env f (n + 1)) (inferP env e (n + 1 + size f)) of
    Left err => Left err
    Right ((s1, tf), (s2, te)) => app s1 tf s2 te
  where
    app : Subst -> Ty -> Subst -> Ty -> Either String (Subst, Ty)
    app s1 tf s2 te =
      let r = TVar (n * slot) in
      case merge s1 s2 of
        Left err => Left err
        Right s12 => case unify (apply s12 tf) (apply s12 (TArr te r)) of
          Left err => Left err
          Right s3 => let s = compose s3 s12 in Right (restrict env s, apply s r)
inferP env (SLet _ x e b) n = case inferP env e (n + 1) of
  Left err => Left err
  Right (s1, t1) =>
    let env1 = applyEnv s1 env in
    case inferP ((x, generalize env1 t1) :: env1) b (n + 1 + size e) of
      Left err => Left err
      Right (s2, t2) => Right (restrict env (compose s2 s1), t2)
inferP env SLitI n = Right ([], TInt)
inferP env SLitB n = Right ([], TBool)
inferP env (SIf _ c a b) n =
  let na = n + 1 + size c in
  case both (both (inferP env c (n + 1)) (inferP env a na)) (inferP env b (na + size a)) of
    Left err => Left err
    Right (((s1, tc), (s2, ta)), (s3, tb)) => cond s1 tc s2 ta s3 tb
  where
    cond : Subst -> Ty -> Subst -> Ty -> Subst -> Ty -> Either String (Subst, Ty)
    cond s1 tc s2 ta s3 tb = case merge s1 s2 of
      Left err => Left err
      Right s12 => case merge s12 s3 of
        Left err => Left err
        Right s123 => case unify (apply s123 tc) TBool of
          Left err => Left err
          Right s4 =>
            let s1234 = compose s4 s123 in
            case unify (apply s1234 ta) (apply s1234 tb) of
              Left err => Left err
              Right s5 => let s = compose s5 s1234 in Right (restrict env s, apply s tb)

typeOfP : Expr -> String
typeOfP e = case inferP [] (sized e) 0 of
  Left err => "error: " ++ err
  Right (s, t) => pretty (apply s t)

-- *** The big term

good : List Expr
good = map snd (take 7 examples)

leaf : Int -> Expr
leaf k = case drop (cast (mod k 7)) good of
  e :: _ => e
  [] => LitI 0

big : Nat -> Int -> Expr
big Z k = leaf k
big (S d) k = apps (lams ["x", "y"] (Var "x")) [big d (2 * k), big d (2 * k + 1)]

-- The examples, with this checker, and the big term with the one `m` picks.
export
reportFor : Nat -> Int -> String
reportFor d m =
  unlines (map (\(name, e) => name ++ " : " ++ typeOfP e) examples)
  ++ "big " ++ show d ++ " : " ++ (if m == 0 then typeOf else typeOfP) (big d 0) ++ "\n"

-- The lambda-base codegen observes the returned value: it has no printing FFI.
main : IO String
main = pure (reportFor depth mode)
