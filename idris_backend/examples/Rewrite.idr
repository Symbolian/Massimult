-- Term rewriting: a big ground term normalised, innermost first, with a fixed
-- set of rules for Peano arithmetic and Booleans. The rules are data: a node
-- tries the rules for its head symbol in order, matching each left-hand side
-- against its normal arguments.
--
-- Sub-terms share nothing, so the arguments of a node can be normalised at the
-- same time and no merge follows, unlike the checker in HindleyMilnerPar. The term
-- is `depth` levels of `and` over 2^depth small arithmetic facts; every fact is
-- true and `and` is strict in both arguments here, so all of them are computed.
module Rewrite

import Data.List

%default covering

data Term = V Int | F Int (List Term)

Subst : Type
Subst = List (Int, Term)

-- *** The symbols

zero, tt, ff : Term
zero = F 0 []
tt = F 1 []
ff = F 2 []

suc, neg : Term -> Term
suc x = F 3 [x]
neg x = F 4 [x]

add, mul, same, less, conj, disj, impl : Term -> Term -> Term
add x y = F 5 [x, y]
mul x y = F 6 [x, y]
same x y = F 7 [x, y]
less x y = F 8 [x, y]
conj x y = F 9 [x, y]
disj x y = F 10 [x, y]
impl x y = F 11 [x, y]

cond : Term -> Term -> Term -> Term
cond c a b = F 12 [c, a, b]

-- *** The rules

-- One constant list per head symbol, so a node tries only the rules for its
-- symbol. (With all 20 in one list, tried at every node, the scan was most of
-- the work.)

vx, vy : Term
vx = V 0
vy = V 1

addRules, mulRules, sameRules, lessRules : List (Term, Term)
addRules =
  [ (add zero vy, vy)
  , (add (suc vx) vy, suc (add vx vy)) ]
mulRules =
  [ (mul zero vy, zero)
  , (mul (suc vx) vy, add vy (mul vx vy)) ]
sameRules =
  [ (same zero zero, tt)
  , (same zero (suc vy), ff)
  , (same (suc vx) zero, ff)
  , (same (suc vx) (suc vy), same vx vy) ]
lessRules =
  [ (less vx zero, ff)
  , (less zero (suc vy), tt)
  , (less (suc vx) (suc vy), less vx vy) ]

negRules, conjRules, disjRules, implRules, condRules : List (Term, Term)
negRules = [(neg tt, ff), (neg ff, tt)]
conjRules = [(conj tt vx, vx), (conj ff vx, ff)]
disjRules = [(disj tt vx, tt), (disj ff vx, vx)]
implRules = [(impl vx vy, disj (neg vx) vy)]
condRules = [(cond tt vx vy, vx), (cond ff vx vy, vy)]

-- The rules for a head symbol (the `F` tags above).
rulesFor : Int -> List (Term, Term)
rulesFor 4 = negRules
rulesFor 5 = addRules
rulesFor 6 = mulRules
rulesFor 7 = sameRules
rulesFor 8 = lessRules
rulesFor 9 = conjRules
rulesFor 10 = disjRules
rulesFor 11 = implRules
rulesFor 12 = condRules
rulesFor _ = []

-- *** Matching

mutual
  matchTerm : Term -> Term -> Subst -> Maybe Subst
  matchTerm (V v) t s = Just ((v, t) :: s)
  matchTerm (F f ps) (F g ts) s = if f == g then matchArgs ps ts s else Nothing
  matchTerm (F _ _) (V _) s = Nothing

  matchArgs : List Term -> List Term -> Subst -> Maybe Subst
  matchArgs (p :: ps) (t :: ts) s = case matchTerm p t s of
    Just s' => matchArgs ps ts s'
    Nothing => Nothing
  matchArgs [] [] s = Just s
  matchArgs _ _ s = Nothing

-- The right-hand side of the first rule that matches, with the matched variables.
firstRule : List (Term, Term) -> Term -> Maybe (Term, Subst)
firstRule [] t = Nothing
firstRule ((l, r) :: rest) t = case matchTerm l t [] of
  Just s => Just (r, s)
  Nothing => firstRule rest t

-- *** Normalisation

-- Normal forms with the number of rewrites they took. Matching on them forces the
-- call that produces them, so `cons` is strict in both of its arguments and the
-- machine may evaluate them at the same time (as `both` in HindleyMilnerPar).
data Nf = MkNf Int Term
data Nfs = MkNfs Int (List Term)

cons : Nf -> Nfs -> Nfs
cons (MkNf n t) (MkNfs m ts) = MkNfs (n + m) (t :: ts)

count : Int -> Nf -> Nf
count n (MkNf m t) = MkNf (n + m) t

mutual
  -- `env` holds normal forms: a variable of a right-hand side needs no more work.
  eval : Subst -> Term -> Nf
  eval env (V v) = case lookup v env of
    Just t => MkNf 0 t
    Nothing => MkNf 0 (V v)
  eval env (F f args) = atRoot f (evalArgs env args)

  evalArgs : Subst -> List Term -> Nfs
  evalArgs env [] = MkNfs 0 []
  evalArgs env (a :: as) = cons (eval env a) (evalArgs env as)

  atRoot : Int -> Nfs -> Nf
  atRoot f (MkNfs n ts) =
    let t = F f ts in
    case firstRule (rulesFor f) t of
      Just (r, s) => count (n + 1) (eval s r)
      Nothing => MkNf n t

-- *** The big term

num : Int -> Term
num n = if n <= 0 then zero else suc (num (n - 1))

-- A true fact about small numbers, picked by `k`.
leaf : Int -> Term
leaf k =
  let a = num (1 + mod k 5)
      b = num (1 + mod k 7)
      c = num (1 + mod k 11)
  in case mod k 4 of
       0 => same (mul (add a b) c) (add (mul a c) (mul b c))
       1 => same (mul a (mul b c)) (mul (mul a b) c)
       2 => impl (less a (add a (suc b))) (neg (same (add a (suc b)) a))
       _ => cond (less c (add c a)) (same (add a b) (add b a)) ff

big : Nat -> Int -> Term
big Z k = leaf k
big (S d) k = conj (big d (2 * k)) (big d (2 * k + 1))

-- *** The report

symbol : Int -> String
symbol 1 = "true"
symbol 2 = "false"
symbol f = "symbol " ++ show f

showTerm : Term -> String
showTerm (F f []) = symbol f
showTerm (F f _) = "(" ++ symbol f ++ " ...)"
showTerm (V v) = "variable " ++ show v

export
reportFor : Nat -> String
reportFor d = case eval [] (big d 1) of
  MkNf n t => "big " ++ show d ++ " : " ++ showTerm t ++ ", " ++ show n ++ " rewrites\n"

depth : Nat
depth = 8

-- The lambda-base codegen observes the returned value: it has no printing FFI.
main : IO String
main = pure (reportFor depth)
