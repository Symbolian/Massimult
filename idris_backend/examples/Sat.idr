-- A DPLL SAT solver: unit propagation, then a case split on a literal of a shortest
-- clause, for formulas generated in code. `main` returns the answers for two small
-- formulas and for a random 3-SAT instance, with the search nodes each one took.
--
-- `mode` picks how a split searches its two branches:
--   0: the first, then the second only if the first found no model;
--   1: both, always, and at the same time if the machine has workers for it.
-- On an unsatisfiable formula the two visit the same nodes. On a satisfiable one,
-- mode 0 stops at the first model and mode 1 still searches the whole tree: nothing
-- cancels the other branch. A model found is checked against the formula.
--
-- The search is the same as before (the split rule and the node counts are unchanged);
-- the work per node is not: literals compare with the primitive, not through the `Eq`
-- dictionary; a clause is walked once per assignment, not twice; every unit of a
-- propagation round is assigned in one walk over the formula; the shortest clause is
-- found with a bounded compare.
module Sat

import Data.List

%default covering

Clause : Type
Clause = List Int

Formula : Type
Formula = List Clause

-- *** Assigning literals

-- `l` is in the list: the primitive compare, not `Eq`'s dictionary.
elemInt : Int -> List Int -> Bool
elemInt l [] = False
elemInt l (x :: xs) = if x == l then True else elemInt l xs

-- Whether `x` or its negation `nx` is among the literals `ls`, in one walk: 1 for `x`, -1
-- for `nx`, 0 for neither.
lookupLit : Int -> Int -> List Int -> Int
lookupLit x nx [] = 0
lookupLit x nx (l :: ls) = if l == x then 1 else if l == nx then -1 else lookupLit x nx ls

-- What one walk over a clause finds when the literals `ls` are true.
data Simplified = Satisfied | Shortened Clause

-- The clause with every literal whose negation is in `ls` removed, or Satisfied if a
-- literal of `ls` is in it.
simplify : List Int -> Clause -> Simplified
simplify ls [] = Shortened []
simplify ls (x :: xs) =
  let s = lookupLit x (negate x) ls in
  if s == 1
    then Satisfied
    else case simplify ls xs of
      Satisfied => Satisfied
      Shortened xs' => Shortened (if s == -1 then xs' else x :: xs')

-- The formula with the literals `ls` true, or Nothing if a clause becomes empty.
assignAll : List Int -> Formula -> Maybe Formula
assignAll ls [] = Just []
assignAll ls (c :: cs) =
  case simplify ls c of
    Satisfied => assignAll ls cs
    Shortened [] => Nothing
    Shortened c' => case assignAll ls cs of
      Nothing => Nothing
      Just cs' => Just (c' :: cs')

-- Every unit clause's literal, in formula order.
units : Formula -> List Int
units [] = []
units ([l] :: cs) = l :: units cs
units (_ :: cs) = units cs

-- Two units of one round that contradict each other: assigned one at a time, the second
-- would empty the first's clause; assigned together, each would satisfy its own.
conflicting : List Int -> Bool
conflicting [] = False
conflicting (l :: ls) = elemInt (negate l) ls || conflicting ls

-- Assigns the unit clauses round by round until there are none, adding them to the
-- model: the same fixpoint as one unit at a time, in fewer walks over the formula.
propagate : List Int -> Formula -> Maybe (List Int, Formula)
propagate m f = case units f of
  [] => Just (m, f)
  ls => if conflicting ls then Nothing else case assignAll ls f of
    Nothing => Nothing
    Just f' => propagate (ls ++ m) f'

-- `xs` is shorter than `ys`, by walking both at once.
shorter : List Int -> List Int -> Bool
shorter [] [] = False
shorter [] (_ :: _) = True
shorter (_ :: _) [] = False
shorter (_ :: xs) (_ :: ys) = shorter xs ys

-- The first literal of a shortest clause.
shortest : Clause -> Formula -> Int
shortest best [] = case best of
  l :: _ => l
  [] => 0
shortest best (c :: cs) = shortest (if shorter c best then c else best) cs

splitLit : Formula -> Int
splitLit [] = 0
splitLit (c :: cs) = shortest c cs

-- *** The search

-- The nodes visited, whether a model was found, and the first one found.
data Res = MkRes Int Bool (List Int)

-- Both results, matched on every path: the caller is strict in both, so the machine
-- may evaluate the two calls at the same time.
join : Res -> Res -> Res
join (MkRes n False _) (MkRes k b m) = MkRes (n + k + 1) b m
join (MkRes n True m) (MkRes k _ _) = MkRes (n + k + 1) True m

-- The second branch only if the first found nothing.
orElse : Res -> Lazy Res -> Res
orElse (MkRes n True m) _ = MkRes (n + 1) True m
orElse (MkRes n False _) r = case r of
  MkRes k b m => MkRes (n + k + 1) b m

-- `branch` is top-level, not a `where` of `solve`: as a nested helper it
-- ran in parallel less well.
mutual
  solve : Int -> List Int -> Formula -> Res
  solve mode m f = case propagate m f of
    Nothing => MkRes 1 False []
    Just (m', []) => MkRes 1 True m'
    Just (m', f') =>
      let l = splitLit f' in
      if mode == 0
        then orElse (branch mode m' f' l) (branch mode m' f' (negate l))
        else join (branch mode m' f' l) (branch mode m' f' (negate l))

  branch : Int -> List Int -> Formula -> Int -> Res
  branch mode m f l = case assignAll [l] f of
    Nothing => MkRes 1 False []
    Just f' => solve mode (l :: m) f'

satisfies : List Int -> Formula -> Bool
satisfies m [] = True
satisfies m (c :: cs) = any (\l => elemInt l m) c && satisfies m cs

-- *** The formulas

-- A linear congruential generator; its high bits are the better ones.
next : Int -> Int
next x = mod (x * 1103515245 + 12345) 2147483648

draw : Int -> Int
draw x = mod (x `div` 65536) 32768

-- A variable in 1..n not in `seen`, and the generator's state after it.
freshVar : Int -> List Int -> Int -> (Int, Int)
freshVar n seen x =
  let x' = next x
      v = 1 + mod (draw x') n
  in if elemInt v seen then freshVar n seen x' else (v, x')

signed : Int -> Int -> Int
signed v x = if mod (draw x) 2 == 0 then v else negate v

clause3 : Int -> Int -> (Clause, Int)
clause3 n x0 =
  let (a, x1) = freshVar n [] x0
      (b, x2) = freshVar n [a] x1
      (c, x3) = freshVar n [a, b] x2
      x4 = next x3
      x5 = next x4
      x6 = next x5
  in ([signed a x4, signed b x5, signed c x6], x6)

-- `k` random clauses of three distinct variables out of `n`.
random3Sat : Int -> Int -> Int -> Formula
random3Sat n k x =
  if k <= 0
    then []
    else let (c, x') = clause3 n x in c :: random3Sat n (k - 1) x'

-- `p` pigeons in `h` holes: unsatisfiable when p > h. Variable (i - 1) * h + j says
-- pigeon i sits in hole j.
pigeons : Int -> Int -> Formula
pigeons p h =
  map (\i => map (var i) [1 .. h]) [1 .. p]
  ++ concatMap (\j => concatMap (\i => map (\k => [negate (var i j), negate (var k j)]) [i + 1 .. p]) [1 .. p - 1]) [1 .. h]
  where
    var : Int -> Int -> Int
    var i j = (i - 1) * h + j

small : Formula
small = [[1, 2], [negate 1, 3], [negate 2, negate 3], [2, 3]]

-- *** The report

answer : Int -> Formula -> String
answer mode f = case solve mode [] f of
  MkRes n False _ => "unsat, " ++ show n ++ " nodes"
  MkRes n True m =>
    (if satisfies m f then "sat, model checked, " else "sat, BAD MODEL, ")
    ++ show n ++ " nodes"

-- `n` variables and 4.3 * n clauses, near where random 3-SAT is hardest.
export
reportFor : Int -> Int -> Int -> String
reportFor n seed mode =
  if n < 3
    then "vars must be at least 3\n"
    else
      "small : " ++ answer mode small ++ "\n"
      ++ "pigeons 5 4 : " ++ answer mode (pigeons 5 4) ++ "\n"
      ++ "random " ++ show n ++ " seed " ++ show seed ++ " : "
      ++ answer mode (random3Sat n ((43 * n) `div` 10) seed) ++ "\n"

mode : Int
mode = 1

vars : Int
vars = 30

seed : Int
seed = 1

-- The lambda-base codegen observes the returned value: it has no printing FFI.
main : IO String
main = pure (reportFor vars seed mode)
