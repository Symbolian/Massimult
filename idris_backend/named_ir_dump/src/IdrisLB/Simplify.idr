||| The simplifier over the translated program (4.11): one set of local rewrites, applied
||| bottom-up to every function and repeated over the whole program until nothing changes
||| (at most `maxRounds` times), with the specialisation on known dictionaries once before
||| the rounds. Each rule takes work away from the machine and none duplicates any: a
||| redex is reduced only as far as `reduceRedex` puts its values in place, a leaf is put
||| in place only where nothing stays bound, and what goes into several alternatives of a
||| case runs in one of them.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Simplify

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import IdrisLB.SExp
import IdrisLB.Helpers
import IdrisLB.Term
import IdrisLB.PostPass
import IdrisLB.Specialise

%default covering

||| What the rules know about the program.
record Program where
  constructor MkProgram
  ||| the functions put in place of their calls (`leafFunctions`, the `inlinable` helpers)
  leaves : Leaves
  ||| each function's number of parameters
  arities : SortedMap String Nat
  ||| the variables of the `let`s in the function being simplified (`letVars`)
  lets : SortedSet String

||| The most rounds over the program.
maxRounds : Nat
maxRounds = 4

||| The most rewrites at one node in one round.
nodeFuel : Nat
nodeFuel = 8

||| A field a case can take apart without evaluating anything: forcing it, as every
||| engine does with the fields of the constructor a case takes apart, fires nothing and
||| cannot fail, so the case can be decided here. A box (`boxCase`) of such a value
||| sequences nothing either.
inert : Program -> LB -> Bool
inert _ (IntL _) = True
inert _ (Lam _ _) = True
inert _ (Tuple []) = True
inert p (Call f) = maybe False (> 0) (lookup f p.arities)
inert p (Inj _ _ (Tuple fs)) = all (inert p) fs
inert _ (Other (SList [SAtom "str", _])) = True
inert _ (Other (SList [SAtom "double", _])) = True
inert _ _ = False

||| The value of a comparison of two Int literals.
compareInts : String -> Integer -> Integer -> Maybe Bool
compareInts "eqInt" x y = Just (x == y)
compareInts "ltInt" x y = Just (x < y)
compareInts "leInt" x y = Just (x <= y)
compareInts "gtInt" x y = Just (x > y)
compareInts "geInt" x y = Just (x >= y)
compareInts _ _ _ = Nothing

||| The largest alternative `caseOfCase` copies, in atoms.
joinLimit : Nat
joinLimit = 8

||| `case (case x of A => C1; B => C2) of C1 => r1; C2 => r2` as `case x of A => r1; B => r2`,
||| where every result of the inner case, through nested cases, is a constructor with inert
||| fields or an error: the constructor is neither built nor taken apart. So Idris's `not`,
||| `&&` and `guard` in a condition become the branches they decide. An alternative that
||| several results select is copied, so it has at most `joinLimit` atoms.
caseOfCase : Program -> LB -> List Alt -> Maybe LB
caseOfCase p sc outer = do
  ks <- selected sc
  guard (all (\k => count (== k) ks <= 1 || maybe False ((<= joinLimit) . size . altRhs) (getAt k outer)) ks)
  push sc
  where
  fails : LB -> Bool
  fails (App (Op "error") _) = True
  fails _ = False

  -- the alternatives the results select, one for each result
  selected : LB -> Maybe (List Nat)
  selected (Case _ alts) = concat <$> traverse (selected . altRhs) alts
  selected e@(Inj _ k _) = if inert p e && k < length outer then Just [k] else Nothing
  selected e = if fails e then Just [] else Nothing

  free : List String
  free = nub (concatMap (freeVars . altRhs) outer)

  push : LB -> Maybe LB
  push (Case s alts) = Case s <$> traverse alt alts
    where
    alt : Alt -> Maybe Alt
    alt (MkAlt t v rhs) =
      let v' = if elem v free then freshFrom (free ++ freeVars rhs ++ bound rhs) v else v in
      MkAlt t v' <$> push (if v' == v then rhs else subst [(v, Var v')] rhs)
  push e@(Inj _ k payload) = (\(MkAlt _ v rhs) => subst [(v, payload)] rhs) <$> getAt k outer
  push e = Just e

||| `e` with its cases on known constructors decided.
decideCases : Program -> LB -> LB
decideCases p = bottomUp decide
  where
  decide : LB -> LB
  decide e@(Case sc@(Inj _ k payload) alts) =
    fromMaybe e $ do
      guard (inert p sc)
      MkAlt _ v rhs <- getAt k alts
      pure (subst [(v, payload)] rhs)
  decide e = e

||| The parameters of a leaf whose argument at a call is still to compute: not inert, nor
||| a variable or a field of one that is evaluated there. In the leaf's body put in place
||| of the call, a case on such a parameter is a case on a computation (`reduceRedexWith`).
waiting : Program -> List String -> List LB -> SortedSet String
waiting p ps args = foldl (\s, (x, a) => if waits a then insert x s else s) empty (zip ps args)
  where
  waits : LB -> Bool
  waits (Var y) = contains y p.lets
  waits (App (Sel _) [Var y]) = contains y p.lets
  waits a = not (inert p a)

||| One rewrite at the root of `e`, if one applies.
step : Program -> LB -> Maybe LB
-- a let: its values put in place, or dropped (`reduceRedex`)
step p e@(App (Lam ps@(_ :: _) body) args@(_ :: _)) =
  let e' = fst (reduceRedex p.lets ps body args) in
  if e' == e then Nothing else Just e'
-- a leaf function's call: its body, when nothing stays bound; a bigger one's only if a
-- known constructor among the arguments leaves little of it, as `GT` does in the
-- `compare x y /= GT` of an Idris `x <= y`
step p (App (Call f) args) = do
  (ps, body) <- lookup f p.leaves
  guard (length args >= length ps)
  let (e', keptAny) = reduceRedexWith p.lets (waiting p ps args) ps body args
  guard (not keptAny)
  if size body <= leafLimit || not (null (calledIn body)) then pure e' else do
    guard (any (\a => case a of Inj _ _ _ => inert p a; _ => False) args)
    let e'' = decideCases p e'
    guard (size e'' <= leafLimit + sum (map size args))
    pure e''
-- integer primitives on two literals
step _ (App (Op o) [IntL x, IntL y]) = IntL <$> foldPrim o x y
-- a select from a tuple: the field
step _ (App (Sel j) (Tuple fs :: rest)) = (\f => mkApp f rest) <$> getAt (minus j 1) fs
-- a case on a known constructor, its fields inert: the constructor's alternative
step p (Case sc@(Inj c k payload) alts) = do
  guard (inert p sc)
  MkAlt _ v rhs <- getAt k alts
  pure (subst [(v, payload)] rhs)
-- a case on a comparison of two literals: False is the first alternative, True the second
step _ (Case (App (Op o) [IntL x, IntL y]) alts@[_, _]) = do
  b <- compareInts o (wrap64 x) (wrap64 y)
  MkAlt _ v rhs <- getAt (if b then 1 else 0) alts
  guard (not (elem v (freeVars rhs)))
  pure rhs
-- a case on the known results of another case: the inner case, deciding the outer one
step p (Case sc@(Case _ _) alts) = caseOfCase p sc alts
-- `\xs => f as xs`, `f as` a partial application of a known function: `f as`
step p (Lam ps@(_ :: _) (App (Call f) args)) = do
  let n = length args
  guard (n >= length ps)
  let (pre, post) = splitAt (minus n (length ps)) args
  guard (post == map Var ps)
  guard (not (any (\a => any (\x => elem x ps) (freeVars a)) pre))
  arity <- lookup f p.arities
  guard (n <= arity)
  pure (mkApp (Call f) pre)
-- an application of an application, as a decided head leaves it: one application
step _ (App (App f as) bs) = Just (App f (as ++ bs))
step _ _ = Nothing

||| What the enclosing cases on variables decided: the variable, the position and tag of
||| the alternative it is under, the number of alternatives, the payload's variable.
Decided : Type
Decided = List (String, (Nat, String, Nat, String))

||| `env` without what a binder of `xs` hides: a variable bound again, or a payload
||| variable that no longer names the payload.
forget : List String -> Decided -> Decided
forget xs = filter (\(x, (_, _, _, pv)) => not (elem x xs) && not (elem pv xs))

||| The alternative of `alts` that a case decided as `(i, t, n)` takes: the one at the same
||| position, under the same tag (positional `_` tags only if both cases have `n`).
sameAlt : (Nat, String, Nat) -> List Alt -> Maybe Alt
sameAlt (i, t, n) alts = do
  a@(MkAlt t' _ _) <- getAt i alts
  guard (t == t' && (t /= "_" || length alts == n))
  pure a

||| The cases decided by the cases around them, top-down: inside the alternative for
||| constructor `C` of `case x`, a `case x` again is that alternative, its payload the
||| outer one's (Idris's case trees test a variable again for each clause that falls
||| through, and the translation completes the alternatives they leave out); and `C`
||| built from the fields of that payload, every one in order, is `x`. `x` is evaluated
||| already, so neither changes the order of anything.
known : Decided -> LB -> LB
known env (Lam ps b) = Lam ps (known (forget ps env) b)
known env (Case sc alts) =
  case decidedBy sc of
    Just (d, pv) => case sameAlt d alts of
      Just (MkAlt _ v rhs) => known env (subst [(v, Var pv)] rhs)
      Nothing => keep
    Nothing => keep
  where
  decidedBy : LB -> Maybe ((Nat, String, Nat), String)
  decidedBy (Var x) = (\(i, t, n, pv) => ((i, t, n), pv)) <$> lookup x env
  decidedBy _ = Nothing

  alt : Nat -> Alt -> Alt
  alt i (MkAlt t v rhs) =
    let env' = forget [v] env
        env'' = case sc of
                  Var x => if x /= v then (x, (i, t, length alts, v)) :: env' else env'
                  _ => env'
    in MkAlt t v (known env'' rhs)

  keep : LB
  keep = Case (known env sc) (zipWith alt [0 .. length alts] alts)
known env e@(Inj c _ (Tuple fs@(_ :: _))) =
  case find (\(_, (_, t, _, pv)) => t == c && rebuilt pv) env of
    Just (x, _) => Var x
    Nothing => mapChildren (known env) e
  where
  rebuilt : String -> Bool
  rebuilt pv = fs == map (\j => App (Sel j) [Var pv]) [1 .. length fs]
known env e = mapChildren (known env) e

||| The rules applied bottom-up: at each node after its subterms, as long as one applies,
||| after the cases decided by the cases around them (`known`). What a rewrite makes below
||| the node (a value put in place of a variable) is met in the next round.
simplifyTerm : Program -> LB -> LB
simplifyTerm p0 t =
  -- bound here, once: a `where` constant would be computed again at every node
  let p = { lets := letVars t } p0 in
  bottomUp (go p nodeFuel) (known [] t)
  where
  go : Program -> Nat -> LB -> LB
  go _ Z e = e
  go p (S k) e = maybe e (go p k) (step p e)

||| A function's body simplified under its own parameters: they stay, since the
||| function's arity is what its callers see.
simplifyFunc : Program -> Func -> Func
simplifyFunc p (MkFunc n (Lam ps b)) = MkFunc n (Lam ps (simplifyTerm p b))
simplifyFunc p (MkFunc n b) = MkFunc n (simplifyTerm p b)

arities : List Func -> SortedMap String Nat
arities fs = SortedMap.fromList (map arity fs)
  where
  arity : Func -> (String, Nat)
  arity (MkFunc n (Lam ps _)) = (n, length ps)
  arity (MkFunc n _) = (n, 0)

||| The helpers (`allHelperDefs`) as functions: their arities are known to the rules
||| although they are added to the program after the passes.
helperFuncs : List Func
helperFuncs = map (\(h, d) => MkFunc h (fromSExp d)) allHelperDefs

||| The `inlinable` helpers as leaves.
helperLeaves : Leaves
helperLeaves = mapMaybe leaf inlinable
  where
  leaf : String -> Maybe (String, (List String, LB))
  leaf h = case fromSExp <$> lookup h allHelperDefs of
    Just (Lam ps body) => Just (h, (ps, body))
    _ => Nothing

sameFuncs : List Func -> List Func -> Bool
sameFuncs fs gs = length fs == length gs && all (\(f, g) => f.name == g.name && f.body == g.body) (zip fs gs)

||| References to the functions of `arity` that are not a call with every parameter's
||| argument: an unapplied `call`, or a call with too few arguments.
partialRefs : SortedMap String Nat -> LB -> List String
partialRefs ar (App (Call f) args) =
  (if maybe False (\n => length args < n) (lookup f ar) then [f] else [])
  ++ concatMap (partialRefs ar) args
partialRefs ar (Call f) = [f]
partialRefs ar e = concatMap (partialRefs ar) (children e)

||| The elements of `xs` with their positions, from 0.
indexed : List a -> List (Nat, a)
indexed = go 0
  where
  go : Nat -> List a -> List (Nat, a)
  go _ [] = []
  go i (x :: xs) = (i, x) :: go (S i) xs

||| `xs` without the elements at the positions `is` (from 0).
dropAt : List Nat -> List a -> List a
dropAt is xs = map snd (filter (\(i, _) => not (elem i is)) (indexed xs))

||| The parameters a function never reads, dropped from it and from each call of it: the
||| argument is never evaluated, so passing it is only work. Not for a function referred to
||| other than by calls with every argument (a value, whose callers are not all seen); not
||| for `protected` (the entry and the kept names, read from outside); never the run's
||| tuple (4.7); and a function keeps one parameter, since a function without any is a
||| constant, which the engines evaluate where it is used.
export
dropUnused : SortedSet String -> List Func -> List Func
dropUnused protected fs =
  let ar = arities fs
      partials = SortedSet.fromList (concatMap (\f => partialRefs ar f.body) fs)
      drops = SortedMap.fromList (mapMaybe (unused partials) fs)
  in if null (SortedMap.toList drops) then fs
     else map (\f => MkFunc f.name (rewriteCalls drops (dropOwn drops f))) fs
  where
  unused : SortedSet String -> Func -> Maybe (String, List Nat)
  unused partials (MkFunc n (Lam ps b)) =
    if contains n protected || contains n partials then Nothing else
      let is : List Nat
          is = map fst (filter (\(_, p) => p /= runtimeName && fst (uses p b) == Z) (indexed ps))
          is' = if length is == length ps then drop 1 is else is
      in if null is' then Nothing else Just (n, is')
  unused _ _ = Nothing

  dropOwn : SortedMap String (List Nat) -> Func -> LB
  dropOwn drops (MkFunc n (Lam ps b)) = maybe (Lam ps b) (\is => mkLam (dropAt is ps) b) (lookup n drops)
  dropOwn _ f = f.body

  rewriteCalls : SortedMap String (List Nat) -> LB -> LB
  rewriteCalls drops = bottomUp call
    where
    call : LB -> LB
    call e@(App (Call f) args) = maybe e (\is => mkApp (Call f) (dropAt is args)) (lookup f drops)
    call e = e

||| The passes over the translated functions (4.11): the small helpers put in place and
||| the program simplified, the calls on known dictionaries specialised, then rounds of
||| the simplifier, each with the leaf functions of the program as the round before left
||| it and the parameters no function reads dropped (`dropUnused`), until a round changes
||| nothing. A `protected` name is no leaf: its calls stay, for what names it from outside
||| the program.
export
optimise : (ifaces : SortedSet String) -> (protected : SortedSet String) -> List Func -> List Func
optimise ifaces protected fs0 =
  let ar = arities (fs0 ++ helperFuncs)
      fs1 = map (simplifyFunc (MkProgram helperLeaves ar empty)) fs0
  in rounds maxRounds (specialiseDicts ifaces ar fs1)
  where
  rounds : Nat -> List Func -> List Func
  rounds Z fs = fs
  rounds (S k) fs =
    let dropped = dropUnused protected fs
        leaves = filter (\(n, _) => not (contains n protected)) (leafFunctions dropped)
        p = MkProgram (helperLeaves ++ leaves) (arities (dropped ++ helperFuncs)) empty
        fs' = map (simplifyFunc p) dropped
    in if sameFuncs fs fs' then fs else rounds k fs'
