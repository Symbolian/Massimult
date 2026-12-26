||| What the passes over the translated program build on: helper dependencies, the reduction of a
||| redex, literal folding, the leaf functions, the prune.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.PostPass

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import IdrisLB.SExp
import IdrisLB.Prims
import IdrisLB.Helpers
import IdrisLB.Term

%default covering

||| The helpers (`allHelperDefs`) that `e` calls, each once.
export
helperCalls : SExp -> List String
helperCalls e = nub (filter (\f => isJust (lookup f allHelperDefs)) (calledIn (fromSExp e)))

||| The helpers `hs` and every helper their definitions call, in turn. A helper's body
||| calls the others by `call`, which the undefined-function stubs never see, so each
||| helper's dependencies are read from its own definition, not recorded where it is
||| used: `__Idris.strReverse` brings `__Idris.strReverseSmall` from any call site.
export
withDependencies : SortedSet String -> SortedSet String
withDependencies hs = go hs (Prelude.toList hs)
  where
  go : SortedSet String -> List String -> SortedSet String
  go done [] = done
  go done (h :: rest) =
    let new = filter (\d => not (contains d done)) (maybe [] helperCalls (lookup h allHelperDefs)) in
    go (foldl (flip insert) done new) (new ++ rest)

||| The helpers small enough to stand in for their calls (`IdrisLB.Simplify`): a call costs
||| a rewrite of its own, and on engine Matrima more at several workers.
export
inlinable : List String
inlinable = [intToCharName, bits64CountName, bits64DivName, bits64ModName]

||| An argument that can be copied into a body, however often the body uses it.
export
copyable : LB -> Bool
copyable (Var _) = True
copyable (IntL _) = True
copyable (Other (SList [SAtom "int", SAtom _])) = True
copyable _ = False

||| `v` as Massimult's 64-bit Int: two's complement, wrapping.
export
wrap64 : Integer -> Integer
wrap64 v =
  let m = v `mod` 18446744073709551616 in
  if m >= 9223372036854775808 then m - 18446744073709551616 else m

||| A bit operation on the 64-bit patterns of two Ints.
export
bits64Op : (Bits64 -> Bits64 -> Bits64) -> Integer -> Integer -> Integer
bits64Op f x y = wrap64 (cast {to = Integer} (f (cast x) (cast y)))

||| The value of an integer primitive on two literals, as every engine computes it
||| (`primitive-semantics-spec`, sections 1 and 3): arithmetic wraps at 64 bits, a
||| shift count is clamped into [0, 64]. Divisions are left to the engine (its
||| division by zero is an error, not a value).
export
foldPrim : String -> Integer -> Integer -> Maybe Integer
foldPrim "plusInt" x y = Just (wrap64 (x + y))
foldPrim "subInt" x y = Just (wrap64 (x - y))
foldPrim "mulInt" x y = Just (wrap64 (x * y))
foldPrim "andInt" x y = Just (bits64Op prim__and_Bits64 x y)
foldPrim "orInt" x y = Just (bits64Op prim__or_Bits64 x y)
foldPrim "xorInt" x y = Just (bits64Op prim__xor_Bits64 x y)
foldPrim "shiftLInt" x c = Just (wrap64 (x * pow2 (clamp c)))
  where clamp : Integer -> Integer
        clamp c = max 0 (min 64 c)
foldPrim "shiftRInt" x c =
  let k = max 0 (min 64 c) in
  Just (if k == 64 then (if x < 0 then -1 else 0) else x `div` pow2 k)
foldPrim "ushiftRInt" x c =
  let k = max 0 (min 64 c) in
  Just (wrap64 ((x `mod` 18446744073709551616) `div` pow2 k))
foldPrim _ _ _ = Nothing

||| The most atoms the copies of a value put into several branches may add (`oncePerPath`).
branchLimit : Nat
branchLimit = 128

||| The variables of the `let`s in `e`: one of them may still be to compute where it is used.
export
letVars : LB -> SortedSet String
letVars e = fromList (go e)
  where
  go : LB -> List String
  go t@(App (Lam ps _) _) = ps ++ concatMap go (children t)
  go t = concatMap go (children t)

||| Whether `x` is used at most once on every path through `e`, not under a lambda, and the
||| cases that separate its uses are on a parameter, a payload or a field of one, not on a
||| computation or a `let` (`lets`): there the value can go into each branch. It is still
||| computed at most once, and waits for no computation it did not wait for as a `let`,
||| which would cost parallelism.
oncePerPath : (lets : SortedSet String) -> String -> LB -> Bool
oncePerPath lets x e = maybe False (<= 1) (go e)
  where
  allOf : List (Maybe Nat) -> Maybe Nat
  allOf = map sum . sequence

  evaluated : LB -> Bool
  evaluated (Var y) = not (contains y lets)
  evaluated (App (Sel _) [Var y]) = not (contains y lets)
  evaluated _ = False

  -- the most uses on a path; Nothing: under a lambda, or on branches of a computed case
  go : LB -> Maybe Nat
  go (Var a) = Just (if a == x then 1 else 0)
  go (Lam ps b) = if elem x ps || fst (uses x b) == 0 then Just 0 else Nothing
  go (Case sc alts) = do
    n <- go sc
    ns <- traverse (\(MkAlt _ v r) => if v == x then Just 0 else go r) alts
    let branches = filter (> 0) ns
    guard (length branches <= 1 || evaluated sc)
    pure (n + foldl max 0 ns)
  go t = allOf (map go (children t))

||| A value that may go into several branches: a call, or a constructor without fields. Not
||| a case block, as the projections of Idris's pairs are: copied into each branch, those
||| made one benchmark 3 % slower on 4 workers.
movable : LB -> Bool
movable (App (Call _) _) = True
movable (Inj _ _ (Tuple [])) = True
movable _ = False

||| A `movable` value that is still to compute: the call.
computed : LB -> Bool
computed (App (Call _) _) = True
computed _ = False

data Decision = Drop | Put | Keep

Eq Decision where
  Drop == Drop = True
  Put == Put = True
  Keep == Keep = True
  _ == _ = False

||| The redex `(app (lam ps body) args)` reduced, every parameter decided at once: one
||| `body` does not use is dropped; one whose argument is a variable or a literal, or is
||| used once and not under a lambda, is put in place (`subst`, which renames a binder
||| that would capture a variable of it), and so is one used once on every path
||| (`oncePerPath`), if it is a call (`movable`) and its copies stay within `branchLimit`;
||| the others stay bound, so a value used more than once or under a lambda is still
||| computed once. Arguments past the parameters apply to the result; parameters past the
||| arguments stay. Also whether a parameter had to stay bound. `waiting`: parameters of
||| `ps` whose own argument is still to compute, as a leaf's are where its body stands for
||| a call; a call does not go into the branches of a case on one of them either.
export
reduceRedexWith : (lets : SortedSet String) -> (waiting : SortedSet String) -> List String -> LB -> List LB -> (LB, Bool)
reduceRedexWith lets waiting ps body args =
  let k = min (length ps) (length args)
      (applied, unapplied) = splitAt k ps
      (now, later) = splitAt k args
      decided = zipWith (decide (union waiting lets)) applied now
      kept = mapMaybe (\(p, v, d) => if d == Keep then Just (p, v) else Nothing) decided
      put = mapMaybe (\(p, v, d) => if d == Put then Just (p, v) else Nothing) decided
      -- the parameters still bound are binders of the result too: `subst` renames one
      -- that would capture a variable of a value put in
  in (mkApp (subst put (mkLam (map fst kept ++ unapplied) body)) (map snd kept ++ later), not (null kept))
  where
  -- a constructor without fields waits for nothing: only the caller's `let`s count for it
  decide : (forCalls : SortedSet String) -> String -> LB -> (String, LB, Decision)
  decide forCalls x v =
    let (n, underLam) = uses x body in
    (x, v, if n == 0 then Drop
           else if copyable v || (n == 1 && not underLam) then Put
           else if not underLam && movable v && minus n 1 * size v <= branchLimit
                   && oncePerPath (if computed v then forCalls else lets) x body then Put
           else Keep)

||| `reduceRedexWith` for a redex of the program's own, a `let`: no parameter is waiting.
export
reduceRedex : (lets : SortedSet String) -> List String -> LB -> List LB -> (LB, Bool)
reduceRedex lets = reduceRedexWith lets empty

||| `seen` and the functions of `defs` that `names` reach through their calls.
reached : (defs : SortedMap String LB) -> (seen : SortedSet String) -> (names : List String) -> SortedSet String
reached defs seen [] = seen
reached defs seen (n :: ns) =
  if contains n seen
    then reached defs seen ns
    else case lookup n defs of
      Nothing => reached defs seen ns
      Just b => reached defs (insert n seen) (calledIn b ++ ns)

||| The largest leaf function the simplifier puts in place, in atoms.
export
leafLimit : Nat
leafLimit = 24

||| The largest wrapper (`leafFunctions`) put in place, in atoms: a call and a case on its
||| `Ordering`, as an Idris `x <= y` is once simplified, fits.
export
wrapperLimit : Nat
wrapperLimit = 32

||| The largest function without a call considered for a call on a known constructor, in
||| atoms: what is left of it, its cases on the constructor decided, is at most
||| `leafLimit` (`Simplify.step`).
export
decidedLimit : Nat
decidedLimit = 160

||| A leaf: its parameters and body.
public export
Leaves : Type
Leaves = List (String, (List String, LB))

||| The program's small leaf functions, by name, with their parameters and body: a
||| function with parameters whose body calls no function (`calledIn`), so inlining it
||| hides no recursion, of at most `leafLimit` atoms, and
||| with no effect (no World, no `prim_` operation, not the run's tuple, 4.7). Or a
||| wrapper, as Idris's `x <= y = compare x y /= GT`: it calls one function, always
||| (`wraps`), so in place that call is the caller's own. Not one that is part of a
||| recursion, as a function and its case block: which function of the cycle is the
||| recursive one matters to the passes that follow. A function
||| without a call may be bigger (`decidedLimit`); the simplifier puts such a one in place
||| only where a known constructor decides it.
export
leafFunctions : List Func -> Leaves
leafFunctions fs =
  -- bound here, once: a `where` constant would be built again for every function
  let defs = SortedMap.fromList (map (\f => (f.name, f.body)) fs) in
  mapMaybe (leaf defs) fs
  where
  -- the one call is not in an alternative nor under a lambda: there it would be a block
  -- of the program's, which stays a function (4.1)
  always : LB -> List String
  always (Call f) = [f]
  always (Lam _ _) = []
  always (Case sc _) = always sc
  always e = concatMap always (children e)

  -- a World or an effect primitive: in place, `unsafePerformIO`'s `(app f (world))` could
  -- make a closed effect, which engine Matrima fires once however often it runs (4.7)
  effectful : LB -> Bool
  effectful = anyTerm (\e => case e of
                               Other (SList [SAtom "world"]) => True
                               Op o => isPrefixOf "prim" o
                               _ => False)

  -- not a wrapper of a function that fires an effect: `unsafePerformIO` stays the one
  -- function that calls the World's mint
  wraps : SortedMap String LB -> String -> LB -> Bool
  wraps defs name body = case calledIn body of
    [] => True
    [f] => always body == [f] && not (maybe False effectful (lookup f defs))
           && not (contains name (reached defs empty [f]))
    _ => False

  leaf : SortedMap String LB -> Func -> Maybe (String, (List String, LB))
  leaf defs (MkFunc name (Lam ps@(_ :: _) body)) =
    if size body <= (if null (calledIn body) then decidedLimit else wrapperLimit)
       && not (effectful body) && not (elem runtimeName ps) && wraps defs name body
      then Just (name, (ps, body)) else Nothing
  leaf _ _ = Nothing

||| The functions of `fs` that `roots` reach through their calls, in their order. What
||| the passes left uncalled -- a leaf or a helper put in place at every call, a
||| function whose only caller was one of those -- is not emitted.
export
reachableFuncs : List String -> List Func -> List Func
reachableFuncs roots fs =
  let seen = reached (SortedMap.fromList (map (\f => (f.name, f.body)) fs)) empty roots
  in filter (\f => contains f.name seen) fs
