||| The translated program as a typed term, for the passes over it (`IdrisLB.PostPass`,
||| `IdrisLB.Specialise`): the forms of Massimult's loader (`LambdaBase.SExp.term`), each a
||| constructor, so a pass matches on `Lam` and `Case` instead of on the atoms "lam" and
||| "case", and the binding structure is read in one place (`freeVars`, `bound`, `subst`,
||| `uses`). The translation itself builds `SExp`s; `fromSExp` reads them and `toSExp` gives
||| back the same S-expression, so the file is rendered as before.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Term

import Data.List
import Data.Maybe
import Data.String
import IdrisLB.SExp

%default covering

mutual
  ||| A term. `Other` keeps the leaves no pass looks into (`double`, `str`, `world`,
  ||| `hole`, `y`) and any form the reader does not take apart, as they came.
  public export
  data LB : Type where
    Var : String -> LB
    Call : String -> LB
    Lam : List String -> LB -> LB
    App : LB -> List LB -> LB
    Tuple : List LB -> LB
    ||| constructor, its index in the family, the payload (a `Tuple`)
    Inj : String -> Nat -> LB -> LB
    Case : LB -> List Alt -> LB
    Sel : Nat -> LB
    Op : String -> LB
    IntL : Integer -> LB
    Other : SExp -> LB

  ||| `(alt TAG VAR RHS)`: the branch of constructor TAG (or `_`), its payload bound to VAR.
  public export
  data Alt : Type where
    MkAlt : (tag : String) -> (var : String) -> (rhs : LB) -> Alt

||| A top-level `(func NAME BODY)`.
public export
record Func where
  constructor MkFunc
  name : String
  body : LB

export
altVar : Alt -> String
altVar (MkAlt _ v _) = v

export
altRhs : Alt -> LB
altRhs (MkAlt _ _ r) = r

mutual
  ||| Structural equality.
  export
  eqLB : LB -> LB -> Bool
  eqLB (Var a) (Var b) = a == b
  eqLB (Call a) (Call b) = a == b
  eqLB (Lam ps a) (Lam qs b) = ps == qs && eqLB a b
  eqLB (App f as) (App g bs) = eqLB f g && eqList as bs
  eqLB (Tuple as) (Tuple bs) = eqList as bs
  eqLB (Inj c i a) (Inj d j b) = c == d && i == j && eqLB a b
  eqLB (Case a xs) (Case b ys) = eqLB a b && eqAlts xs ys
  eqLB (Sel i) (Sel j) = i == j
  eqLB (Op a) (Op b) = a == b
  eqLB (IntL a) (IntL b) = a == b
  eqLB (Other a) (Other b) = a == b
  eqLB _ _ = False

  eqList : List LB -> List LB -> Bool
  eqList [] [] = True
  eqList (a :: as) (b :: bs) = eqLB a b && eqList as bs
  eqList _ _ = False

  eqAlts : List Alt -> List Alt -> Bool
  eqAlts [] [] = True
  eqAlts (MkAlt c v a :: xs) (MkAlt d w b :: ys) = c == d && v == w && eqLB a b && eqAlts xs ys
  eqAlts _ _ = False

export
Eq LB where
  (==) = eqLB

-- *** From and to S-expressions

atomsOf : List SExp -> Maybe (List String)
atomsOf = traverse (\x => case x of SAtom a => Just a; _ => Nothing)

parseNat : String -> Maybe Nat
parseNat t =
  if t /= "" && all isDigit (unpack t) && show (cast {to = Integer} t) == t
     then Just (cast (cast {to = Integer} t)) else Nothing

mutual
  ||| The term an S-expression is, as the loader reads it. What reads back differently
  ||| (`toSExp`) is kept as `Other`, so `toSExp (fromSExp e) == e` for every `e`.
  export
  fromSExp : SExp -> LB
  fromSExp e@(SAtom a) = Var a
  fromSExp e@(SList [SAtom "call", SAtom f]) = Call f
  fromSExp e@(SList [SAtom "lam", SList ps, b]) =
    maybe (Other e) (\xs => Lam xs (fromSExp b)) (atomsOf ps)
  fromSExp (SList (SAtom "app" :: f :: as)) = App (fromSExp f) (map fromSExp as)
  fromSExp (SList (SAtom "tuple" :: ts)) = Tuple (map fromSExp ts)
  fromSExp e@(SList [SAtom "inj", SAtom c, SAtom i, t]) =
    maybe (Other e) (\k => Inj c k (fromSExp t)) (parseNat i)
  fromSExp e@(SList (SAtom "case" :: sc :: alts)) =
    maybe (Other e) (Case (fromSExp sc)) (traverse readAlt alts)
  fromSExp e@(SList [SAtom "sel", SAtom i]) = maybe (Other e) Sel (parseNat i)
  fromSExp (SList [SAtom "op", SAtom o]) = Op o
  fromSExp e@(SList [SAtom "int", SAtom n]) =
    case parseInteger {a = Integer} n of
      Just k => if show k == n then IntL k else Other e
      Nothing => Other e
  fromSExp e = Other e

  readAlt : SExp -> Maybe Alt
  readAlt (SList [SAtom "alt", SAtom c, SAtom v, rhs]) = Just (MkAlt c v (fromSExp rhs))
  readAlt _ = Nothing

export
toSExp : LB -> SExp
toSExp (Var a) = SAtom a
toSExp (Call f) = SList [SAtom "call", SAtom f]
toSExp (Lam ps b) = SList [SAtom "lam", SList (map SAtom ps), toSExp b]
toSExp (App f as) = SList (SAtom "app" :: toSExp f :: map toSExp as)
toSExp (Tuple ts) = SList (SAtom "tuple" :: map toSExp ts)
toSExp (Inj c i t) = SList [SAtom "inj", SAtom c, SAtom (show i), toSExp t]
toSExp (Case sc alts) = SList (SAtom "case" :: toSExp sc :: map altSExp alts)
  where
  altSExp : Alt -> SExp
  altSExp (MkAlt c v r) = SList [SAtom "alt", SAtom c, SAtom v, toSExp r]
toSExp (Sel i) = SList [SAtom "sel", SAtom (show i)]
toSExp (Op o) = SList [SAtom "op", SAtom o]
toSExp (IntL i) = SList [SAtom "int", SAtom (show i)]
toSExp (Other e) = e

export
funcFromSExp : SExp -> Maybe Func
funcFromSExp (SList [SAtom "func", SAtom n, b]) = Just (MkFunc n (fromSExp b))
funcFromSExp _ = Nothing

export
funcToSExp : Func -> SExp
funcToSExp f = func f.name (toSExp f.body)

-- *** Builders

||| `f` applied to `args`, an application of an application run together, as `SExp.app`.
export
mkApp : LB -> List LB -> LB
mkApp f [] = f
mkApp (App f as) args = App f (as ++ args)
mkApp f args = App f args

||| `\ps => b`, or `b` without parameters.
export
mkLam : List String -> LB -> LB
mkLam [] b = b
mkLam ps b = Lam ps b

-- *** Reading a term


||| The immediate subterms, in order.
export
children : LB -> List LB
children (Lam _ b) = [b]
children (App f as) = f :: as
children (Tuple ts) = ts
children (Inj _ _ t) = [t]
children (Case sc alts) = sc :: map altRhs alts
children _ = []

||| `e` with `f` applied to each immediate subterm (binders unchanged).
export
mapChildren : (LB -> LB) -> LB -> LB
mapChildren f (Lam ps b) = Lam ps (f b)
mapChildren f (App g as) = App (f g) (map f as)
mapChildren f (Tuple ts) = Tuple (map f ts)
mapChildren f (Inj c i t) = Inj c i (f t)
mapChildren f (Case sc alts) = Case (f sc) (map (\(MkAlt c v r) => MkAlt c v (f r)) alts)
mapChildren _ e = e

||| `f` applied bottom-up: to each subterm after its own subterms.
export
bottomUp : (LB -> LB) -> LB -> LB
bottomUp f e = f (mapChildren (bottomUp f) e)

||| Whether some subterm satisfies `p`.
export
anyTerm : (LB -> Bool) -> LB -> Bool
anyTerm p e = p e || any (anyTerm p) (children e)

||| The size in atoms of the S-expression the term is written as.
export
size : LB -> Nat
size (Var _) = 1
size (Call _) = 2
size (Lam ps b) = 1 + length ps + size b
size (App f as) = 1 + size f + sum (map size as)
size (Tuple ts) = 1 + sum (map size ts)
size (Inj _ _ t) = 3 + size t
size (Case sc alts) = 1 + size sc + sum (map (\a => 3 + size (altRhs a)) alts)
size (Sel _) = 2
size (Op _) = 2
size (IntL _) = 2
size (Other e) = go e
  where
  go : SExp -> Nat
  go (SList xs) = foldl (\n, x => n + go x) 0 xs
  go _ = 1

||| The functions a term calls, in order of occurrence.
export
calledIn : LB -> List String
calledIn (Call f) = [f]
calledIn e = concatMap calledIn (children e)

||| The variables a term uses but does not bind, each once, in order of first use.
export
freeVars : LB -> List String
freeVars e = nub (go [] e)
  where
  go : List String -> LB -> List String
  go bnd (Var a) = if elem a bnd then [] else [a]
  go bnd (Lam ps b) = go (ps ++ bnd) b
  go bnd (Case sc alts) = go bnd sc ++ concatMap (\(MkAlt _ v r) => go (v :: bnd) r) alts
  go bnd t = concatMap (go bnd) (children t)

||| Every variable a term binds, anywhere in it.
export
bound : LB -> List String
bound (Lam ps b) = ps ++ bound b
bound (Case sc alts) = bound sc ++ concatMap (\(MkAlt _ v r) => v :: bound r) alts
bound e = concatMap bound (children e)

||| How often `x` occurs free in `e`, and whether an occurrence is under a `Lam` of `e`'s own.
export
uses : String -> LB -> (Nat, Bool)
uses x = go False
  where
  plus : (Nat, Bool) -> (Nat, Bool) -> (Nat, Bool)
  plus (n, u) (m, v) = (n + m, u || v)

  go : Bool -> LB -> (Nat, Bool)
  go inLam (Var a) = if a == x then (1, inLam) else (0, False)
  go inLam (Lam ps b) = if elem x ps then (0, False) else go True b
  go inLam (Case sc alts) =
    foldl plus (go inLam sc) (map (\(MkAlt _ v r) => if v == x then (0, False) else go inLam r) alts)
  go inLam e = foldl plus (0, False) (map (go inLam) (children e))

||| `x`, or if it is among `avoid`, the first of `x'1`, `x'2`, … that is not. `'` is a
||| character `escapeName` keeps, so the result is a plain symbol.
export
freshFrom : List String -> String -> String
freshFrom avoid x = if elem x avoid then go 1 else x
  where
  go : Nat -> String
  go k = let y = x ++ "'" ++ show k in if elem y avoid then go (S k) else y

mutual
  ||| `e` with each variable `s` names replaced where it is free, all at once (a value put
  ||| in is not substituted again): a `Lam` or an `Alt` that binds the name again hides it.
  ||| A binder that would capture a free variable of a value put in below it is renamed
  ||| (`freshFrom`), so a value can go anywhere its variable is.
  export
  subst : List (String, LB) -> LB -> LB
  subst [] e = e
  subst s e@(Var a) = fromMaybe e (lookup a s)
  subst s (Lam ps b) =
    let (ps', b') = under (filter (\(x, _) => not (elem x ps)) s) ps b in Lam ps' b'
  subst s (Case sc alts) = Case (subst s sc) (map alt alts)
    where
    alt : Alt -> Alt
    alt (MkAlt c v r) =
      case under (filter (\(x, _) => x /= v) s) [v] r of
        ([v'], r') => MkAlt c v' r'
        _ => MkAlt c v r
  subst s e = mapChildren (subst s) e

  ||| The binders `ps` of `b` and `b`, under the substitution `s`: the binders that would
  ||| capture a free variable of a value `s` puts into `b` renamed, in `b` too.
  under : List (String, LB) -> List String -> LB -> (List String, LB)
  under [] ps b = (ps, b)
  under s ps b =
    let fvb = freeVars b
        live = filter (\(x, _) => elem x fvb) s
        fvs = concatMap (freeVars . snd) live
    in if null live then (ps, b)
       else if not (any (\p => elem p fvs) ps) then (ps, subst live b)
       else let (ps', ren) = rename (fvs ++ fvb ++ bound b ++ ps ++ map fst s) fvs ps in
            (ps', subst (ren ++ live) b)

  rename : (avoid : List String) -> (fvs : List String) -> List String ->
           (List String, List (String, LB))
  rename _ _ [] = ([], [])
  rename avoid fvs (p :: rest) =
    if elem p fvs
       then let p' = freshFrom avoid p
                (rs, ren) = rename (p' :: avoid) fvs rest in
            (p' :: rs, (p, Var p') :: ren)
       else let (rs, ren) = rename avoid fvs rest in (p :: rs, ren)

||| `name: x y …` for a function whose body uses variables it does not bind.
export
openFunc : Func -> Maybe String
openFunc f =
  case freeVars f.body of
    [] => Nothing
    xs => Just (f.name ++ ": " ++ unwords xs)
