||| Analyses of the Idris IR: effects, free locals, Bool-valued functions, divisions.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Analysis

import Compiler.Common
import Control.Monad.Reader
import Control.Monad.State
import Core.CompileExpr
import Core.Context
import Core.FC
import Core.Name
import Core.Options
import Core.TT
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String
import Data.Vect
import GeneratedData
import Idris.Syntax
import Libraries.Utils.Path
import NamedDump
import System.File
import System.Info
import IdrisLB.SExp
import IdrisLB.Stdio
import IdrisLB.State
import IdrisLB.Prims

%default covering

-- *** Expressions

||| The `let`s Idris itself generates to keep effects in order: `act` where it inlines
||| `io_bind`, and `eff` where it erases a case on a constructor holding a `%World`
||| (`MkIORes`: in `io_bind`'s own definition, or in a bind written by hand). Both come
||| from the pinned compiler (`Compiler.Inline`, `Compiler.CompileExpr`); the pool's
||| `StdioRoutes` fails if a new compiler sequences effects any other way.
export
sequencesEffects : Name -> Bool
sequencesEffects (MN s _) = s == "act" || s == "eff"
sequencesEffects _ = False

export
isEff : Name -> Bool
isEff (MN s _) = s == "eff"
isEff _ = False

||| The World `v` was run on, when `v` is a call that ends in a local.
export
worldArgument : NamedCExp -> Maybe NamedCExp
worldArgument (NmApp _ _ as) =
  case last' as of
    Just a@(NmLocal {}) => Just a
    _ => Nothing
worldArgument _ = Nothing

export
collectLams : NamedCExp -> (List Name, NamedCExp)
collectLams (NmLam _ x body) = let (xs, b) = collectLams body in (x :: xs, b)
collectLams e = ([], e)

||| The immediate subexpressions.
export
children : NamedCExp -> List NamedCExp
children (NmLam _ _ b) = [b]
children (NmLet _ _ v b) = [v, b]
children (NmApp _ f as) = f :: as
children (NmCon _ _ _ _ as) = as
children (NmOp _ _ as) = toList as
children (NmExtPrim _ _ as) = as
children (NmForce _ _ e) = [e]
children (NmDelay _ _ e) = [e]
children (NmConCase _ sc alts d) =
  sc :: map (\(MkNConAlt _ _ _ _ b) => b) alts ++ toList d
children (NmConstCase _ sc alts d) =
  sc :: map (\(MkNConstAlt _ b) => b) alts ++ toList d
children _ = []

||| Whether `p` holds of `e` or of one of its subexpressions.
export
anyNode : (NamedCExp -> Bool) -> NamedCExp -> Bool
anyNode p e = p e || any (anyNode p) (children e)

||| Whether `e` mentions one of `xs` (bound or free: Idris's binders are unique).
export
mentions : List Name -> NamedCExp -> Bool
mentions xs = anyNode isOne
  where
  isOne : NamedCExp -> Bool
  isOne (NmLocal _ n) = elem n xs
  isOne _ = False

||| Whether `e` refers to one of the functions `fs`.
export
refersTo : SortedSet Name -> NamedCExp -> Bool
refersTo fs = anyNode isOne
  where
  isOne : NamedCExp -> Bool
  isOne (NmRef _ n) = contains n fs
  isOne _ = False

||| Whether evaluating `e` may run an `unsafePerformIO`, which Idris would have done
||| by now. A closure runs nothing yet.
export
firesEffects : Env -> NamedCExp -> Bool
firesEffects _ (NmLam {}) = False
firesEffects _ (NmDelay {}) = False
firesEffects env e = refersTo env.effects.mints e

||| The names `e` binds: lambda and let binders and the fields of case alternatives.
export
binders : NamedCExp -> List Name
binders (NmLam _ x b) = x :: binders b
binders (NmLet _ x v b) = x :: binders v ++ binders b
binders (NmConCase _ sc alts d) =
  binders sc ++ concatMap (\(MkNConAlt _ _ _ args b) => args ++ binders b) alts
  ++ maybe [] binders d
binders e = concatMap binders (children e)

||| Every local `e` mentions, with repetitions.
export
locals : NamedCExp -> List Name
locals (NmLocal _ n) = [n]
locals e = concatMap locals (children e)

||| The locals `e` mentions but does not bind, each once, in order of first
||| appearance. Idris's binders are unique, so a name bound inside `e` is never
||| also free in it.
export
freeLocals : NamedCExp -> List Name
freeLocals e = let bs = binders e in nub (filter (\n => not (elem n bs)) (locals e))

||| Nodes of an expression.
export
cexpSize : NamedCExp -> Nat
cexpSize e = 1 + sum (map cexpSize (children e))

||| A constant case on an exact Integer translates its default twice
||| (`knownSmallChain`) when the default has at most this many nodes.
export
knownSmallLimit : Nat
knownSmallLimit = 200

||| A case default of at most this many nodes is copied into every branch that
||| needs it; a bigger one becomes a function (`liftDefault`).
export
smallDefault : Nat
smallDefault = 8

||| `\x1 … xn => h a1 … am x1 … xn`, where neither `h` nor the `a`s mention the
||| `x`s, is `h a1 … am`. Idris wraps an under-applied function in such a lambda
||| (`{eta:i}`); without it the head stays a known function.
export
etaReduce : List Name -> NamedCExp -> Maybe NamedCExp
etaReduce xs@(_ :: _) body@(NmApp fc _ _) =
  let (h, as) = spine body
      (pre, post) = splitAt (minus (length as) (length xs)) as in
  if length as >= length xs && map localOf post == map Just xs
     && not (any (mentions xs) (h :: pre))
     then Just (if null pre then h else NmApp fc h pre)
     else Nothing
  where
  spine : NamedCExp -> (NamedCExp, List NamedCExp)
  spine (NmApp _ f as) = let (h, as0) = spine f in (h, as0 ++ as)
  spine e = (e, [])

  localOf : NamedCExp -> Maybe Name
  localOf (NmLocal _ n) = Just n
  localOf _ = Nothing
etaReduce _ _ = Nothing

export
altName : NamedConAlt -> Name
altName (MkNConAlt n _ _ _ _) = n

||| A constant 0 or 1. Idris has a Bool as the enum tag `B8 0`/`B8 1`, and a
||| comparison's result, which `intToBool` tests, as an `Int`.
export
bitValue : Constant -> Maybe Bool
bitValue (I 0) = Just False
bitValue (I 1) = Just True
bitValue (B8 0) = Just False
bitValue (B8 1) = Just True
bitValue _ = Nothing

||| The value of `Prelude.Basics.True` or `False`, Idris's Bool constructors.
export
boolConValue : Name -> Maybe Bool
boolConValue (NS ns (UN (Basic c))) =
  if ns /= mkNamespace "Prelude.Basics" then Nothing
  else case c of
         "True" => Just True
         "False" => Just False
         _ => Nothing
boolConValue _ = Nothing

||| The alternatives of a case on a Bool constructor, by value; Nothing for any
||| other case.
export
boolAltsOf : List NamedConAlt -> Maybe (List (Bool, NamedCExp))
boolAltsOf [] = Nothing
boolAltsOf alts = traverse one alts
  where
  one : NamedConAlt -> Maybe (Bool, NamedCExp)
  one (MkNConAlt n _ _ [] body) = (\b => (b, body)) <$> boolConValue n
  one _ = Nothing

||| Whether every value `e` can produce is 0 or 1: each of its results is the
||| constant 0 or 1 or a comparison primitive. (A case on such a value is how Idris
||| compiles `intToBool`, and every case on a `Bool` when the enumerations stay tags.)
export
isBoolValued : NamedCExp -> Bool
isBoolValued (NmPrimVal _ c) = isJust (bitValue c)
isBoolValued (NmOp _ op _) = isJust (comparison op)
isBoolValued (NmLet _ _ _ b) = isBoolValued b
isBoolValued (NmConCase _ _ alts d) =
  all (\(MkNConAlt _ _ _ _ b) => isBoolValued b) alts && all isBoolValued d
isBoolValued (NmConstCase _ _ alts d) =
  all (\(MkNConstAlt _ b) => isBoolValued b) alts && all isBoolValued d
isBoolValued (NmCrash {}) = True
isBoolValued _ = False

||| The comparison a function makes, when its body is nothing but a comparison
||| of two distinct parameters: `prim__lte_Int x y`, or Idris's `intToBool` of
||| it, a case mapping the comparison's 0 to False and the rest to True (as the
||| constant 0 and 1, or as the Bool constructors).
export
comparisonOf : (params : List Name) -> NamedCExp -> Maybe (String, PrimType, Name, Name)
comparisonOf params body = cmp body <|> viaCase body
  where
  cmp : NamedCExp -> Maybe (String, PrimType, Name, Name)
  cmp (NmOp _ op [NmLocal _ x, NmLocal _ y]) = do
    (o, ty) <- comparison op
    if x /= y && elem x params && elem y params then Just (o, ty, x, y) else Nothing
  cmp _ = Nothing

  -- the result for a comparison outcome `b` is the constant `b` itself
  isResult : Bool -> NamedCExp -> Bool
  isResult b (NmPrimVal _ r) = bitValue r == Just b
  isResult b (NmCon _ n _ _ []) = boolConValue n == Just b
  isResult _ _ = False

  keeps : List NamedConstAlt -> Maybe NamedCExp -> Bool -> Bool
  keeps alts dflt b =
    case find (\(MkNConstAlt c _) => bitValue c == Just b) alts of
      Just (MkNConstAlt _ r) => isResult b r
      Nothing => maybe False (isResult b) dflt

  viaCase : NamedCExp -> Maybe (String, PrimType, Name, Name)
  viaCase (NmConstCase _ sc alts dflt) =
    if all (\(MkNConstAlt c _) => isJust (bitValue c)) alts && keeps alts dflt True && keeps alts dflt False
       then cmp sc else Nothing
  viaCase _ = Nothing

-- *** Integer division

||| The value of an integer constant.
export
intValue : Constant -> Maybe Integer
intValue (I i) = Just (cast i)
intValue (I8 i) = Just (cast i)
intValue (I16 i) = Just (cast i)
intValue (I32 i) = Just (cast i)
intValue (I64 i) = Just (cast i)
intValue (BI i) = Just i
intValue (B8 i) = Just (cast i)
intValue (B16 i) = Just (cast i)
intValue (B32 i) = Just (cast i)
intValue (B64 i) = Just (cast i)
intValue _ = Nothing

||| Idris's `div` or `mod` on an Int-like type (`intLike`): True for `mod`, and the type.
export
division : PrimFn arity -> Maybe (Bool, PrimType)
division (Div ty) = if intLike ty then Just (False, ty) else Nothing
division (Mod ty) = if intLike ty then Just (True, ty) else Nothing
division _ = Nothing

||| A literal divisor other than 0, within -(2^63 - 1) .. 2^63 - 1 so that its
||| magnitude is an `Int`.
export
literalDivisor : NamedCExp -> Maybe Integer
literalDivisor (NmPrimVal _ c) = do
  v <- intValue c
  guard (v /= 0 && abs v < 9223372036854775808)
  pure v
literalDivisor _ = Nothing

||| Idris's `div` or `mod` of `x` by the literal `d` (`literalDivisor`). The Euclidean
||| remainder depends only on |d|, and for a positive divisor it is the floored one:
||| `mod x d` is `modInt x |d|`, one rewrite. `div x d` is the floored quotient by
||| |d| (`__Idris.euclidDiv`'s two branches for b > 0), negated for d < 0. A dividend
||| `x` that is not a variable or a constant is bound once by a redex.
export
literalDivision : Bool -> Integer -> SExp -> SExp
literalDivision True d x = opApp "modInt" [x, int (abs d)]
literalDivision False d x@(SAtom _) = signed (floorDiv x)
  where
  floorDiv : SExp -> SExp
  floorDiv n =
    ifThenElse (opApp "ltInt" [n, int 0])
      (opApp "subInt" [opApp "quotInt" [opApp "plusInt" [n, int 1], int (abs d)], int 1])
      (opApp "quotInt" [n, int (abs d)])
  signed : SExp -> SExp
  signed q = if d < 0 then opApp "subInt" [int 0, q] else q
literalDivision False d x = app (lams ["%%n"] (literalDivision False d (atom "%%n"))) [x]

||| The constant 0, as a literal or a literal cast (`cast-Integer-Int 0`).
export
isZero : NamedCExp -> Bool
isZero (NmPrimVal _ c) = intValue c == Just 0
isZero (NmOp _ (Cast _ _) [e]) = isZero e
isZero _ = False

export
isCrash : NamedCExp -> Bool
isCrash (NmCrash {}) = True
isCrash (NmOp _ Crash _) = True
isCrash _ = False

export
localAgainstZero : NamedCExp -> NamedCExp -> Maybe Name
localAgainstZero (NmLocal _ y) z = if isZero z then Just y else Nothing
localAgainstZero z (NmLocal _ y) = if isZero z then Just y else Nothing
localAgainstZero _ _ = Nothing

||| The local `y` of a test `y == 0`: the primitive, or a call of a function that
||| is an equality of its two parameters (`comparers`), as `==` on `Int` is.
export
zeroTested : SortedMap Name Comparer -> NamedCExp -> Maybe Name
zeroTested _ (NmOp _ (EQ _) [a, b]) = localAgainstZero a b
zeroTested fs (NmApp _ (NmRef _ f) as) = do
  cf <- lookup f fs
  guard (cf.op == "eq")
  (a, b) <- comparedArgs cf as
  localAgainstZero a b
zeroTested _ _ = Nothing

||| The zero test the Prelude puts in front of `div` and `mod`, `case y == 0 of
||| False => div x y` with the crash Idris adds for the missing `True`: a case on
||| `zeroTested` (its alternatives by value, `bits`), the False branch a `Div`/`Mod`
||| by the same local `y`, the True branch (or the default) a crash. Recognised by this shape, whatever the function
||| is called: the primitives raise Division by zero themselves
||| (`primitive-semantics-spec` 3), so the division alone is the translation, two
||| rewrites (`eqInt` and the case) cheaper. Returns the division.
export
zeroGuarded : SortedMap Name Comparer -> NamedCExp -> List (Bool, NamedCExp) -> Maybe NamedCExp ->
              Maybe NamedCExp
zeroGuarded fs sc bits dflt = do
  y <- zeroTested fs sc
  body <- lookup False bits
  crash <- lookup True bits <|> dflt
  guard (isCrash crash)
  NmOp _ o [_, NmLocal _ y'] <- Just body
    | _ => Nothing
  _ <- division o
  guard (y == y')
  pure body

||| A constant case's alternatives on 0 and 1, by value (the others left out).
export
bitAlts : List NamedConstAlt -> List (Bool, NamedCExp)
bitAlts = mapMaybe (\(MkNConstAlt c e) => (\b => (b, e)) <$> bitValue c)

||| A function of two parameters that is nothing but Idris's `div` or `mod` of them,
||| behind the Prelude's zero test or not (`zeroGuarded`): `div_Integral_Int` and its
||| siblings. A saturated call is translated as the division itself (`tm`), so a
||| call `mod x 1000003` is the one `modInt` of `literalDivision`.
export
divisionWrapper : SortedMap Name Comparer -> (Name, FC, NamedDef) -> Maybe (Name, (Bool, PrimType))
divisionWrapper fs (n, _, MkNmFun [x, y] body) = do
  NmOp _ o [NmLocal _ x', NmLocal _ y'] <- Just (unguarded body)
    | _ => Nothing
  d <- division o
  guard (x == x' && y == y' && x /= y)
  pure (n, d)
  where
  unguarded : NamedCExp -> NamedCExp
  unguarded e@(NmConstCase _ sc alts dflt) = fromMaybe e (zeroGuarded fs sc (bitAlts alts) dflt)
  unguarded e@(NmConCase _ sc alts dflt) =
    fromMaybe e (boolAltsOf alts >>= \bits => zeroGuarded fs sc bits dflt)
  unguarded e = e
divisionWrapper _ _ = Nothing

||| The functions that are only a comparison of two of their parameters
||| (`comparisonOf`), whatever they return: the 0/1 of the primitive or a Bool constructor.
export
comparerFunctions : List (Name, FC, NamedDef) -> SortedMap Name Comparer
comparerFunctions defs = SortedMap.fromList (mapMaybe candidate defs)
  where
  givesBool : NamedCExp -> Bool
  givesBool (NmConstCase _ _ alts d) =
    any (\(MkNConstAlt _ r) => isCon r) alts || maybe False isCon d
    where isCon : NamedCExp -> Bool
          isCon (NmCon {}) = True
          isCon _ = False
  givesBool _ = False

  candidate : (Name, FC, NamedDef) -> Maybe (Name, Comparer)
  candidate (n, _, MkNmFun args@(_ :: _) body) =
    (\(o, ty, x, y) => (n, MkComparer args o ty x y (givesBool body))) <$> comparisonOf args body
  candidate _ = Nothing

