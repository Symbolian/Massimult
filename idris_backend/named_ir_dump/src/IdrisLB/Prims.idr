||| Integer representations (exact, checked, fixed-width), primitive operations and constants.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Prims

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

%default covering

-- *** Exact Integer values
--
-- Under `--directive integer=exact` an Idris `Integer` is one of
--
--   (inj __IdrisInteger.Small 0 (tuple n))      -2^62 < n < 2^62, a machine Int
--   (inj __IdrisInteger.Big 1 (tuple s m))      s = 1 or -1, m the magnitude
--
-- m is a list (`_builtin.NIL`/`CONS`) of base-10^9 limbs, least significant
-- first, with no zero limb at the end. The form is canonical: a value in the
-- Small range is always Small. A Small result needs no limb arithmetic, and the
-- bound leaves room to add two Small values or to multiply two below 2^31
-- without overflowing an Int. The helpers are `integerDefs`.

export
integerName : String -> String
integerName s = "__IdrisInteger." ++ s

export
limbBase : Integer
limbBase = 1000000000

||| 2^62: a Small value lies strictly between its negation and it.
export
smallBound : Integer
smallBound = 4611686018427387904

export
isSmallInteger : Integer -> Bool
isSmallInteger i = i > negate smallBound && i < smallBound

export
injE : String -> Integer -> List SExp -> SExp
injE con i fields = SList [atom "inj", atom con, nat i, SList (atom "tuple" :: fields)]

export
smallE : SExp -> SExp
smallE n = injE (integerName "Small") 0 [n]

export
bigE : SExp -> SExp -> SExp
bigE s m = injE (integerName "Big") 1 [s, m]

||| The limbs of a non-negative number.
export
magnitudeLit : Integer -> SExp
magnitudeLit n =
  if n <= 0 then nilCon
            else consCon (int (n `mod` limbBase)) (magnitudeLit (n `div` limbBase))

||| An Idris Integer literal in the exact representation.
export
integerLit : Integer -> SExp
integerLit i =
  if isSmallInteger i then smallE (int i)
  else if i < 0 then bigE (int (-1)) (magnitudeLit (negate i))
  else bigE (int 1) (magnitudeLit i)

-- *** Primitives

||| How a value of an integer type is held in Massimult's 64-bit Int.
public export
data Repr
  = ||| `Int`, `Int64`, `Integer`: the Int itself, wrapping at 64 bits
    Wide
  | ||| `Int8`…`Int32`: sign-extended from this many bits
    SignedN Integer
  | ||| `Bits8`…`Bits32`: zero-extended from this many bits
    UnsignedN Integer
  | ||| `Bits64`: the bit pattern, so a value from 2^63 on is a negative Int
    Unsigned64

export
repr : PrimType -> Maybe Repr
repr IntType = Just Wide
repr Int64Type = Just Wide
repr IntegerType = Just Wide
repr Int8Type = Just (SignedN 8)
repr Int16Type = Just (SignedN 16)
repr Int32Type = Just (SignedN 32)
repr Bits8Type = Just (UnsignedN 8)
repr Bits16Type = Just (UnsignedN 16)
repr Bits32Type = Just (UnsignedN 32)
repr Bits64Type = Just Unsigned64
repr _ = Nothing

||| The width of `ty` if it is one of the types `wrap` changes a value of.
export
narrowWidth : PrimType -> Maybe Integer
narrowWidth ty = case repr ty of
  Just (SignedN n) => Just n
  Just (UnsignedN n) => Just n
  _ => Nothing


export
intLike : PrimType -> Bool
intLike IntType = True
intLike Int64Type = True
intLike IntegerType = True
intLike _ = False

export
isInteger : PrimType -> Bool
isInteger IntegerType = True
isInteger _ = False

export
isDouble : PrimType -> Bool
isDouble DoubleType = True
isDouble _ = False

||| The value of a result that is right modulo 2^64, brought back to the type's
||| range: the low bits sign-extended or masked, as Chez's `blodwen-toSignedInt`
||| and `blodwen-toUnsignedInt` do. Wide types and Bits64 already wrap at 64 bits.
export
wrap : Repr -> SExp -> SExp
wrap (SignedN n) x =
  opApp "shiftRInt" [opApp "shiftLInt" [x, int (64 - n)], int (64 - n)]
wrap (UnsignedN n) x = opApp "andInt" [x, int (natToInteger (power 2 (integerToNat n)) - 1)]
wrap _ x = x

||| The low bits of a value of repr `r` that its Int holds exactly: 64 for the wide
||| types and Bits64.
export
width : Repr -> Integer
width (SignedN n) = n
width (UnsignedN n) = n
width _ = 64

||| The width of an integer type (`width`).
export
opWidth : PrimType -> Maybe Integer
opWidth ty = width <$> repr ty

||| Flips the sign bit, so that the signed order of the results is the unsigned
||| order of the Bits64 operands.
||| A literal is flipped here, at translation time: `x <= 10` on Bits64 xors only `x`.
export
flipSign : SExp -> SExp
flipSign x@(SList [SAtom "int", SAtom n]) =
  case parseInteger {a = Integer} n of
    Just v => int (if v < 0 then v + 9223372036854775808 else v - 9223372036854775808)
    Nothing => opApp "xorInt" [x, int (-9223372036854775808)]
flipSign x = opApp "xorInt" [x, int (-9223372036854775808)]

||| The program's `integer=` mode.
export
currentMode : T IntegerMode
currentMode = do
  env <- the (T Env) ask
  pure env.integerMode

||| The `integer=` mode an operation on `ty` follows: the program's when `ty` is
||| Integer, none otherwise.
export
integerModeOf : PrimType -> T (Maybe IntegerMode)
integerModeOf ty = if isInteger ty then Just <$> currentMode else pure Nothing

||| Whether `ty` is Integer in the exact representation.
export
exactType : PrimType -> T Bool
exactType ty = (== Just ExactInt) <$> integerModeOf ty

||| Integer arithmetic that can overflow, translated to Int arithmetic.
export
wrapWarning : PrimType -> T ()
wrapWarning ty =
  when (isInteger ty) $
    warn ("Integer (and Nat) arithmetic is 64-bit Int arithmetic and wraps on overflow;"
          ++ " --directive integer=exact makes it exact, integer=checked an error")

export
checkedName : String -> String
checkedName s = "__IdrisChecked." ++ s

export
maxInt, minInt : Integer
maxInt = 9223372036854775807
minInt = -9223372036854775808

export
overflowTm : SExp
overflowTm = errorTm "idris2-lambdabase: Integer overflow (--directive integer=checked)"

||| The value of an Int literal, as `constant` writes it.
export
intLitOf : SExp -> Maybe Integer
intLitOf (SList [SAtom "int", SAtom k]) = parseInteger k
intLitOf _ = Nothing

||| `e + k` for an Int literal `k` under `integer=checked`: one comparison with the
||| bound `k` leaves, worked out at translation time. A computed `e` is evaluated
||| once, in a box.
export
checkedAddLit : SExp -> Integer -> T SExp
checkedAddLit e 0 = pure e
checkedAddLit e k =
  case e of
    SAtom _ => pure (body e)
    _ => do
      v <- freshBox
      pure (boxCase e v (body (boxed v)))
  where
  body : SExp -> SExp
  body v = IdrisLB.SExp.ifThenElse
             (if k > 0 then opApp "gtInt" [v, int (maxInt - k)] else opApp "ltInt" [v, int (minInt - k)])
             overflowTm (opApp "plusInt" [v, int k])

||| The Integer operation `o` under `integer=checked`: a literal operand of `+`
||| and `-` inlined (`checkedAddLit`), the rest a `__IdrisChecked` helper.
export
checkedArith : String -> List SExp -> T SExp
checkedArith o args@[a, b] =
  case (o, intLitOf a, intLitOf b) of
    ("plus", _, Just k) => checkedAddLit a k
    ("plus", Just k, _) => checkedAddLit b k
    ("sub", _, Just k) => if k == minInt then useHelper (checkedName o) args else checkedAddLit a (negate k)
    _ => useHelper (checkedName o) args
checkedArith o args = useHelper (checkedName o) args

||| `checkedArith o` when `ty` is Integer under `integer=checked`, `other` otherwise.
export
checkedOr : String -> PrimType -> List SExp -> T SExp -> T SExp
checkedOr o ty args other = do
  m <- integerModeOf ty
  if m == Just CheckedInt then checkedArith o args else other

||| The value of an exact Integer literal in the Small range, as `integerLit`
||| writes it.
export
smallLitOf : SExp -> Maybe Integer
smallLitOf (SList [SAtom "inj", SAtom con, SAtom "0", SList [SAtom "tuple", SList [SAtom "int", SAtom k]]]) =
  if con == integerName "Small" then parseInteger k else Nothing
smallLitOf _ = Nothing

||| A case on the exact Integer `e`, in place: `small` gets its value, `big` its
||| sign and magnitude, each a select from the payload. `e` is evaluated once. A
||| variable known to be Small (`knownSmall`) needs no case: `small` gets its value.
export
onIntegerAt : SExp -> (SExp -> T SExp) -> (SExp -> SExp -> T SExp) -> T SExp
onIntegerAt e small big = do
  env <- the (T Env) ask
  case e of
    SAtom a => maybe caseOn small (lookup a env.knownSmall)
    _ => caseOn
  where
  caseOn : T SExp
  caseOn = do
    v <- ("%%q" ++) . show <$> fresh
    let fld = \i => app (SList [atom "sel", nat i]) [atom v]
    sb <- small (fld 1)
    bb <- big (fld 1) (fld 2)
    pure (SList [atom "case", e, SList [atom "alt", atom (integerName "Small"), atom v, sb],
                                 SList [atom "alt", atom (integerName "Big"), atom v, bb]])

||| An Int that is exact as long as it stays in the Small range, as an exact
||| Integer: only the bounds that can be crossed are checked (`lower`, `upper`).
export
smallChecked : Bool -> Bool -> SExp -> T SExp
smallChecked lower upper n = do
  r <- ("%%r" ++) . show <$> fresh
  wide <- useHelper (integerName "fromInt") [atom r]
  let check : Bool -> String -> Integer -> SExp -> SExp
      check on o bound t = if on then ifThenElse (opApp o [atom r, int bound]) t wide else t
  pure (app (lams [r] (check upper "ltInt" smallBound
                         (check lower "gtInt" (negate smallBound) (smallE (atom r))))) [n])

||| `e + k` for a Small literal `k`, inlined (`n - 1` and `k + 1`, the shape of
||| every `S` pattern): on a Small `e` one `plusInt`, then only the bound `k`'s sign
||| can cross, since the sum of two Small values fits an Int; a Big `e` goes to the
||| general helper.
export
addLit : SExp -> Integer -> T SExp
addLit e k =
  onIntegerAt e
    (\x => smallChecked (k < 0) (k > 0) (opApp "plusInt" [x, int k]))
    (\s, m => useHelper (integerName "plus") [bigE s m, smallE (int k)])

||| `e * k` for a Small literal `k`, inlined: a Small `e` within `(2^62 - 1) / |k|`
||| of zero gives a Small product, checked at translation time; anything else goes
||| to the general helper.
export
mulLit : SExp -> Integer -> T SExp
mulLit e k =
  let bound = if k == 0 then smallBound - 1 else (smallBound - 1) `div` abs k in
  onIntegerAt e
    (\x => do
       wide <- useHelper (integerName "mul") [smallE x, smallE (int k)]
       pure (ifThenElse (opApp "leInt" [x, int bound])
               (ifThenElse (opApp "geInt" [x, int (negate bound)]) (smallE (opApp "mulInt" [x, int k])) wide)
               wide))
    (\s, m => useHelper (integerName "mulBigSmall") [s, m, int k])

||| `e o k` for a Small literal `k`, inlined, as a Data.Bool: a Big `e` lies beyond
||| every Small value, so its sign decides.
export
compareLit : String -> SExp -> Integer -> T SExp
compareLit o e k =
  onIntegerAt e (\x => pure (opApp (o ++ "Int") [x, int k]))
    (\s, _ => pure (case o of
                       "eq" => boolCon False
                       "lt" => opApp "ltInt" [s, int 0]
                       "le" => opApp "ltInt" [s, int 0]
                       _ => opApp "gtInt" [s, int 0]))

||| The comparison `o` with its operands swapped.
export
flipComparison : String -> String
flipComparison "lt" = "gt"
flipComparison "le" = "ge"
flipComparison "gt" = "lt"
flipComparison "ge" = "le"
flipComparison o = o

||| `fast` on the values of two exact Integers when both are Small, `slow` otherwise.
export
onBothVars : SExp -> SExp -> (SExp -> SExp -> T SExp) -> T SExp -> T SExp
onBothVars a b fast slow =
  onIntegerAt a (\x => onIntegerAt b (\y => fast x y) (\_, _ => slow)) (\_, _ => slow)

||| The operation `o` on exact Integers: inlined when an operand of `+`, `-` or
||| `*` is a Small literal, or when the operands of `+` or `-` are two variables,
||| else a call of the `__IdrisInteger` helper.
export
exactArith : String -> List SExp -> T SExp
exactArith o args@[a, b] =
  case (o, smallLitOf a, smallLitOf b) of
    ("plus", _, Just k) => addLit a k
    ("plus", Just k, _) => addLit b k
    ("sub", _, Just k) => addLit a (negate k)
    ("mul", _, Just k) => mulLit a k
    ("mul", Just k, _) => mulLit b k
    ("plus", _, _) => bothVars (\x, y => smallChecked True True (opApp "plusInt" [x, y]))
    ("sub", _, _) => bothVars (\x, y => smallChecked True True (opApp "subInt" [x, y]))
    _ => useHelper (integerName o) args
  where
  -- two variables: the both-Small fast path in place. Only for variables: in place,
  -- the case on `b` waits for `a`, which on engine Matrima would serialise two
  -- computed operands (`fib (n - 1) + fib (n - 2)`) that a call leaves free.
  bothVars : (SExp -> SExp -> T SExp) -> T SExp
  bothVars fast = case (a, b) of
    (SAtom _, SAtom _) => onBothVars a b fast (useHelper (integerName o) args)
    _ => useHelper (integerName o) args
exactArith o args = useHelper (integerName o) args

||| `exactArith o` when `ty` is an exact Integer, `other` otherwise.
export
exactOr : String -> PrimType -> List SExp -> T SExp -> T SExp
exactOr o ty args other = do
  ex <- exactType ty
  if ex then exactArith o args else other

export
arith : String -> PrimType -> List SExp -> T SExp
arith o ty args = exactOr o ty args $ checkedOr o ty args $
  case repr ty of
    Just r => do
      wrapWarning ty
      pure (wrap r (opApp (o ++ "Int") args))
    Nothing => if isDouble ty then pure (opApp (o ++ "Double") args)
                              else unsupported (o ++ " on " ++ show ty)

||| A comparison as Massimult's Data.Bool. Exact Integers are compared inline
||| against a Small literal (`compareLit`), otherwise by the helper of the same
||| name (`__IdrisInteger.lt`, ...). Every other integer type but Bits64 compares
||| exactly as Int; Bits64 compares with the sign bits flipped (equality needs
||| no flip).
export
compareBool : String -> PrimType -> List SExp -> T SExp
compareBool o ty args = do
  ex <- exactType ty
  if ex then case args of
      [a, b] => case (smallLitOf a, smallLitOf b) of
                  (_, Just k) => compareLit o a k
                  (Just k, _) => compareLit (flipComparison o) b k
                  _ => case (a, b) of
                         -- two variables: in place, as in `exactArith`
                         (SAtom _, SAtom _) =>
                           onBothVars a b (\x, y => pure (opApp (o ++ "Int") [x, y]))
                                      (useHelper (integerName o) args)
                         _ => useHelper (integerName o) args
      _ => useHelper (integerName o) args
    else case (ty, repr ty) of
      (_, Just Unsigned64) =>
        pure (opApp (o ++ "Int") (if o == "eq" then args else map flipSign args))
      (_, Just _) => pure (opApp (o ++ "Int") args)
      (CharType, _) => pure (opApp (o ++ "Int") args)
      (StringType, _) => pure (opApp (o ++ "Str") args)
      _ => if isDouble ty then pure (opApp (o ++ "Double") args)
                          else unsupported ("comparison on " ++ show ty)

||| A comparison as Idris has it: 0 or 1.
export
compareOp : String -> PrimType -> List SExp -> T SExp
compareOp o ty args = boolToInt <$> compareBool o ty args

||| The Massimult name stem and operand type of a comparison.
export
comparison : PrimFn arity -> Maybe (String, PrimType)
comparison (LT ty) = Just ("lt", ty)
comparison (LTE ty) = Just ("le", ty)
comparison (EQ ty) = Just ("eq", ty)
comparison (GTE ty) = Just ("ge", ty)
comparison (GT ty) = Just ("gt", ty)
comparison _ = Nothing

||| Massimult clamps a shift count into [0, 64], which is Chez's shift for every
||| count a type holds, but for a Bits64 count from 2^63 on: as an Int it is
||| negative, so it would shift by 0 instead of shifting every bit out.
export
shiftCount : Repr -> SExp -> T SExp
shiftCount Unsigned64 c@(SList [SAtom "int", SAtom n]) =
  if isPrefixOf "-" n then pure (int 64) else pure c
shiftCount Unsigned64 c = useHelper bits64CountName [c]
shiftCount _ c = pure c

export
shiftL : Repr -> SExp -> SExp -> T SExp
shiftL r x c = (\c' => wrap r (opApp "shiftLInt" [x, c'])) <$> shiftCount r c

||| The sign fills a signed value, zeros an unsigned one (only Bits64 can have
||| its top bit set). Neither result leaves the type's range.
export
shiftR : Repr -> SExp -> SExp -> T SExp
shiftR r x c = (\c' => opApp o [x, c']) <$> shiftCount r c
  where
  o : String
  o = case r of
        Unsigned64 => "ushiftRInt"
        UnsignedN _ => "ushiftRInt"
        _ => "shiftRInt"

||| The repr of a cast's source or target: a Char is a code point, which needs
||| 21 bits.
export
castRepr : PrimType -> Maybe Repr
castRepr CharType = Just (UnsignedN 21)
castRepr ty = repr ty

||| Whether every value of the source repr is held unchanged by the target.
||| Chez converts exactly when this fails (`intTo` in Compiler.Scheme.Common).
export
holds : (from : Repr) -> (to : Repr) -> Bool
holds _ Wide = True
holds _ Unsigned64 = True
holds (SignedN m) (SignedN n) = m <= n
holds (UnsignedN m) (SignedN n) = m < n
holds (UnsignedN m) (UnsignedN n) = m <= n
holds _ _ = False

||| Idris's casts from String are `strToInt` and `strToDouble`, Chez's
||| `string->number` included (`primitive-semantics-spec`, sections 5 and 6).
||| strToInt wraps to 64 bits, so a narrow type wraps the rest, as Chez's
||| `cast-string-boundedInt` and `cast-string-boundedUInt` do.
export
castFromString : PrimType -> SExp -> T SExp
castFromString DoubleType x = pure (opApp "strToDouble" [x])
castFromString to x =
  case repr to of
    Just t => do
      m <- integerModeOf to
      when (m == Just CheckedInt) $
        warn "a cast from String to Integer reads 64 bits (strToInt) and wraps beyond, also under --directive integer=checked"
      pure (wrap t (opApp "strToInt" [x]))
    Nothing => unsupported ("cast String -> " ++ show to)

||| 2^n.
export
pow2 : Integer -> Integer
pow2 n = natToInteger (power 2 (integerToNat n))

||| Bounds on the values of a translated integer expression of repr `r`, where the
||| expression or its type gives them: a literal, a mask, a floored `mod` by a positive
||| literal, an unsigned right shift, a narrow unsigned type.
export
knownRange : Maybe Repr -> SExp -> Maybe (Integer, Integer)
knownRange r x = fromExp x <|> fromRepr r
  where
  lit : SExp -> Maybe Integer
  lit (SList [SAtom "int", SAtom n]) = parseInteger n
  lit _ = Nothing

  fromExp : SExp -> Maybe (Integer, Integer)
  fromExp e@(SList [SAtom "int", _]) = (\n => (n, n)) <$> lit e
  fromExp (SList [SAtom "app", SList [SAtom "op", SAtom o], a, b]) =
    case (o, lit a, lit b) of
      ("andInt", Just c, _) => if c >= 0 then Just (0, c) else Nothing
      ("andInt", _, Just c) => if c >= 0 then Just (0, c) else Nothing
      ("modInt", _, Just c) => if c > 0 then Just (0, c - 1) else Nothing
      ("ushiftRInt", _, Just c) =>
        if c >= 1 && c <= 64 then Just (0, pow2 (64 - c) - 1) else Nothing
      _ => Nothing
  fromExp _ = Nothing

  fromRepr : Maybe Repr -> Maybe (Integer, Integer)
  fromRepr (Just (UnsignedN n)) = Just (0, pow2 n - 1)
  fromRepr _ = Nothing

||| Whether every value `x` can have is a Unicode scalar value below the surrogates,
||| so that a cast to Char needs no check (`__Idris.intToChar`).
export
validCodePoint : Maybe Repr -> SExp -> Bool
validCodePoint r x =
  case knownRange r x of
    Just (lo, hi) => lo >= 0 && hi <= 55295
    Nothing => False

||| A cast between machine representations (no exact Integer on either side).
export
plainCast : PrimType -> PrimType -> SExp -> T SExp
plainCast StringType to x = castFromString to x
plainCast from to x =
  case (castRepr from, castRepr to, from, to) of
    (Just _, Just _, _, CharType) =>
      -- Chez maps a number that is no Unicode scalar value to '\0'; Massimult's
      -- strFromCodePoint would raise an error on it
      if from == CharType || validCodePoint (castRepr from) x
         then pure x else useHelper intToCharName [x]
    (Just f, Just t, _, _) => pure (if holds f t then x else wrap t x)
    (_, _, DoubleType, CharType) => pure (opApp "doubleToInt" [x])
    (Just Unsigned64, _, _, DoubleType) => useHelper bits64ToDoubleName [x]
    (Just _, _, _, DoubleType) => pure (opApp "intToDouble" [x])
    (_, Just Unsigned64, DoubleType, _) => useHelper doubleToBits64Name [x]
    (_, Just t, DoubleType, _) => pure (wrap t (opApp "doubleToInt" [x]))
    (_, _, CharType, StringType) => pure (opApp "strFromCodePoint" [x])
    (_, _, DoubleType, StringType) => pure (opApp "doubleToStr" [x])
    (Just Unsigned64, _, _, StringType) => useHelper bits64ToStrName [x]
    (Just _, _, _, StringType) => pure (opApp "intToStr" [x])
    _ => unsupported ("cast " ++ show from ++ " -> " ++ show to)

export
castOp : PrimType -> PrimType -> SExp -> T SExp
castOp from to x = do
  exFrom <- exactType from
  exTo <- exactType to
  if exFrom && exTo then pure x
    else if exFrom then outOfInteger
    else if exTo then intoInteger
    else plainCast from to x
  where
  unsupportedCast : T SExp
  unsupportedCast = unsupported ("cast " ++ show from ++ " -> " ++ show to)

  -- to Int and the fixed-width types, wrapped to their width, as Idris does
  outOfInteger : T SExp
  outOfInteger =
    case (repr to, to) of
      (Just t, _) => wrap t <$> useHelper (integerName "toInt") [x]
      (Nothing, CharType) => useHelper (integerName "toChar") [x]
      (Nothing, DoubleType) => useHelper (integerName "toDouble") [x]
      (Nothing, StringType) => useHelper (integerName "toStr") [x]
      _ => unsupportedCast

  -- a String is read by `strToInt`, as for Int, so a numeral past 64 bits wraps;
  -- a Bits64 from 2^63 on is a negative Int, so it is 2^64 more
  intoInteger : T SExp
  intoInteger =
    case (castRepr from, from) of
      (Just Unsigned64, _) => do
        v <- ("%%u" ++) . show <$> fresh
        small <- useHelper (integerName "fromInt") [atom v]
        big <- useHelper (integerName "plus") [small, integerLit 18446744073709551616]
        pure (app (lams [v] (IdrisLB.SExp.ifThenElse (opApp "ltInt" [atom v, int 0]) big small)) [x])
      (Just _, _) => useHelper (integerName "fromInt") [x]
      (_, DoubleType) => useHelper (integerName "fromInt") [opApp "doubleToInt" [x]]
      (_, StringType) => do
        warn ("a cast from String to Integer reads 64 bits (strToInt) and wraps beyond,"
              ++ " also under --directive integer=exact")
        useHelper (integerName "fromInt") [opApp "strToInt" [x]]
      _ => unsupportedCast

||| The Repr of an operation's type, for the operations defined on integers only.
export
intOp : String -> PrimType -> (Repr -> T SExp) -> T SExp
intOp what ty k = maybe (unsupported (what ++ " on " ++ show ty)) k (repr ty)

||| `intOp` for the bit operations and shifts, which an exact Integer does not have:
||| its representation is no Int. `shiftL` can overflow, so a checked one has none either.
export
bitOp : String -> PrimType -> (Repr -> T SExp) -> T SExp
bitOp what ty k = do
  m <- integerModeOf ty
  case m of
    Just ExactInt => unsupported (what ++ " on an exact Integer")
    Just CheckedInt => if what == "shiftL" then unsupported (what ++ " on a checked Integer")
                                           else intOp what ty k
    _ => intOp what ty k

||| Whether `o` takes or gives an exact Integer. Its representation is no Int, so
||| neither the low-bits rule (`wrapsTo`, `lowOp`) nor their bare Int operations apply:
||| `cast {to = Bits8} (x + y)` on exact Integers adds by `__IdrisInteger.plus`.
export
exactIn : PrimFn arity -> T Bool
exactIn (Add ty) = exactType ty
exactIn (Sub ty) = exactType ty
exactIn (Mul ty) = exactType ty
exactIn (Neg ty) = exactType ty
exactIn (ShiftL ty) = exactType ty
exactIn (BAnd ty) = exactType ty
exactIn (BOr ty) = exactType ty
exactIn (BXOr ty) = exactType ty
exactIn (Cast from to) = do
  exFrom <- exactType from
  exTo <- exactType to
  pure (exFrom || exTo)
exactIn _ = pure False

||| The width a narrow result of `o` is wrapped to (`wrap`), for the operations that
||| wrap it: `+`, `-`, `*`, negation and `shiftL` on `Int8`…`Int32`/`Bits8`…`Bits32`,
||| and an integer cast that converts into such a type. Each reads only that many
||| low bits of its operands (`lowOperands`).
export
wrapsTo : PrimFn arity -> Maybe Integer
wrapsTo (Add ty) = narrowWidth ty
wrapsTo (Sub ty) = narrowWidth ty
wrapsTo (Mul ty) = narrowWidth ty
wrapsTo (Neg ty) = narrowWidth ty
wrapsTo (ShiftL ty) = narrowWidth ty
wrapsTo (Cast from to) =
  case (castRepr from, repr to) of
    (Just f, Just t@(SignedN n)) => if holds f t then Nothing else Just n
    (Just f, Just t@(UnsignedN n)) => if holds f t then Nothing else Just n
    _ => Nothing
wrapsTo _ = Nothing

||| The operations whose result's low n bits depend only on the low n bits of their
||| operands, for n up to the width of the result's type (a shift's count aside), with
||| the operation left unwrapped: the ring operations, the left shift, the bit
||| operations and the integer casts (to anything but Char). Under a consumer that
||| reads n low bits, their own wrap is redundant.
export
lowOp : PrimFn arity -> Maybe (Integer, List SExp -> SExp)
lowOp (Add ty) = (\w => (w, opApp "plusInt")) <$> opWidth ty
lowOp (Sub ty) = (\w => (w, opApp "subInt")) <$> opWidth ty
lowOp (Mul ty) = (\w => (w, opApp "mulInt")) <$> opWidth ty
lowOp (Neg ty) = (\w => (w, \xs => opApp "subInt" (int 0 :: xs))) <$> opWidth ty
-- a Bits64 count from 2^63 on needs `shiftCount`, so that shift keeps its own
lowOp (ShiftL ty) =
  case repr ty of
    Just Unsigned64 => Nothing
    r => (\r' => (width r', opApp "shiftLInt")) <$> r
lowOp (BAnd ty) = (\w => (w, opApp "andInt")) <$> opWidth ty
lowOp (BOr ty) = (\w => (w, opApp "orInt")) <$> opWidth ty
lowOp (BXOr ty) = (\w => (w, opApp "xorInt")) <$> opWidth ty
lowOp (Cast from to) =
  case (castRepr from, repr to) of
    (Just _, Just t) => Just (width t, \xs => fromMaybe unit (head' xs))
    _ => Nothing
lowOp _ = Nothing

||| Which operands of `o` only matter by their low bits: not a shift's count.
export
lowOperands : PrimFn arity -> List Bool
lowOperands (ShiftL _) = [True, False]
lowOperands _ = [True, True]

export
primOp : {arity : _} -> PrimFn arity -> List SExp -> T SExp
primOp (Add ty) args = arith "plus" ty args
primOp (Sub ty) args = arith "sub" ty args
primOp (Mul ty) args = arith "mul" ty args
-- Signed division is Euclidean, unsigned division of non-negative values is
-- just quotInt/remInt. Only `minBound div -1` leaves a signed type's range.
primOp (Div ty) args = exactOr "div" ty args $ checkedOr "div" ty args $
  if isDouble ty then pure (opApp "divDouble" args)
  else intOp "div" ty $ \r => case r of
    UnsignedN _ => pure (opApp "quotInt" args)
    Unsigned64 => useHelper bits64DivName args
    _ => wrap r <$> useHelper euclidDivName args
primOp (Mod ty) args = exactOr "mod" ty args $ checkedOr "mod" ty args $
  intOp "mod" ty $ \r => case r of
    UnsignedN _ => pure (opApp "remInt" args)
    Unsigned64 => useHelper bits64ModName args
    _ => useHelper euclidModName args
primOp (Neg ty) [x] = exactOr "neg" ty [x] $ checkedOr "neg" ty [x] $
  -- not `0.0 - x`, which is 0.0 for a zero: Chez's `(- x)` turns the sign of one too
  if isDouble ty then pure (opApp "mulDouble" [SList [atom "double", atom "-1.0"], x])
  else intOp "negation" ty $ \r => do
    wrapWarning ty
    pure (wrap r (opApp "subInt" [int 0, x]))
primOp (ShiftL ty) [x, c] = bitOp "shiftL" ty $ \r => shiftL r x c
primOp (ShiftR ty) [x, c] = bitOp "shiftR" ty $ \r => shiftR r x c
-- On the 64-bit patterns, as Chez on exact integers: a sign-extended or
-- zero-extended operand gives a result extended the same way.
primOp (BAnd ty) args = bitOp "and" ty $ \_ => pure (opApp "andInt" args)
primOp (BOr ty) args = bitOp "or" ty $ \_ => pure (opApp "orInt" args)
primOp (BXOr ty) args = bitOp "xor" ty $ \_ => pure (opApp "xorInt" args)
primOp (LT ty) args = compareOp "lt" ty args
primOp (LTE ty) args = compareOp "le" ty args
primOp (EQ ty) args = compareOp "eq" ty args
primOp (GTE ty) args = compareOp "ge" ty args
primOp (GT ty) args = compareOp "gt" ty args
primOp StrLength [s] = pure (opApp "strLength" [s])
primOp StrHead [s] = pure (opApp "codePointAt" [int 0, s])
primOp StrTail [s] = pure (opApp "strDrop" [int 1, s])
primOp StrIndex [s, i] = pure (opApp "codePointAt" [i, s])
primOp StrCons [c, s] = pure (opApp "strAppend" [opApp "strFromCodePoint" [c], s])
primOp StrAppend [a, b] = pure (opApp "strAppend" [a, b])
primOp StrSubstr [off, len, s] = pure (opApp "strTake" [len, opApp "strDrop" [off, s]])
primOp StrReverse [s] = useHelper strReverseName [s]
primOp DoubleSqrt [x] = pure (opApp "sqrtDouble" [x])
primOp DoubleFloor [x] = pure (opApp "floorDouble" [x])
primOp DoubleCeiling [x] = pure (opApp "ceilDouble" [x])
primOp (Cast from to) [x] = castOp from to x
primOp BelieveMe [_, _, x] = pure x
primOp Crash [_, msg] = pure (opApp "error" [msg])
primOp o _ = unsupported ("primitive " ++ show o)

||| A World where the source mints one: the run's, when it has one (`runtimeValues`).
export
mintedWorld : T SExp
mintedWorld = do
  env <- ask
  pure (if hasRuntime env
           then app (SList [atom "sel", nat 1]) [atom runtimeName]
           else SList [atom "world"])

export
constant : Constant -> T SExp
constant (I i) = pure (int (cast i))
constant (I8 i) = pure (int (cast i))
constant (I16 i) = pure (int (cast i))
constant (I32 i) = pure (int (cast i))
constant (I64 i) = pure (int (cast i))
constant (BI i) = do
  mode <- currentMode
  let outside = i > maxInt || i < minInt
  if mode == ExactInt then pure (integerLit i)
    else if mode == CheckedInt && outside then do
      note "Integer literal outside the 64-bit range (an overflow under --directive integer=checked)"
      pure overflowTm
    else do
      when outside $
        note "Integer literal outside the 64-bit range (Massimult wraps it; --directive integer=exact keeps it)"
      pure (int i)
constant (B8 i) = pure (int (cast i))
constant (B16 i) = pure (int (cast i))
constant (B32 i) = pure (int (cast i))
-- the bit pattern (`Unsigned64`)
constant (B64 i) =
  let v = the Integer (cast i) in
  pure (int (if v >= 9223372036854775808 then v - 18446744073709551616 else v))
constant (Str s) = pure (SList [atom "str", SStr s])
constant (Ch c) = pure (int (cast (ord c)))
constant (Db d) = pure (SList [atom "double", atom (show d)])
constant (PrT _) = pure unit
constant WorldVal = mintedWorld

||| `s == c` as a Data.Bool, for the constant `c` of a constant case (`c'` is
||| its translation). An exact Integer in the Small range equals `c` only if it
||| is Small (the form is canonical), so the test is inlined (`compareLit`).
export
eqTest : Constant -> SExp -> SExp -> T SExp
eqTest (Str _) s c' = pure (opApp "eqStr" [s, c'])
eqTest (Db _) s c' = pure (opApp "eqDouble" [s, c'])
eqTest (BI i) s c' = do
  mode <- currentMode
  if mode /= ExactInt then pure (opApp "eqInt" [s, c'])
    else if isSmallInteger i then compareLit "eq" s i
    else useHelper (integerName "eq") [s, c']
eqTest _ s c' = pure (opApp "eqInt" [s, c'])
