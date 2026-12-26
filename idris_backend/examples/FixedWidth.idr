module FixedWidth

-- The fixed-width integer types against the Chez backend (issue #302): the
-- arithmetic, comparisons, bit operations, shifts and casts of Int8…Int64, Int
-- and Bits8…Bits64 on their boundary values, as one string. Chez prints the same
-- string with FixedWidthChez.idr, so the two can be compared.
-- The nested and cross sections check that only the outermost of nested operations
-- wraps, the Char range section which casts to Char skip their check.
--
-- Left out, as the two backends differ there by design (docs/Idris2-to-LambdaBase.md
-- 4.6): negative shift counts, Integer beyond 64 bits (so no cast of a Bits64 from
-- 2^63 on to Integer), Doubles outside the 64-bit range.

import Data.List

%default total

||| A type's values, its shift counts and its shift primitives. The counts go
||| past the width: Data.Bits only shifts by less than it, the primitives by any
||| count. The huge counts are for right shifts only: Chez's `ash` runs out of
||| memory shifting left by 2^63.
record Ty a where
  constructor MkTy
  label : String
  vals : List a
  counts : List a
  hugeCounts : List a
  shl : a -> a -> a
  shr : a -> a -> a

line : String -> List String -> String
line l xs = l ++ ":" ++ concatMap (" " ++) xs

pairs : List a -> List (a, a)
pairs xs = [(x, y) | x <- xs, y <- xs]

cmp : Ord a => a -> a -> String
cmp x y = case compare x y of
  LT => "<"
  EQ => "="
  GT => ">"

||| Every Cast from `a` to a type that holds its values, and to the narrower ones.
castsFrom : ( Cast a Int8, Cast a Int16, Cast a Int32, Cast a Int64, Cast a Int
            , Cast a Bits8, Cast a Bits16, Cast a Bits32, Cast a Bits64
            , Cast a Char, Cast a Double ) => a -> List String
castsFrom x =
  [ show (the Int8 (cast x)), show (the Int16 (cast x)), show (the Int32 (cast x))
  , show (the Int64 (cast x)), show (the Int (cast x))
  , show (the Bits8 (cast x)), show (the Bits16 (cast x)), show (the Bits32 (cast x))
  , show (the Bits64 (cast x))
  , show (ord (the Char (cast x)))
  -- through Double and back, so no Double is printed
  , show (the Bits64 (cast (the Double (cast x))))
  ]

report : ( Show a, Ord a, Integral a, Neg a
         , Cast a Int8, Cast a Int16, Cast a Int32, Cast a Int64, Cast a Int
         , Cast a Bits8, Cast a Bits16, Cast a Bits32, Cast a Bits64
         , Cast a Char, Cast a Double ) => Ty a -> String
report t =
  let ps = pairs t.vals
      nz = filter (\(_, y) => y /= 0) ps
      l = t.label in
  concat (intersperse " ; "
    [ line (l ++ " +") [show (x + y) | (x, y) <- ps]
    , line (l ++ " -") [show (x - y) | (x, y) <- ps]
    , line (l ++ " *") [show (x * y) | (x, y) <- ps]
    , line (l ++ " negate") [show (negate x) | x <- t.vals]
    , line (l ++ " div") [show (x `div` y) | (x, y) <- nz]
    , line (l ++ " mod") [show (x `mod` y) | (x, y) <- nz]
    , line (l ++ " compare") [cmp x y | (x, y) <- ps]
    , line (l ++ " <=") [show (x <= y) | (x, y) <- ps]
    , line (l ++ " shl") [show (t.shl x c) | x <- t.vals, c <- t.counts]
    , line (l ++ " shr") [show (t.shr x c) | x <- t.vals, c <- t.counts ++ t.hugeCounts]
    , line (l ++ " cast") (concatMap castsFrom t.vals)
    ])

||| The bit operations, which need the primitives of each type.
bitOps : Show a => String -> (and, or, xor : a -> a -> a) -> List a -> String
bitOps l and or xor vs =
  let ps = pairs vs in
  concat (intersperse " ; "
    [ line (l ++ " and") [show (and x y) | (x, y) <- ps]
    , line (l ++ " or") [show (or x y) | (x, y) <- ps]
    , line (l ++ " xor") [show (xor x y) | (x, y) <- ps]
    ])

int8 : Ty Int8
int8 = MkTy "Int8" [0, 1, -1, 127, -128, 100, -100] [0, 1, 7, 8, 64, 127] []
         prim__shl_Int8 prim__shr_Int8

int16 : Ty Int16
int16 = MkTy "Int16" [0, 1, -1, 32767, -32768, 30000, -30000] [0, 1, 15, 16, 64, 1000] [32767]
          prim__shl_Int16 prim__shr_Int16

int32 : Ty Int32
int32 = MkTy "Int32" [0, 1, -1, 2147483647, -2147483648, 2000000000, -2000000000]
          [0, 1, 31, 32, 64, 1000] [2147483647] prim__shl_Int32 prim__shr_Int32

int64 : Ty Int64
int64 = MkTy "Int64"
          [0, 1, -1, 9223372036854775807, -9223372036854775808, 5000000000000000000, -5000000000000000000]
          [0, 1, 63, 64, 1000] [9223372036854775807] prim__shl_Int64 prim__shr_Int64

int : Ty Int
int = MkTy "Int"
        [0, 1, -1, 9223372036854775807, -9223372036854775808, 5000000000000000000, -5000000000000000000]
        [0, 1, 63, 64, 1000] [9223372036854775807] prim__shl_Int prim__shr_Int

bits8 : Ty Bits8
bits8 = MkTy "Bits8" [0, 1, 255, 254, 128, 127, 200] [0, 1, 7, 8, 64, 255] []
          prim__shl_Bits8 prim__shr_Bits8

bits16 : Ty Bits16
bits16 = MkTy "Bits16" [0, 1, 65535, 65534, 32768, 32767, 55296] [0, 1, 15, 16, 64, 1000] [65535]
           prim__shl_Bits16 prim__shr_Bits16

bits32 : Ty Bits32
bits32 = MkTy "Bits32" [0, 1, 4294967295, 4294967294, 2147483648, 2147483647, 3000000000]
           [0, 1, 31, 32, 64, 1000] [4294967295] prim__shl_Bits32 prim__shr_Bits32

-- 9223372036854776833 is 2^63 + 1025: as a Double it rounds up, not to 2^63
bits64 : Ty Bits64
bits64 = MkTy "Bits64"
           [ 0, 1, 18446744073709551615, 18446744073709551614, 9223372036854775808
           , 9223372036854775807, 9223372036854776833, 12345678901234567890 ]
           [0, 1, 63, 64, 1000] [9223372036854775808, 18446744073709551615]
           prim__shl_Bits64 prim__shr_Bits64

||| Doubles to every type, truncated toward zero and then wrapped.
fromDoubles : String
fromDoubles =
  line "Double cast" (concatMap castsTo [0.0, 1.5, -1.5, 300.7, -300.7, 1.0e10, -1.0e10, 4.0e18])
  ++ " ; " ++ line "Double Bits64" [show (the Bits64 (cast d)) | d <- [1.5e19, 9.3e18, 1.8e19]]
  where
  castsTo : Double -> List String
  castsTo d =
    [ show (the Int8 (cast d)), show (the Int16 (cast d)), show (the Int32 (cast d))
    , show (the Int64 (cast d)), show (the Int (cast d))
    , show (the Bits8 (cast d)), show (the Bits16 (cast d)), show (the Bits32 (cast d))
    , show (the Bits64 (cast d)) ]

||| Integer to the narrow types, and Bits64 constants in a case.
misc : String
misc =
  line "Integer cast" (concatMap ints [0, 1, -1, 1000, -1000, 70000, -70000, 5000000000])
  ++ " ; " ++ line "Bits64 case" (map name [0, 9223372036854775808, 18446744073709551615, 7])
  where
  ints : Integer -> List String
  ints i = [ show (the Int8 (cast i)), show (the Int16 (cast i)), show (the Int32 (cast i))
           , show (the Bits8 (cast i)), show (the Bits16 (cast i)), show (the Bits32 (cast i))
           , show (the Bits64 (cast i)) ]

  name : Bits64 -> String
  name 0 = "zero"
  name 9223372036854775808 = "half"
  name 18446744073709551615 = "max"
  name _ = "other"

-- Nested operations, monomorphic so that they reach the translator as primitives
-- inside primitives: an intermediate overflows, and only the outermost wrap counts.
nestedInt8 : Int8 -> Int8 -> List String
nestedInt8 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Int8 (x * y) 1 + x)
  , show (prim__xor_Int8 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

nestedInt16 : Int16 -> Int16 -> List String
nestedInt16 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Int16 (x * y) 1 + x)
  , show (prim__xor_Int16 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

nestedInt32 : Int32 -> Int32 -> List String
nestedInt32 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Int32 (x * y) 1 + x)
  , show (prim__xor_Int32 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

nestedBits8 : Bits8 -> Bits8 -> List String
nestedBits8 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Bits8 (x * y) 1 + x)
  , show (prim__xor_Bits8 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

nestedBits16 : Bits16 -> Bits16 -> List String
nestedBits16 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Bits16 (x * y) 1 + x)
  , show (prim__xor_Bits16 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

nestedBits32 : Bits32 -> Bits32 -> List String
nestedBits32 x y =
  [ show ((x * y + x) * 3 - y), show (prim__shl_Bits32 (x * y) 1 + x)
  , show (prim__xor_Bits32 (x * y) (x + y) + 1), show (negate (x * y) + 1) ]

-- Casts inside arithmetic and arithmetic inside casts, across widths: only the
-- outermost conversion to the narrowest type counts.
crossInt16 : Int16 -> Int16 -> List String
crossInt16 x y =
  [ show (the Int8 (cast (x * y + 1))), show (the Bits8 (cast (x * y)))
  , show (the Int8 (cast (the Int16 (cast (the Int8 (cast x)) * 3)) + 1))
  , show (the Int32 (cast (x * y)) * 3), show (the Bits16 (cast (x - y)) * 5)
  , show (the Int8 (cast (prim__shl_Int16 x 3)) + the Int8 (cast y)) ]

crossBits32 : Bits32 -> Bits32 -> List String
crossBits32 x y =
  [ show (the Bits8 (cast (x * y))), show (the Int16 (cast (x + y)) - 1)
  , show (prim__xor_Bits32 x (cast (the Int (cast y) * 7)) * 16777619)
  , show (the Bits16 (cast (the Int8 (cast (x * 3)) * 5))) ]

crossInt : Int -> List String
crossInt i =
  [ show (the Bits32 (cast i) * 16777619), show (the Int8 (cast (i * 1000003)))
  , show (the Bits16 (cast (i + 70000)) + 1) ]

-- Casts to Char whose operand is in range by construction, and some that are not
chars : Int -> List String
chars i =
  [ show (ord (cast {to = Char} (prim__and_Int i 127)))
  , show (ord (cast {to = Char} (prim__and_Int i 65535)))
  , show (ord (cast {to = Char} (mod i 128)))
  , show (ord (cast {to = Char} (prim__shr_Int i 60)))
  , show (ord (cast {to = Char} (the Bits8 (cast i))))
  , show (ord (cast {to = Char} (the Bits16 (cast i)))) ]

-- Bits64 against literals on either side, under `if` (where the comparison is
-- inlined and sees the literal), and divisions whose halved quotient is one short
bits64Lit : Bits64 -> List String
bits64Lit x =
  [ if x < 9223372036854775808 then "a" else "b"
  , if x <= 18446744073709551614 then "a" else "b"
  , if x > 1 then "a" else "b"
  , if 12345678901234567890 >= x then "a" else "b"
  , if x == 9223372036854775807 then "a" else "b" ]

bits64Div : Bits64 -> Bits64 -> List String
bits64Div x y = [show (x `div` y), show (x `mod` y)]

bits64DivVals : List Bits64
bits64DivVals =
  [ 9223372036854775808, 18446744073709551615, 18446744073709551614
  , 12345678901234567890, 13835058055282163712, 13835058055282163711 ]

bits64Divisors : List Bits64
bits64Divisors =
  [ 3, 10, 4611686018427387904, 4611686018427387905, 6148914691236517205
  , 9223372036854775807, 9223372036854775806 ]

-- Operations on literals only, which the translator computes itself: the engines'
-- wrapping and shift clamping at the edges
literals : List String
literals =
  [ show (the Int8 (cast (the Int 300))), show (the Bits8 (cast (the Int (-1))))
  , show (the Int (9223372036854775807 + 1)), show (the Int ((-9223372036854775808) * (-1)))
  , show (the Bits64 (18446744073709551615 * 3)), show (the Bits64 (0 - 1))
  , show (prim__shl_Int 1 63), show (prim__shl_Int 1 64), show (prim__shl_Int 3 1000)
  , show (prim__shr_Int (-8) 1), show (prim__shr_Int (-8) 64), show (prim__shr_Int 8 64)
  , show (prim__shr_Bits64 18446744073709551615 63), show (prim__shr_Bits64 18446744073709551615 64)
  , show (prim__shl_Int8 100 3), show (prim__shl_Bits8 200 1), show (prim__shr_Int16 (-32768) 15)
  , show (prim__xor_Int (-1) 5), show (prim__and_Int (-6) 255), show (prim__or_Bits32 4026531840 15)
  , show (the Int16 (32767 + 1)), show (the Bits32 (4294967295 * 4294967295))
  , show (the Int32 (cast (the Bits64 18446744073709551615))) ]

-- Integer arithmetic under a narrowing cast, and Integers cast into narrow arithmetic:
-- the cast reads only the low bits, so a product past 2^64 still gives Chez's value.
-- The same program under integer=exact runs them on __IdrisInteger.
integerNarrow : Integer -> Integer -> List String
integerNarrow x y =
  [ show (the Bits8 (cast (x + y))), show (the Int16 (cast (x * y - x)))
  , show (the Int8 (cast (the Int16 (cast (x * y))))), show (the Bits32 (cast (negate x * y)))
  , show (the Int8 (cast x) + the Int8 (cast y)) ]

nestedLines : String
nestedLines = concat (intersperse " ; "
  [ line "Int8 nested" (concatMap (uncurry nestedInt8) (pairs int8.vals))
  , line "Int16 nested" (concatMap (uncurry nestedInt16) (pairs int16.vals))
  , line "Int32 nested" (concatMap (uncurry nestedInt32) (pairs int32.vals))
  , line "Bits8 nested" (concatMap (uncurry nestedBits8) (pairs bits8.vals))
  , line "Bits16 nested" (concatMap (uncurry nestedBits16) (pairs bits16.vals))
  , line "Bits32 nested" (concatMap (uncurry nestedBits32) (pairs bits32.vals))
  , line "Int16 cross" (concatMap (uncurry crossInt16) (pairs int16.vals))
  , line "Bits32 cross" (concatMap (uncurry crossBits32) (pairs bits32.vals))
  , line "Int cross" (concatMap crossInt int.vals)
  , line "Integer narrow" (concatMap (uncurry integerNarrow)
      (pairs [0, 1, -1, 1000, -70000, 5000000000, -3037000500]))
  , line "Bits64 literal" (concatMap bits64Lit bits64.vals)
  , line "Bits64 division" [r | x <- bits64DivVals, y <- bits64Divisors, r <- bits64Div x y]
  , line "literals" literals
  , line "Char range" (concatMap chars (int.vals ++ [55295, 55296, 57343, 57344, 1114111, 1114112, 200, 65]))
  ])

export
fixedWidth : String
fixedWidth = concat (intersperse " ; "
  [ report int8, report int16, report int32, report int64, report int
  , report bits8, report bits16, report bits32, report bits64
  , bitOps "Int8" prim__and_Int8 prim__or_Int8 prim__xor_Int8 int8.vals
  , bitOps "Int16" prim__and_Int16 prim__or_Int16 prim__xor_Int16 int16.vals
  , bitOps "Int32" prim__and_Int32 prim__or_Int32 prim__xor_Int32 int32.vals
  , bitOps "Int64" prim__and_Int64 prim__or_Int64 prim__xor_Int64 int64.vals
  , bitOps "Bits8" prim__and_Bits8 prim__or_Bits8 prim__xor_Bits8 bits8.vals
  , bitOps "Bits16" prim__and_Bits16 prim__or_Bits16 prim__xor_Bits16 bits16.vals
  , bitOps "Bits32" prim__and_Bits32 prim__or_Bits32 prim__xor_Bits32 bits32.vals
  , bitOps "Bits64" prim__and_Bits64 prim__or_Bits64 prim__xor_Bits64 bits64.vals
  , fromDoubles, misc, nestedLines
  ])

main : IO String
main = pure fixedWidth
