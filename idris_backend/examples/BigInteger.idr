module BigInteger

-- Integer and Nat past 2^63. Translate with `--directive integer=exact`: without
-- it Integer is the 64-bit Int and these wrap (the codegen warns).

%default total

fact : Nat -> Nat
fact Z = 1
fact (S k) = S k * fact k

pow2 : Nat -> Integer
pow2 Z = 1
pow2 (S k) = 2 * pow2 k

describe : Integer -> String
describe 0 = "zero"
describe 18446744073709551616 = "2^64"
describe _ = "other"

-- a constant case on a variable, its default computing with it
step : Integer -> Integer
step 0 = 0
step 1 = 1
step n = n - 1 + n

-- operations on two variables
add2 : Integer -> Integer -> Integer
add2 a b = a + b

bigger : Integer -> Integer -> Bool
bigger a b = a > b

times : Integer -> Integer -> Integer
times a b = a * b

-- a comparison of two variables, its branches computing with them
maxOf : Integer -> Integer -> Integer
maxOf a b = if a > b then a + 1 else b - 1

-- a cast to Char reads the whole value: only a code point gives a character
code : Integer -> Int
code n = ord (cast n)

main : IO (List String)
main = pure
  [ show (fact 25)
  , show (product [1 .. the Integer 30])
  , show (pow2 64 - 1)
  , show (negate (pow2 70) `div` 1000000007, negate (pow2 70) `mod` 1000000007)
  , show (pow2 100 `div` pow2 37, pow2 100 `mod` (pow2 37 + 1))
  , show (pow2 130 `div` negate (pow2 65 + 3), pow2 130 `mod` negate (pow2 65 + 3))
  , show (compare (pow2 63) (pow2 63 - 1), pow2 64 == 18446744073709551616, negate (pow2 64) < 0)
  , show (the Int (cast (pow2 64 + 5)), the Integer 9223372036854775807 + 1)
  , show (the Integer (-7) `div` 2, the Integer (-7) `mod` 2)
  , describe (pow2 64) ++ " " ++ describe (pow2 64 - pow2 64) ++ " " ++ describe 5
  -- an operation with a literal operand, at the edges of the Small range
  , show (pow2 62 - 1 + 1, negate (pow2 62) + 1, pow2 61 * 2, (pow2 31 + 5) * 3000000000)
  , show (negate (pow2 70) > 5, 5 >= pow2 70, pow2 62 - 1 < 4611686018427387904, negate (pow2 62) == -4611686018427387904)
  , show (step (pow2 64), step (pow2 62 - 1), step (negate (pow2 62) + 1), step 1)
  , show (add2 (pow2 62 - 1) (pow2 62 - 1), add2 (pow2 64) (negate (pow2 64)))
  , show (bigger (pow2 64) 5, bigger 5 (negate (pow2 64)), bigger 3 4)
  , show (pow2 70 * 3000000000, pow2 70 * (-7), times (negate (pow2 70)) (-3))
  , show (maxOf (pow2 64) 5, maxOf 5 (pow2 64), maxOf 4611686018427387903 0, maxOf (negate (pow2 62)) (negate (pow2 62) + 1))
  , show (map code [65, pow2 64 + 65, negate (pow2 64) + 65, pow2 62 + 65, 55296])
  ]
