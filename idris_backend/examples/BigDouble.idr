module BigDouble

-- Integers past 2^62 cast to Double: rounded once, to the nearest double, a tie to the
-- even one, as Chez does. Translate with `--directive integer=exact`.

%default total

pow : Integer -> Nat -> Integer
pow b Z = 1
pow b (S k) = b * pow b k

toD : Integer -> Double
toD = cast

main : IO (List (List Double))
main = pure
  -- values that a conversion limb by limb gets wrong in the last digit
  [ [toD (pow b k + 1) | b <- [3, 5, 7, 11, 13], k <- [28, 31, 34, 37]]
  -- halfway between two doubles, and one to either side of it
  , [toD (pow 2 64 + d) | d <- [2047, 2048, 2049, 6143, 6144, 6145]]
  , [toD (negate (pow 2 64) - d) | d <- [2047, 2048, 2049, 6143, 6144, 6145]]
  -- the edges of the small values, and of Double itself
  , [toD (pow 2 62 - 1), toD (pow 2 62), toD (pow 10 308), toD (pow 10 309), toD (negate (pow 10 309))]
  ]
