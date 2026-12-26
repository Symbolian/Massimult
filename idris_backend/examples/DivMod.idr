module DivMod

%default total

-- Idris's Euclidean `div` and `mod` through the lambda-base codegen
-- (docs/Idris2-to-LambdaBase.md 4.6): every sign of dividend and divisor, the
-- extremes of Int and Int64 (`minBound div -1` wraps to minBound), divisors that
-- are variables and divisors that are literals of either sign, and Integer, whose
-- values here stay inside 64 bits. The Chez backend prints the same value.

dividends : List Int
dividends = [7, -7, 6, -6, 0, 1, -1, 9223372036854775807, -9223372036854775808]

divisors : List Int
divisors = [2, -2, 3, -3, 1, -1, 9223372036854775807, -9223372036854775808]

-- a sum that mixes every result in, its position too, so that a wrong one shows
mix : List Int -> Int
mix = foldl (\acc, v => acc * 31 + v) 17

intVar : List Int
intVar = [a `div` b | a <- dividends, b <- divisors] ++ [a `mod` b | a <- dividends, b <- divisors]

intLit : List Int
intLit = concatMap (\a => [a `div` 3, a `mod` 3, a `div` (-3), a `mod` (-3), a `div` 1, a `mod` 1,
                           (a + 1) `div` 7, (a + 1) `mod` 7]) dividends

int64Var : List Int64
int64Var = [cast a `div` cast b | a <- dividends, b <- divisors]
           ++ [cast a `mod` cast b | a <- dividends, b <- divisors]

int64Lit : List Int64
int64Lit = concatMap (\a => [a `div` 1000003, a `mod` 1000003, a `div` (-2), a `mod` (-2)])
                     (map cast dividends)

integers : List Integer
integers = [a `div` b | a <- small, b <- [2, -2, 3, -3, 1, -1]]
           ++ [a `mod` b | a <- small, b <- [2, -2, 3, -3, 1, -1]]
           ++ concatMap (\a => [a `div` 5, a `mod` 5, a `div` (-5), a `mod` (-5)]) small
  where
  small : List Integer
  small = [7, -7, 6, -6, 0, 1, -1, 1000000007, -1000000007]

-- the dividends and divisors come from lists, so nothing is folded at compile time
minDivNeg : (Int, Int, Int64, Int64)
minDivNeg = case ([a `div` b | a <- [-9223372036854775808], b <- [-1]],
                  [a `mod` b | a <- [-9223372036854775808], b <- [-1]]) of
              ([q], [r]) => (q, r, cast q, cast r)
              _ => (0, 0, 0, 0)

main : IO ((Int, Int, Int, Int, Int), (Int, Int, Int64, Int64), List Int)
main = pure ( (mix intVar, mix intLit, mix (map cast int64Var), mix (map cast int64Lit)
              , mix (map cast integers))
            , minDivNeg
            , [a `div` b | a <- [7, -7], b <- [2, -2]] ++ [a `mod` b | a <- [7, -7], b <- [2, -2]]
            )
