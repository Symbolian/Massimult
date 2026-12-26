module DoubleNeg

%default total

-- Negating a Double: a zero changes its sign too, which 1.0 / x shows. The
-- operands are in a list, so Idris cannot fold the negations away at compile time.

xs : List Double
xs = [0.0, 0.5, 2.5, 1.0e21, 1.0 / 0.0]

main : IO (List (Double, Double, Double))
main = pure (map (\x => (negate x, negate (negate x), 1.0 / negate x)) xs)
