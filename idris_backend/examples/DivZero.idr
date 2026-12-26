module DivZero

%default total

-- A zero divisor: the Chez backend stops with the Prelude's "Unhandled input"
-- crash; the lambda-base translation drops that test (docs/Idris2-to-LambdaBase.md
-- 4.6), so Massimult's own Division by zero stops it instead.

main : IO Int
main = pure (sum [a `mod` b | a <- [7], b <- [1, 0]])
