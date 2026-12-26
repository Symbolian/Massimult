module IntegerSum

-- A loop on Integer: a comparison of two Integers, an addition of two and an
-- addition of a literal per step, all on small values. With NatFib it measures
-- what `--directive integer=exact` costs where Integer never leaves the Int range
-- (docs/Idris2-to-LambdaBase.md, 4.6).

%default covering

sumTo : Integer -> Integer -> Integer -> Integer
sumTo acc i n = if i > n then acc else sumTo (acc + i) (i + 1) n

main : IO String
main = pure (show (sumTo 0 1 100000))
