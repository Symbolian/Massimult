module NatFib

-- Doubly recursive Fibonacci on a real Nat: every step is an Integer test, an
-- Integer subtraction and an Integer addition, all on small values. It measures
-- what `--directive integer=exact` costs where Integer never leaves the Int range
-- (docs/Idris2-to-LambdaBase.md, 4.6).

%default total

fib : Nat -> Nat
fib Z = 0
fib (S Z) = 1
fib (S (S k)) = fib (S k) + fib k

main : IO String
main = pure (show (fib 25))
