module DivModBench

-- Loop kernels for the cost of Idris's `div` and `mod` through the lambda-base
-- codegen (docs/Idris2-to-LambdaBase.md 4.6): an Int64 LCG, its value
-- reduced or divided by 1000003 each step, once by the literal and once by a
-- parameter, which the translation cannot see is positive.
-- A benchmark script translates one kernel at a time with `--exec`
-- and times it.

%default total

step : Int64 -> Int64
step x = x * 6364136223846793005 + 1442695040888963407

-- the Int64 `mod` kernel of FixedWidthBench.idr (PR 314): two `mod`s a step
export
modLit : Nat -> Int64 -> Int64 -> Int64
modLit Z x acc = acc
modLit (S k) x acc =
  let y = step x in modLit k y ((acc + y `mod` 1000003) `mod` 1000003)

export
modVar : Int64 -> Nat -> Int64 -> Int64 -> Int64
modVar p Z x acc = acc
modVar p (S k) x acc =
  let y = step x in modVar p k y ((acc + y `mod` p) `mod` p)

-- one `div` a step; half the dividends are negative
export
divLit : Nat -> Int64 -> Int64 -> Int64
divLit Z x acc = acc
divLit (S k) x acc =
  let y = step x in divLit k y (acc + y `div` 1000003)

export
divVar : Int64 -> Nat -> Int64 -> Int64 -> Int64
divVar p Z x acc = acc
divVar p (S k) x acc =
  let y = step x in divVar p k y (acc + y `div` p)

main : IO Int64
main = pure (modLit 10 1 0)
