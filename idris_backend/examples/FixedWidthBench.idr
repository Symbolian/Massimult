module FixedWidthBench

-- Loop kernels for the cost of the fixed-width translation (issue #302,
-- docs/Idris2-to-LambdaBase.md 4.6): the same mixing step in each type, so a row
-- differs from the `Int` row only by its wrapping, and a `mod` kernel for the
-- Bits64 helper. A benchmark script translates one kernel at a
-- time with `--exec` and times it.

%default total

-- x * 1103515245 + 12345, xor x shifted right by 7: a multiply, an add, a shift
-- and a xor per step, each of which a narrow type wraps
export
mixInt : Nat -> Int -> Int
mixInt Z x = x
mixInt (S k) x =
  let y = x * 1103515245 + 12345 in mixInt k (prim__xor_Int y (prim__shr_Int y 7))

export
mixInt8 : Nat -> Int8 -> Int8
mixInt8 Z x = x
mixInt8 (S k) x =
  let y = x * 77 + 57 in mixInt8 k (prim__xor_Int8 y (prim__shr_Int8 y 3))

export
mixInt32 : Nat -> Int32 -> Int32
mixInt32 Z x = x
mixInt32 (S k) x =
  let y = x * 1103515245 + 12345 in mixInt32 k (prim__xor_Int32 y (prim__shr_Int32 y 7))

export
mixBits8 : Nat -> Bits8 -> Bits8
mixBits8 Z x = x
mixBits8 (S k) x =
  let y = x * 77 + 57 in mixBits8 k (prim__xor_Bits8 y (prim__shr_Bits8 y 3))

export
mixBits32 : Nat -> Bits32 -> Bits32
mixBits32 Z x = x
mixBits32 (S k) x =
  let y = x * 1103515245 + 12345 in mixBits32 k (prim__xor_Bits32 y (prim__shr_Bits32 y 7))

export
mixBits64 : Nat -> Bits64 -> Bits64
mixBits64 Z x = x
mixBits64 (S k) x =
  let y = x * 6364136223846793005 + 1442695040888963407 in
  mixBits64 k (prim__xor_Bits64 y (prim__shr_Bits64 y 7))

-- an LCG summed modulo a prime: Int64's `mod` is Euclidean, Bits64's a helper
export
modInt64 : Nat -> Int64 -> Int64 -> Int64
modInt64 Z x acc = acc
modInt64 (S k) x acc =
  let y = x * 6364136223846793005 + 1442695040888963407 in
  modInt64 k y ((acc + y `mod` 1000003) `mod` 1000003)

export
modBits64 : Nat -> Bits64 -> Bits64 -> Bits64
modBits64 Z x acc = acc
modBits64 (S k) x acc =
  let y = x * 6364136223846793005 + 1442695040888963407 in
  modBits64 k y ((acc + y `mod` 1000003) `mod` 1000003)

main : IO Bits64
main = pure (mixBits64 10 1)
