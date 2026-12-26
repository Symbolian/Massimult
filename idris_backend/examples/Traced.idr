module Traced

import Debug.Trace

-- `trace` is `unsafePerformIO` around a `putStrLn`, so its messages are effects of pure
-- code. Each fires, and the values are a native build's; so is the order of the
-- messages, but for the one in `sumSquares`.

fib : Int -> Int
fib n = trace ("fib " ++ show n) (if n < 2 then n else fib (n - 1) + fib (n - 2))

-- In a closure run by `foldr`. A native build evaluates `foldr`'s recursive call, an
-- argument of the closure, before the closure, so it prints `sq 3`, `sq 2`, `sq 1`.
-- `foldr` reaches no mint, so that argument stays lazy here, and the engines print
-- `sq 1`, `sq 2`, `sq 3` (Lambda, which evaluates arguments first, keeps the native order).
sumSquares : List Int -> Int
sumSquares = foldr (\x, acc => trace ("sq " ++ show x) (x * x) + acc) 0

-- In a `where` helper.
halve : Int -> Int
halve x = go x
  where
    go : Int -> Int
    go y = trace ("go " ++ show y) (y `div` 2)

-- A `Lazy` argument fires only if it is forced.
orElse : Int -> Lazy Int -> Int
orElse x l = if x > 0 then x else force l

main : IO Int
main = do
  putStrLn "start"
  let a = fib 3
  putStrLn ("fib 3 = " ++ show a)
  let b = sumSquares [1, 2, 3]
  putStrLn ("squares = " ++ show b)
  let c = halve 10
  putStrLn ("halve = " ++ show c)
  let d = orElse 1 (trace "not forced" 7)
  putStrLn ("orElse 1 = " ++ show d)
  let e = orElse 0 (trace "forced" 7)
  putStrLn ("orElse 0 = " ++ show e)
  pure (a + b + c + d + e)
