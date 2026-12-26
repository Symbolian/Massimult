module StdioRuntime

import PrimIO

-- What `unsafePerformIO` in pure code asks of the run's tuple, beyond `StdioUnsafe`.

noisy : String -> Int -> Int
noisy s x = unsafePerformIO (putStr s >> pure x)

-- Top-level constants read one another whatever their names: the definitions come to
-- the backend sorted by name, so these two precede the constant they read.
zLast : Int

aFirst : Int
aFirst = zLast + 1

-- The same, through a helper.
readsLast : Int -> Int
readsLast x = x + zLast

bViaHelper : Int
bViaHelper = readsLast 1

zLast = unsafePerformIO (putStr "zLast " >> pure 5)

-- Only a comparison of two of its parameters (on the primitive: `<` would be a call, and
-- no such function): the third is still an argument, and fires.
lessThan : Int -> Int -> Int -> Bool
lessThan x y _ = case prim__lt_Int x y of
  0 => False
  _ => True

main : IO Int
main = do
  putStr "start "
  -- `traverse_` goes through `*>`, whose `eff` let unpacks a dictionary: a helper that
  -- reaches no mint, in a program whose run has a tuple.
  traverse_ putStr ["w1 ", "w2 "]
  putStr "after-traverse "
  let c = if lessThan 1 2 (noisy "cmp-arg " 0) then 1 else 2
  putStr "after-cmp "
  putStrLn "end"
  pure (aFirst + bViaHelper + c)
