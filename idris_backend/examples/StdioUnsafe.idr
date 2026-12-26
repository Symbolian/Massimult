module StdioUnsafe

import PrimIO

-- `unsafePerformIO` inside pure code. Idris's own backends are strict, so each of
-- these fires where it stands, used or not; the order is what a native build prints.

noisy : String -> Int -> Int
noisy s x = unsafePerformIO (putStr s >> pure x)

-- Polymorphic: the action reaches the mint as a parameter.
runIt : IO a -> a
runIt act = unsafePerformIO act

-- One call away from the mint.
viaHelper : Int -> Int
viaHelper x = noisy "helper " x + 1

ignoreArg : Int -> Int
ignoreArg _ = 1

-- No parameter in the action: a closed term, which must fire on every call.
closedFire : Int -> Int
closedFire _ = unsafePerformIO (putStr "closed " >> pure 3)

-- A closed call in a function body, and in a recursive one: each run of the body fires.
closedCall : Int -> Int
closedCall x = noisy "lit " 1 + x

countdown : Int -> Int
countdown n = if n <= 0 then 0 else noisy "tick " 1 + countdown (n - 1)

-- Top-level constants fire once, at startup, however often they are read.
constant : Int
constant = unsafePerformIO (putStr "constant " >> pure 5)

-- One constant built on another.
constant2 : Int
constant2 = constant + unsafePerformIO (putStr "constant2 " >> pure 1)

-- A line read once: reading the constant twice must not consume a second line.
line : String
line = unsafePerformIO getLine

-- A constant read from a function, and from a function returning a Bool.
addConstant : Int -> Int
addConstant x = x + constant

isConstant : Int -> Bool
isConstant x = x == constant

main : IO Int
main = do
  putStr "start "
  -- an unused `let`: Idris drops this one itself
  let unused = noisy "let " 1
  putStr "after-let "
  -- an argument the function ignores
  let a = ignoreArg (noisy "arg " 2)
  putStr "after-arg "
  -- through helpers
  let c = viaHelper 1
  let d = runIt (putStr "run " >> pure 4)
  putStr "after-helpers "
  -- fired on each call
  let e = closedFire 0 + closedFire 1
  let e2 = closedCall 1 + closedCall 2
  let e3 = countdown 3
  putStr "after-closed "
  -- Operands: Idris leaves their order open, and Chez picks per expression. Here both
  -- go left to right, as this backend always does.
  let g = noisy "left " 1 + noisy "right " 2
  putStr "after-operands "
  -- a constructor field nobody reads
  let h = fst (the (Int, Int) (1, noisy "field " 2))
  putStr "after-field "
  -- closures over a mint, run by library functions that know nothing of mints
  let ys = map (noisy "map ") [1, 2]
  putStr "after-map "
  let k = foldr (\x, acc => noisy "fold " x + acc) 0 [1, 2]
  putStr "after-fold "
  let f = constant + constant2 + addConstant 1 + sum ys + k
  putStrLn (line ++ "/" ++ line)
  putStrLn (if isConstant 5 then "five" else "other")
  pure (a + c + d + e + e2 + e3 + f + g + h)
