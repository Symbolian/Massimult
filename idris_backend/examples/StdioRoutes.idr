module StdioRoutes

import Data.List
import PrimIO

-- Every way Idris sequences effects, in one order a native build also prints.

-- Polymorphic in the monad: `>>=` is a dictionary call, not the inlined `io_bind`.
twice : HasIO io => String -> io ()
twice s = do
  putStr s
  putStr s

-- `>>` as a value.
sequenceAll : List (IO ()) -> IO ()
sequenceAll = foldr (\a, b => a >> b) (pure ())

-- Binds written by hand on the primitives; the first action's result is unused.
handBind : IO a -> IO b -> IO b
handBind a b = fromPrim (\w => let MkIORes _ w' = toPrim a w in toPrim b w')

-- The second action closed over nothing: it must fire on every call, not once.
handClosed : IO ()
handClosed = fromPrim (\w => let MkIORes _ w' = toPrim (putStr "c1 ") w in toPrim (putStr "c2 ") w')

-- An action kept in data and run later.
record Job where
  constructor MkJob
  run : IO Int

main : IO Int
main = do
  twice "t "
  sequenceAll [putStr "f1 ", putStr "f2 "]
  traverse_ putStr ["w1 ", "w2 "]
  for_ [1, 2] (\i => putStr (show (the Int i) ++ " "))
  when True (putStr "if ")
  n <- map (+ 1) (MkJob (putStr "job " >> pure 41)).run
  m <- pure (+ 1) <*> (putStr "ap " >> pure 1)
  handBind (putStr "b1 ") (putStr "b2 ")
  handClosed
  handClosed
  _ <- putStr "unused "
  ignore (putStr "ign ")
  -- a pure `let`: the one kind that stays lazy (the pool's `grep` checks it)
  let pureLet = n + m
  putStrLn "end"
  pure pureLet
