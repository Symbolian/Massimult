module StdioDefault

import PrimIO

-- A case default shared by several constructors and too big to copy is lifted to a
-- function of its own. Here it is lifted out of functions with effects, and must still
-- reach what they were given: the run's tuple, and the World of a bind written by hand.

data Shape = Circle Int | Square Int | Triangle Int | Hexagon Int

size : Shape -> Int
size (Circle r) = r
size (Square a) = a
size (Triangle b) = b
size (Hexagon s) = s

noisy : String -> Int -> Int
noisy s x = unsafePerformIO (putStr s >> pure x)

-- Pure code that fires: the lifted default calls `noisy`, which reads the run's tuple.
describe : Shape -> Int
describe (Circle r) = r
describe s = noisy "default " (size s * 3 + size s * size s - 7 + size s `div` 2)

-- The default under a hand-written bind, with the World Idris erased.
handCase : Shape -> IO ()
handCase s = fromPrim (\w =>
  let MkIORes _ w' = toPrim (putStr "bind ") w in
  case s of
    Circle _ => toPrim (putStr "circle ") w'
    _ => toPrim (putStr ("other " ++ show (size s * 3 + size s * size s - 7) ++ " ")) w')

main : IO Int
main = do
  putStr "start "
  let a = describe (Circle 1)
  let b = describe (Square 2)
  let c = describe (Hexagon 3)
  putStr "after-describe "
  handCase (Circle 1)
  handCase (Triangle 2)
  putStrLn "end"
  pure (a + b + c)
