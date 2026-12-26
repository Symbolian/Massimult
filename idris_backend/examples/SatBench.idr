-- The native side of the comparison: Sat's report compiled with Chez, timed
-- in-process. Run as `satbench <vars> <seed> <mode>`; prints the report and the time
-- of computing it.
module SatBench

import Sat
import System
import System.Clock

%default covering

main : IO ()
main = do
  [_, n, s, m] <- getArgs
    | _ => putStrLn "usage: satbench <vars> <seed> <mode>"
  t0 <- clockTime Monotonic
  let r = reportFor (cast n) (cast s) (cast m)
  t1 <- clockTime Monotonic
  putStr r
  let ns = toNano (timeDifference t1 t0)
  putStrLn ("time: " ++ show (ns `div` 1000) ++ " us")
