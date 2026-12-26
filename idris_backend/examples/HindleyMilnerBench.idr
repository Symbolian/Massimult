-- The native side of the comparison: HindleyMilnerPar's report compiled with
-- Chez, timed in-process. Run as `hmbench <depth> <mode>` (mode 0: W, 1: the
-- parallel variant); prints the report and the time of computing it.
module HindleyMilnerBench

import Data.String
import HindleyMilnerPar
import System
import System.Clock

%default covering

main : IO ()
main = do
  [_, d, m] <- getArgs
    | _ => putStrLn "usage: hmbench <depth> <mode>"
  t0 <- clockTime Monotonic
  let r = reportFor (cast (the Integer (cast d))) (cast m)
  putStr r
  t1 <- clockTime Monotonic
  let ns = toNano (timeDifference t1 t0)
  putStrLn ("time: " ++ show (ns `div` 1000) ++ " us")
