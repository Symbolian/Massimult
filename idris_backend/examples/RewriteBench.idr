-- The native side of the comparison: Rewrite's report compiled with Chez, timed
-- in-process. Run as `rwbench <depth>`; prints the report and the time of computing it.
module RewriteBench

import Data.String
import Rewrite
import System
import System.Clock

%default covering

main : IO ()
main = do
  [_, d] <- getArgs
    | _ => putStrLn "usage: rwbench <depth>"
  t0 <- clockTime Monotonic
  let r = reportFor (cast (the Integer (cast d)))
  putStr r
  t1 <- clockTime Monotonic
  let ns = toNano (timeDifference t1 t0)
  putStrLn ("time: " ++ show (ns `div` 1000) ++ " us")
