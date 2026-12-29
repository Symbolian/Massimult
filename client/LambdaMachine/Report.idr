module LambdaMachine.Report

import Data.List
import Data.String
import Lib.Timing
import Massimult.Job
import Massimult.Pipeline
import System.Clock

%default total

formatRPS : Double -> String
formatRPS rps =
  let absR = abs rps
      (value, unit) =
        if absR >= 1.0e9 then (rps / 1.0e9, " GRPS")
        else if absR >= 1.0e6 then (rps / 1.0e6, " MRPS")
        else if absR >= 1.0e3 then (rps / 1.0e3, " kRPS")
        else (rps, " RPS")

      -- round to 2 decimals
      scale : Double
      scale = 100.0

      rounded : Double
      rounded =
        let x = value * scale
        in fromInteger (cast x) / scale

      s : String
      s = show rounded

      -- ensure exactly two decimals
      parts : (List Char, List Char)
      parts = break (== '.') (unpack s)

      formatted : String
      formatted =
        case parts of
          (whole, []) =>
            pack whole ++ ".00"
          (whole, '.' :: frac) =>
            let frac' = take 2 (frac ++ ['0','0'])
            in pack whole ++ "." ++ pack frac'
          _ => s
  in formatted ++ unit

||| A number with exactly six decimals.
sixDecimals : Double -> String
sixDecimals x =
  let s : String
      s = show x
  in case break (== '.') (unpack s) of
       (whole, []) => pack whole ++ ".000000"
       (whole, '.' :: frac) => pack whole ++ "." ++ pack (take 6 (frac ++ ['0','0','0','0','0','0']))
       _ => s

formatCount : Int -> String
formatCount count =
  let n : Double
      n = cast count
      absN : Double
      absN = if n < 0 then -n else n
  in if absN >= 1.0e12 then sixDecimals (n / 1.0e12) ++ " T"
     else if absN >= 1.0e9 then sixDecimals (n / 1.0e9) ++ " B"
     else if absN >= 1.0e6 then sixDecimals (n / 1.0e6) ++ " M"
     else if absN >= 1.0e3 then sixDecimals (n / 1.0e3) ++ " K"
     else sixDecimals n

||| Returns a string which reports about an evaluation on engine Lambda
export
reportEval : FrontState -> String
reportEval es =  "*** Lambda"
              ++ "\n Lambda in size       : " ++ show (programSize es)
              ++ "\n Lambda out size      : " ++ show (valueSize es)
              ++ "\n Reductions           : " ++ formatCount (reductions es)
              ++ "\n Max cells lambda     : " ++ formatCount 0
              ++ "\n Eval parallel        : 0.0"
              ++ "\n Time (millisec)      : " ++ sixDecimals (evalMillis es)
              ++ "\n Reductions per sec   : " ++ formatRPS (cast {to=Double} (reductions es) / (evalMillis es / 1000.0))

||| Returns a string which reports about a compilation
export
reportCompile : (engine : String) -> FrontState -> String
reportCompile engine es = "*** " ++ engine ++ "\n Lambda size: " ++ show (programSize es)

||| The report of a run at an endpoint, from the figures of its result
export
reportJob : Figures -> String
reportJob f =  "*** Matrima"
            ++ "\nRewrites              : " ++ formatCount (cast f.rewrites)
            ++ "\nTransport             : " ++ formatCount (cast f.transport)
            ++ "\nThreads               : " ++ show f.threads
            ++ "\nExecution time        : " ++ sixDecimals f.reductionMs ++ " millisec"
            ++ "\nJob time              : " ++ sixDecimals f.wallMs ++ " millisec"
            ++ "\nCore-seconds          : " ++ sixDecimals f.coreSeconds
            ++ "\nMax memory            : " ++ show f.memoryKiB ++ " KiB"

||| One `[trace]` line (debug bit 4) with the milliseconds since `clockBefore`.
export
traceStep : Bool -> String -> Clock Duration -> IO ()
traceStep on name clockBefore = do
  ms <- timing clockBefore
  when on $ putStrLn ("[trace] " ++ name ++ ": " ++ show ms ++ " ms")
