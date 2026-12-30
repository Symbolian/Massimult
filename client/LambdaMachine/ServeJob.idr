module LambdaMachine.ServeJob

import Data.List
import Data.Maybe
import Data.String
import LambdaBase.EvalError
import LambdaBase.Lang
import LambdaBase.SExp
import LambdaMachine.Compile.Errors
import Lib.Pipe
import Lib.Timing
import Massimult.Job
import Massimult.Pipeline
import System
import System.Clock

%default covering

-- The reference endpoint: this client as the program an endpoint is,
--   LambdaMachine run --job DIR --result DIR
-- It runs the job's program on engine Lambda. It is the open example of the form a job
-- and its result have, and what the tests of the client's side run against. It knows one
-- profile, its default, applies no limit and counts reductions where another endpoint
-- has its own figures.

refuse : (result : String) -> String -> String -> IO ()
refuse result name text = do
  ignore (putResult result ({ error := Just (MkJobError name (Just text) Nothing) } (resultOf Refused)) Nothing)

||| The evaluation itself, in a process of its own: an error of the program at run time
||| ends the process it happens in.
export
runJobChild : (job, result : String) -> IO ()
runJobChild job result = do
  Right (options, modul) <- getJob job
    | Left (name, text) => refuse result name text
  clockStart <- clockTime Duration
  let es = lbFrontState modul.name modul.functions
  outcome <- the (IO (Either CompilerError FrontState)) $ case toLambdaBase es of
               Left err => pure (Left err)
               -- 1: the reductions are counted
               Right es1 => evalLambda 1 es1
  wall <- timing clockStart
  written <- the (IO (Either String ())) $ case outcome of
    Right es2 =>
      putResult result
        ({ figures := Just (MkFigures es2.evalMillis wall 0.0 (cast es2.reductions) 0 1 0) } (resultOf Done))
        (lbTm es2)
    Left (EvalError e) => putResult result ({ error := Just (errorOfEval e) } (resultOf Failed)) Nothing
    Left err => putResult result ({ error := Just (MkJobError "OtherError" (Just (show err)) Nothing) } (resultOf Failed)) Nothing
  case the (Either String ()) written of
    Right () => pure ()
    Left err => do putStrLn err; exitWith (ExitFailure 1)

||| One job: the check of what it asks for, then the evaluation as a child. A result is
||| written whatever happens to the program, and the status of this process is 0 then.
export
serveJob : (self : String) -> (job, result : String) -> IO ()
serveJob self job result = do
  -- the level first: a job of another level is refused by its number, whatever else it holds
  Right (options, modul) <- getJob job
    | Left (name, text) => refuse result name text
  if options.profile /= ""
    then refuse result "profile" ("this endpoint has its default profile only, not " ++ options.profile)
    else do
      status <- runProgram self ["--job-child", "--job", job, "--result", result]
      when (status /= 0) $
        ignore (putResult result
          ({ error := Just (MkJobError "OtherError" (Just ("the evaluation ended with status " ++ show status)) Nothing) }
           (resultOf Failed)) Nothing)

||| The reference endpoint of itself (`LambdaMachine describe --result DIR`): the levels
||| it takes; one profile, its default; nothing behind it, engine Lambda is in this program.
export
describeSelf : (name, build : String) -> (result : String) -> IO ()
describeSelf name build result = do
  Right () <- describe result name build [] []
    | Left err => do putStrLn err; exitWith (ExitFailure 1)
  pure ()
