module Massimult.Endpoint

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import LambdaBase.Lang
import LambdaBase.SExp
import Lib.Directory
import Lib.Pipe
import Massimult.Job
import System
import System.Clock
import System.Directory
import System.File

%default covering

-- An endpoint runs jobs. It is a program of the same machine or a service (Massimult.Cloud).
-- A program is started as a child:
--   PROGRAM run --job DIR --result DIR
-- It reads the job from the one directory, writes the result into the other and ends
-- with status 0 when it has written a result, whatever the result says. The standard
-- streams are the client's: what the program of the job prints appears as it runs.

||| The endpoint: the one named, else what `$MATRIMA_ENDPOINT` names, else the program
||| `$MATRIMA_HOME/bin/matrima-job`, else `matrima-job` on the search path. A name that
||| begins with `https://` is a service, any other a program.
export
endpointProgram : (named : Maybe String) -> IO String
endpointProgram (Just program) = pure program
endpointProgram Nothing = do
  Nothing <- getEnv "MATRIMA_ENDPOINT"
    | Just e => pure e
  home <- getEnv "MATRIMA_HOME"
  pure (maybe "matrima-job" (\h => h ++ dirSep ++ "bin" ++ dirSep ++ "matrima-job") home)

||| A directory of its own for one job, under $TMPDIR or /tmp.
export
freshDir : IO (Either String String)
freshDir = do
  tmp <- getEnv "TMPDIR"
  pid <- getPID
  now <- clockTime UTC
  let dir = fromMaybe "/tmp" tmp ++ dirSep ++ "massimult-job-" ++ show pid ++ "-" ++ show (nanoseconds now)
  Right () <- createDir dir
    | Left err => pure (Left (dir ++ ": " ++ show err))
  pure (Right dir)

||| The directories of a job go when its result is read.
export
cleanUp : (dir : String) -> IO ()
cleanUp dir = do
  let job = dir ++ dirSep ++ "job"
      result = dir ++ dirSep ++ "result"
  ignore (removeFile (optionsFile job))
  ignore (removeFile (programFile job))
  ignore (removeFile (resultFile result))
  ignore (removeFile (valueFile result))
  ignore (removeDir job)
  ignore (removeDir result)
  ignore (removeDir dir)

||| One job at a local endpoint: the result and, when its status is ok, the value. Left
||| says what went wrong between client and endpoint; what went wrong with the program
||| is in the result.
export
runJob : (program : String) -> JobOptions -> LBModule -> IO (Either String (JobResult, Maybe LBTm))
runJob program options modul = do
  Right dir <- freshDir
    | Left err => pure (Left err)
  let job = dir ++ dirSep ++ "job"
      result = dir ++ dirSep ++ "result"
  Right () <- createDir job
    | Left err => pure (Left (job ++ ": " ++ show err))
  Right () <- createDir result
    | Left err => pure (Left (result ++ ": " ++ show err))
  Right () <- putJob job options modul
    | Left err => do cleanUp dir; pure (Left err)
  status <- runProgram program ["run", "--job", job, "--result", result]
  answer <- the (IO (Either String (JobResult, Maybe LBTm))) $
    if status == 0 then getResult result
    else if status == 127 then pure (Left ("the endpoint " ++ program ++ " could not be started"))
    else pure (Left ("the endpoint " ++ program ++ " ended with status " ++ show status))
  cleanUp dir
  pure answer

-- === The digest of a standard library

-- FNV-1a over the code points of a text, 64 bits.
fnv : Bits64 -> String -> Bits64
fnv h s = foldl (\acc, c => (acc `xor` cast (ord c)) * 1099511628211) h (unpack s)

hex : Bits64 -> String
hex n = pack (go 16 (cast n) [])
  where
    digit : Integer -> Char
    digit d = if d < 10 then chr (ord '0' + cast d) else chr (ord 'a' + cast d - 10)
    go : Nat -> Integer -> List Char -> List Char
    go Z _ acc = acc
    go (S k) v acc = go k (v `div` 16) (digit (v `mod` 16) :: acc)

-- The LambdaM files under a directory, as paths from it, sorted.
sources : (dir : String) -> (under : String) -> IO (List String)
sources dir under = do
  Right names <- listDir (dir ++ under)
    | Left _ => pure []
  found <- traverse one (sort names)
  pure (concat found)
  where
    one : String -> IO (List String)
    one name = do
      let path = under ++ dirSep ++ name
      Right d <- openDir (dir ++ path)
        | Left _ => pure (if isSuffixOf ".lm" name then [path] else [])
      closeDir d
      sources dir path

||| The digest of the standard library a list of roots holds (`LambdaM/StdLib` under
||| each): the names and the texts of its files. Two clients with one digest compile a
||| library module to the same LambdaBase.
export
stdlibDigest : (roots : List String) -> IO String
stdlibDigest roots = do
  parts <- traverse (\root => do
              let dir = root ++ dirSep ++ "LambdaM" ++ dirSep ++ "StdLib"
              files <- sources dir ""
              traverse (\f => do Right text <- readFile (dir ++ f)
                                   | Left _ => pure (f, "")
                                 pure (f, text)) files) roots
  let h = foldl (\acc, (f, text) => fnv (fnv acc f) text) 14695981039346656037 (concat parts)
  pure (hex h)

||| Whether one of the roots holds a standard library (`LambdaM/StdLib`).
export
holdsLibrary : (roots : List String) -> IO Bool
holdsLibrary [] = pure False
holdsLibrary (root :: more) = do
  Right d <- openDir (root ++ dirSep ++ "LambdaM" ++ dirSep ++ "StdLib")
    | Left _ => holdsLibrary more
  closeDir d
  pure True

||| What the client says when an endpoint asks for modules and the library path holds no
||| library: the endpoint got no digest, so it could not know the client's library.
export
noLibrary : (path : String) -> String
noLibrary path =
  "the library path " ++ path ++ " holds no LambdaM/StdLib: the endpoint was not told the client's library, "
  ++ "asks for modules whole, and the job is sent a second time (-l DIR, or $MASSIMULT_PATH, names the directory that holds LambdaM)"

-- === What an endpoint says of itself

||| A local endpoint's description: `PROGRAM describe --result DIR` writes it into the
||| directory. An endpoint from before the call writes none.
export
describeProgram : (program : String) -> IO (Either String Description)
describeProgram program = do
  Right dir <- freshDir
    | Left err => pure (Left err)
  status <- runProgram program ["describe", "--result", dir]
  answer <- the (IO (Either String Description)) $
    if status == 127 then pure (Left ("the endpoint " ++ program ++ " could not be started")) else do
      Right text <- readFile (descriptionFile dir)
        | Left _ => pure (Left ("the endpoint " ++ program ++ " does not describe itself: it is from before the call `describe`"))
      pure (readDescription text)
  ignore (removeFile (descriptionFile dir))
  ignore (removeDir dir)
  pure answer
