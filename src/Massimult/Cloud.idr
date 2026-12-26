module Massimult.Cloud

import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import LambdaBase.Lang
import LambdaBase.SExp
import Lib.Directory
import Lib.Pipe
import Massimult.Endpoint
import Massimult.Job
import System
import System.Directory
import System.File

%default covering

-- An endpoint that is a service: the job travels over HTTPS, with a token. The transport is
-- the program `curl`, called with its arguments as they are (no shell) and held to https.
-- The token is read from a file that only its owner can read and goes to curl in a file of
-- the job's own directory, never on a command line. What the service names, a job's id, is
-- checked before it becomes part of an address.
--   POST /jobs (options, program, stdin)   -> the job's id
--   GET  /jobs/ID?wait=S                   -> its state; its result when it is done
--   GET  /jobs/ID/output?from=N            -> what the program printed, from byte N
--   GET  /jobs/ID/value                    -> the value's term

||| An endpoint named by an https address is a service; any other name is a program.
export
isService : String -> Bool
isService = isPrefixOf "https://"

hexDigit : Char -> Bool
hexDigit c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')

||| The file that holds the token: `$MATRIMA_TOKEN`, else `~/.config/matrima/token`.
export
tokenFile : IO String
tokenFile = do
  Nothing <- getEnv "MATRIMA_TOKEN"
    | Just f => pure f
  home <- getEnv "HOME"
  pure (fromMaybe "." home ++ "/.config/matrima/token")

-- The token of a file that nobody but its owner may read: 64 hex digits.
readToken : IO (Either String String)
readToken = do
  file <- tokenFile
  mode <- fileMode file
  if mode < 0 then pure (Left ("no token: " ++ file ++ " is not there (or name the file with MATRIMA_TOKEN)")) else
    if mode `mod` 64 /= 0 then pure (Left ("the token's file " ++ file ++ " can be read by others: chmod 600 it")) else do
      Right text <- readFile file
        | Left err => pure (Left (file ++ ": " ++ show err))
      let token = trim text
      pure (if length token == 64 && all hexDigit (unpack token) then Right token
            else Left (file ++ " does not hold a token (64 hex digits)"))

-- The last status of a file of response headers, and its Content-Length.
statusOf : String -> (Int, Integer)
statusOf headers =
  let ls = lines headers
      codes = mapMaybe (\l => if isPrefixOf "HTTP/" l then (case words l of (_ :: c :: _) => parsePositive c; _ => Nothing) else Nothing) ls
      sizes = mapMaybe (\l => let (k, v) = break (== ':') (unpack l) in
                                if toLower (pack k) == "content-length" then parsePositive (trim (pack (drop 1 v))) else Nothing) ls
  in (fromMaybe 0 (last' codes), fromMaybe 0 (last' sizes))

member : String -> JSON -> Maybe JSON
member k (JObject ms) = lookup k ms
member _ _ = Nothing

textOf : JSON -> Maybe String
textOf (JString s) = Just s
textOf _ = Nothing

-- What a refusal of the service says to the user.
refusal : Int -> String -> String
refusal 401 _ = "the service did not accept the token"
refusal 402 _ = "the quota of this account is used up"
refusal 413 _ = "the job is too large for the service"
refusal 429 _ = "this account has a job that is not done"
refusal code body =
  "the service answered " ++ show code ++ maybe "" (\t => ": " ++ t) (parse body >>= member "error" >>= textOf)

||| One job at a service: the result and, when its status is ok, the value. The program's
||| output appears as it comes. `stdin`: the client's standard input is the program's.
export
runCloudJob : (url : String) -> (stdin : Bool) -> JobOptions -> LBModule -> IO (Either String (JobResult, Maybe LBTm))
runCloudJob url stdin options modul = do
  Right token <- readToken
    | Left err => pure (Left err)
  Right dir <- freshDir
    | Left err => pure (Left err)
  let job = dir ++ dirSep ++ "job"
      auth = dir ++ dirSep ++ "auth"
      headers = dir ++ dirSep ++ "headers"
      reply = dir ++ dirSep ++ "reply"
      base = if isSuffixOf "/" url then substr 0 (length url `minus` 1) url else url
      tidy : IO ()
      tidy = do
        ignore (removeFile auth); ignore (removeFile headers); ignore (removeFile reply)
        cleanUp dir
      -- one request: the status and the body's length; Left when the service was not reached
      curl : List String -> IO (Either String (Int, Integer))
      curl args = do
        status <- runProgram "curl" (["--proto", "=https", "--silent", "--show-error", "-H", "@" ++ auth, "-D", headers] ++ args)
        if status == 127 then pure (Left "the program curl is needed for a service and was not found") else
          if status /= 0 then pure (Left ("the service at " ++ base ++ " was not reached (curl ended with " ++ show status ++ ")")) else do
            Right h <- readFile headers
              | Left err => pure (Left (headers ++ ": " ++ show err))
            pure (Right (statusOf h))
  Right () <- createDir job
    | Left err => pure (Left (job ++ ": " ++ show err))
  -- the header with the token: a file of this job that only the owner reads
  Right () <- writeFile auth ""
    | Left err => do tidy; pure (Left (auth ++ ": " ++ show err))
  ignore (chmodRaw auth 384)
  Right () <- writeFile auth ("Authorization: Bearer " ++ token ++ "\n")
    | Left err => do tidy; pure (Left (auth ++ ": " ++ show err))
  Right () <- putJob job options modul
    | Left err => do tidy; pure (Left err)
  if any (== '"') (unpack dir) then do tidy; pure (Left ("a directory with a quote in its name: " ++ dir)) else do
    Right (code, _) <- curl (["-F", "options=@\"" ++ optionsFile job ++ "\"", "-F", "program=@\"" ++ programFile job ++ "\""]
                             ++ (if stdin then ["-F", "stdin=@-"] else []) ++ ["-o", reply, base ++ "/jobs"])
      | Left err => do tidy; pure (Left err)
    body <- either (const "") id <$> readFile reply
    if code /= 202 then do tidy; pure (Left (refusal code body)) else
      case parse body >>= member "id" >>= textOf of
        Nothing => do tidy; pure (Left "the service gave no id for the job")
        Just id =>
          if not (length id == 32 && all hexDigit (unpack id)) then do tidy; pure (Left "the service gave an id that is none") else do
            let one = base ++ "/jobs/" ++ id
                -- what the program printed since byte `from`, straight to the standard output
                printed : Integer -> IO Integer
                printed from = do
                  Right (200, n) <- curl [one ++ "/output?from=" ++ show from]
                    | _ => pure from
                  pure (from + n)
                wait : Integer -> IO (Either String JSON)
                wait from = do
                  Right (200, _) <- curl ["-o", reply, one ++ "?wait=30"]
                    | Right (c, _) => pure (Left ("the service answered " ++ show c ++ " for the job"))
                    | Left err => pure (Left err)
                  Right text <- readFile reply
                    | Left err => pure (Left (reply ++ ": " ++ show err))
                  from' <- printed from
                  case parse text of
                    Nothing => pure (Left "the service's answer is not JSON")
                    Just state =>
                      if (member "state" state >>= textOf) == Just "done"
                        then pure (maybe (Left "the service gave no result") Right (member "result" state))
                        else wait from'
            Right result <- wait 0
              | Left err => do tidy; pure (Left err)
            case readResultJSON result of
              Left err => do tidy; pure (Left err)
              Right r =>
                if r.status /= Done then do tidy; pure (Right (r, Nothing)) else do
                  Right (200, _) <- curl ["-o", reply, one ++ "/value"]
                    | _ => do tidy; pure (Left "the service has no value for the job")
                  Right text <- readFile reply
                    | Left err => do tidy; pure (Left (reply ++ ": " ++ show err))
                  tidy
                  pure (either (\e => Left ("the value: " ++ e)) (\tm => Right (r, Just tm)) (readTerm text))
