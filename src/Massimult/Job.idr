module Massimult.Job

import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import LambdaBase.EvalError
import LambdaBase.Lang
import LambdaBase.SExp
import Lib.Directory
import System.File

%default covering

-- A job is what an endpoint runs for a client: a directory with the options
-- (options.json) and the program (program.lbs, one LambdaBase module with its imports
-- merged). Its result is a directory with the outcome (result.json) and, when there is
-- one, the value (value.lbs, one LambdaBase term: main's normal form). Program and value
-- travel as LambdaBase text, never inside JSON.

||| The version of the job's form. An endpoint refuses another one.
public export
protocolVersion : Integer
protocolVersion = 1

||| What a job asks for at most, and in a result what was applied. Nothing leaves a limit
||| to the endpoint.
public export
record Limits where
  constructor MkLimits
  coreSeconds : Maybe Integer
  wallSeconds : Maybe Integer
  memoryKiB : Maybe Integer
  cells : Maybe Integer
  outputBytes : Maybe Integer
  valueBytes : Maybe Integer

public export
noLimits : Limits
noLimits = MkLimits Nothing Nothing Nothing Nothing Nothing Nothing

public export
record JobOptions where
  constructor MkJobOptions
  protocol : Integer
  ||| The client's version
  client : String
  ||| The digest of the client's standard library
  stdlib : String
  ||| Workers; 0 leaves the number to the endpoint
  threads : Integer
  ||| One of the endpoint's profiles by name; "" is its default
  profile : String
  ||| The hint lines of the program (`%autopar ...` without the marker), as text
  hints : List String
  ||| The modules the program holds whole
  roots : List String
  limits : Limits

public export
data JobStatus
  = ||| a value came back
    Done
  | ||| the evaluation ended with an error of the program
    Failed
  | ||| the endpoint ended the run: `killed` says why
    Killed
  | ||| the program has to come again with the modules of `needs` whole
    NeedsModules
  | ||| the endpoint did not take the job
    Refused

export
Eq JobStatus where
  Done == Done = True
  Failed == Failed = True
  Killed == Killed = True
  NeedsModules == NeedsModules = True
  Refused == Refused = True
  _ == _ = False

||| An error of a run: the name of an evaluation error's case (LambdaBase.EvalError) or a
||| code; the program's own text when the case has one; an incident number when the
||| endpoint kept the details in its log.
public export
record JobError where
  constructor MkJobError
  name : String
  text : Maybe String
  incident : Maybe String

||| The figures of a run.
public export
record Figures where
  constructor MkFigures
  ||| The time of the reduction alone, in milliseconds
  reductionMs : Double
  ||| The time of the whole job at the endpoint, in milliseconds
  wallMs : Double
  coreSeconds : Double
  rewrites : Integer
  transport : Integer
  threads : Integer
  memoryKiB : Integer

public export
record JobResult where
  constructor MkJobResult
  status : JobStatus
  error : Maybe JobError
  ||| Why a run was ended: quota, time, memory, output or cancelled
  killed : Maybe String
  needs : List String
  figures : Maybe Figures
  ||| The limits that applied
  limits : Limits

||| A result without figures: a job that did not run.
export
resultOf : JobStatus -> JobResult
resultOf status = MkJobResult status Nothing Nothing [] Nothing noLimits

||| An evaluation error as it travels: the name of its case, and its text when it has one.
export
errorOfEval : EvalError -> JobError
errorOfEval (RunOutOfReductions n) = MkJobError "RunOutOfReductions" (Just (show n)) Nothing
errorOfEval (RunOutOfMemory s) = MkJobError "RunOutOfMemory" (Just s) Nothing
errorOfEval DivisionByZero = MkJobError "DivisionByZero" Nothing Nothing
errorOfEval InvalidConversion = MkJobError "InvalidConversion" Nothing Nothing
errorOfEval IndexOutOfRange = MkJobError "IndexOutOfRange" Nothing Nothing
errorOfEval (IndexError s) = MkJobError "IndexError" (Just s) Nothing
errorOfEval (UserError s) = MkJobError "UserError" (Just s) Nothing
errorOfEval (FileError s) = MkJobError "FileError" (Just s) Nothing
errorOfEval (SocketError s) = MkJobError "SocketError" (Just s) Nothing
errorOfEval (Deadlock s) = MkJobError "Deadlock" (Just s) Nothing
errorOfEval (OtherError s) = MkJobError "OtherError" (Just s) Nothing

||| The evaluation error an endpoint named. A name that is none of the cases is a code:
||| it is shown with its incident number, when it has one.
export
evalOfError : JobError -> EvalError
evalOfError e =
  -- a case whose words stayed in the endpoint's log shows the number they are kept under
  let t = fromMaybe (maybe "" ("incident " ++) e.incident) e.text in
  case e.name of
    "RunOutOfReductions" => RunOutOfReductions (cast t)
    "RunOutOfMemory" => RunOutOfMemory t
    "DivisionByZero" => DivisionByZero
    "InvalidConversion" => InvalidConversion
    "IndexOutOfRange" => IndexOutOfRange
    "IndexError" => IndexError t
    "UserError" => UserError t
    "FileError" => FileError t
    "SocketError" => SocketError t
    "Deadlock" => Deadlock t
    "OtherError" => OtherError t
    code => OtherError (code ++ (if t == "" then "" else ": " ++ t))

-- === JSON

statusName : JobStatus -> String
statusName Done = "ok"
statusName Failed = "error"
statusName Killed = "killed"
statusName NeedsModules = "needs-modules"
statusName Refused = "refused"

statusOf : String -> Maybe JobStatus
statusOf "ok" = Just Done
statusOf "error" = Just Failed
statusOf "killed" = Just Killed
statusOf "needs-modules" = Just NeedsModules
statusOf "refused" = Just Refused
statusOf _ = Nothing

-- A whole number is written without a fraction.
number : Double -> String
number d =
  let whole : Integer = cast d
  in if cast whole == d && abs d < 1.0e15 then show whole else show d

-- One value on one line; an object's members on lines of their own at the top.
text : JSON -> String
text JNull = "null"
text (JBoolean b) = if b then "true" else "false"
text (JNumber d) = number d
text (JString s) = show (JString s)
text (JArray xs) = "[" ++ joinBy ", " (map text xs) ++ "]"
text (JObject ms) = "{" ++ joinBy ", " (map (\(k, v) => show (JString k) ++ ": " ++ text v) ms) ++ "}"

document : List (String, JSON) -> String
document ms = "{\n" ++ joinBy ",\n" (map (\(k, v) => "  " ++ show (JString k) ++ ": " ++ text v) ms) ++ "\n}\n"

int : Integer -> JSON
int = JNumber . cast

limitKeys : List (String, Limits -> Maybe Integer)
limitKeys =
  [ ("core-seconds", coreSeconds), ("wall-seconds", wallSeconds), ("memory-kib", memoryKiB)
  , ("cells", cells), ("output-bytes", outputBytes), ("value-bytes", valueBytes) ]

limitsJSON : Limits -> JSON
limitsJSON l = JObject (mapMaybe (\(k, get) => (\n => (k, int n)) <$> get l) limitKeys)

||| The text of options.json.
export
writeOptions : JobOptions -> String
writeOptions o = document
  [ ("protocol", int o.protocol)
  , ("client", JString o.client)
  , ("stdlib", JString o.stdlib)
  , ("threads", int o.threads)
  , ("profile", JString o.profile)
  , ("hints", JArray (map JString o.hints))
  , ("roots", JArray (map JString o.roots))
  , ("limits", limitsJSON o.limits) ]

||| The text of result.json.
export
writeResult : JobResult -> String
writeResult r = document $
  [ ("status", JString (statusName r.status)) ]
  ++ maybe [] (\e => [("error", JObject ([("name", JString e.name)]
                                         ++ maybe [] (\t => [("text", JString t)]) e.text
                                         ++ maybe [] (\i => [("incident", JString i)]) e.incident))]) r.error
  ++ maybe [] (\k => [("killed", JString k)]) r.killed
  ++ (if isNil r.needs then [] else [("needs", JArray (map JString r.needs))])
  ++ maybe [] (\f => [("figures", JObject
        [ ("reduction-ms", JNumber f.reductionMs), ("wall-ms", JNumber f.wallMs)
        , ("core-seconds", JNumber f.coreSeconds), ("rewrites", int f.rewrites)
        , ("transport", int f.transport), ("threads", int f.threads)
        , ("memory-kib", int f.memoryKiB) ])]) r.figures
  ++ [ ("limits", limitsJSON r.limits) ]

-- Reading: a closed form. A key that is not known, a member of another kind and a
-- number that is not whole where a count stands are errors.

members : String -> JSON -> Either String (List (String, JSON))
members _ (JObject ms) = Right ms
members what _ = Left (what ++ ": an object is expected")

known : String -> List String -> List (String, JSON) -> Either String ()
known what keys ms = case filter (\k => not (elem k keys)) (map fst ms) of
  [] => Right ()
  (k :: _) => Left (what ++ ": unknown key " ++ show k)

str : String -> JSON -> Either String String
str _ (JString s) = Right s
str what _ = Left (what ++ ": a string is expected")

whole : String -> JSON -> Either String Integer
whole what (JNumber d) =
  let n : Integer = cast d in if cast n == d then Right n else Left (what ++ ": a whole number is expected")
whole what _ = Left (what ++ ": a number is expected")

num : String -> JSON -> Either String Double
num _ (JNumber d) = Right d
num what _ = Left (what ++ ": a number is expected")

strings : String -> JSON -> Either String (List String)
strings what (JArray xs) = traverse (str what) xs
strings what _ = Left (what ++ ": a list is expected")

need : String -> String -> List (String, JSON) -> Either String JSON
need what key ms = maybe (Left (what ++ ": " ++ show key ++ " is missing")) Right (lookup key ms)

opt : (String -> JSON -> Either String a) -> String -> List (String, JSON) -> Either String (Maybe a)
opt read key ms = case lookup key ms of
  Nothing => Right Nothing
  Just v => Just <$> read key v

readLimits : String -> JSON -> Either String Limits
readLimits what json = do
  ms <- members what json
  known what (map fst limitKeys) ms
  [| MkLimits (opt whole "core-seconds" ms) (opt whole "wall-seconds" ms) (opt whole "memory-kib" ms)
              (opt whole "cells" ms) (opt whole "output-bytes" ms) (opt whole "value-bytes" ms) |]

||| options.json. An unknown key is refused.
export
readOptions : String -> Either String JobOptions
readOptions src = do
  let what = "options.json"
  json <- maybe (Left (what ++ ": not JSON")) Right (parse src)
  ms <- members what json
  known what ["protocol", "client", "stdlib", "threads", "profile", "hints", "roots", "limits"] ms
  [| MkJobOptions (need what "protocol" ms >>= whole "protocol") (need what "client" ms >>= str "client")
                  (need what "stdlib" ms >>= str "stdlib") (need what "threads" ms >>= whole "threads")
                  (need what "profile" ms >>= str "profile") (need what "hints" ms >>= strings "hints")
                  (need what "roots" ms >>= strings "roots") (need what "limits" ms >>= readLimits "limits") |]

readError : String -> JSON -> Either String JobError
readError what json = do
  ms <- members what json
  known what ["name", "text", "incident"] ms
  [| MkJobError (need what "name" ms >>= str "name") (opt str "text" ms) (opt str "incident" ms) |]

readFigures : String -> JSON -> Either String Figures
readFigures what json = do
  ms <- members what json
  known what ["reduction-ms", "wall-ms", "core-seconds", "rewrites", "transport", "threads", "memory-kib"] ms
  [| MkFigures (need what "reduction-ms" ms >>= num "reduction-ms") (need what "wall-ms" ms >>= num "wall-ms")
               (need what "core-seconds" ms >>= num "core-seconds") (need what "rewrites" ms >>= whole "rewrites")
               (need what "transport" ms >>= whole "transport") (need what "threads" ms >>= whole "threads")
               (need what "memory-kib" ms >>= whole "memory-kib") |]

||| A result as JSON. An unknown key or status is refused.
export
readResultJSON : JSON -> Either String JobResult
readResultJSON json = do
  let what = "result.json"
  ms <- members what json
  known what ["status", "error", "killed", "needs", "figures", "limits"] ms
  name <- need what "status" ms >>= str "status"
  status <- maybe (Left (what ++ ": unknown status " ++ show name)) Right (statusOf name)
  [| MkJobResult (pure status) (opt readError "error" ms) (opt str "killed" ms)
                 (fromMaybe [] <$> opt strings "needs" ms) (opt readFigures "figures" ms)
                 (fromMaybe noLimits <$> opt readLimits "limits" ms) |]

||| result.json.
export
readResult : String -> Either String JobResult
readResult src = maybe (Left "result.json: not JSON") Right (parse src) >>= readResultJSON

-- === The directories

||| The files of a job and of its result.
export
optionsFile, programFile, resultFile, valueFile : (dir : String) -> String
optionsFile dir = dir ++ dirSep ++ "options.json"
programFile dir = dir ++ dirSep ++ "program.lbs"
resultFile dir = dir ++ dirSep ++ "result.json"
valueFile dir = dir ++ dirSep ++ "value.lbs"

put : String -> String -> IO (Either String ())
put file content = do
  Right () <- writeFile file content
    | Left err => pure (Left (file ++ ": " ++ show err))
  pure (Right ())

get : String -> IO (Either String String)
get file = do
  Right content <- readFile file
    | Left err => pure (Left (file ++ ": " ++ show err))
  pure (Right content)

||| Writes a job into a directory that exists: the options and the program. The hint
||| lines travel in the options, so the program's text is written without them.
export
putJob : (dir : String) -> JobOptions -> LBModule -> IO (Either String ())
putJob dir options program =
  case writeLBModuleFlat ({ pragmas := [] } program) of
    Left err => pure (Left ("the program cannot be written: " ++ err))
    Right text => do
      Right () <- put (optionsFile dir) (writeOptions options)
        | Left err => pure (Left err)
      put (programFile dir) text

||| Reads a job: the options and the program.
export
getJob : (dir : String) -> IO (Either String (JobOptions, LBModule))
getJob dir = do
  Right optionsText <- get (optionsFile dir)
    | Left err => pure (Left err)
  Right programText <- get (programFile dir)
    | Left err => pure (Left err)
  pure $ do
    options <- readOptions optionsText
    program <- either (\e => Left ("program.lbs: " ++ e)) Right (parseLBModule programText)
    pure (options, program)

||| Writes a result into a directory that exists, the value when there is one.
export
putResult : (dir : String) -> JobResult -> Maybe LBTm -> IO (Either String ())
putResult dir result value = do
  Right () <- the (IO (Either String ())) $ case value of
                Nothing => pure (Right ())
                Just tm => case writeTerm tm of
                  Left err => pure (Left ("the value cannot be written: " ++ err))
                  Right text => put (valueFile dir) text
    | Left err => pure (Left err)
  put (resultFile dir) (writeResult result)

||| Reads a result; the value when its status is ok.
export
getResult : (dir : String) -> IO (Either String (JobResult, Maybe LBTm))
getResult dir = do
  Right resultText <- get (resultFile dir)
    | Left err => pure (Left err)
  case readResult resultText of
    Left err => pure (Left err)
    Right result =>
      if result.status /= Done then pure (Right (result, Nothing)) else do
        Right valueText <- get (valueFile dir)
          | Left err => pure (Left err)
        pure (either (\e => Left ("value.lbs: " ++ e)) (\tm => Right (result, Just tm)) (readTerm valueText))
