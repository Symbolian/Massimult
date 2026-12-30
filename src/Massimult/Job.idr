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

||| The level of the job: of its form and of the LambdaBase it carries. A client states
||| it (`protocol`); an endpoint takes the levels from its oldest to its own and refuses
||| the rest (docs/specs/endpoint-protocol-spec, section 9). The case tests/job_level
||| fails when the files of the job change and this number was not looked at.
public export
protocolVersion : Integer
protocolVersion = 1

||| The oldest level whose jobs this library still reads right.
public export
oldestProtocol : Integer
oldestProtocol = 1

||| The levels from an oldest one to this library's, as an endpoint names them.
export
levelsFrom : (oldest : Integer) -> List Integer
levelsFrom oldest = if oldest > protocolVersion then [] else [oldest .. protocolVersion]

||| "level 1", "levels 1 to 3".
export
levelsText : List Integer -> String
levelsText [] = "no level"
levelsText [n] = "level " ++ show n
levelsText (n :: more) = "levels " ++ show n ++ " to " ++ show (foldl max n more)

||| Why an endpoint that takes `levels` refuses a job of level `n`; Nothing when it takes it.
export
levelRefusal : (levels : List Integer) -> (n : Integer) -> Maybe String
levelRefusal levels n =
  if elem n levels then Nothing else
    Just ("this endpoint takes jobs of " ++ levelsText levels ++ ", the job is of level " ++ show n ++ ": "
          ++ (if all (< n) levels then "the endpoint is the older one" else "the client is the older one"))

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

||| The level a job's options name. It is read before anything else of a job: the options
||| of another level may have keys, and its program operations, that this reader refuses.
export
levelOf : (optionsText : String) -> Either String Integer
levelOf src = do
  let what = "options.json"
  json <- maybe (Left (what ++ ": not JSON")) Right (parse src)
  ms <- members what json
  need what "protocol" ms >>= whole "protocol"

||| The levels of a job that an endpoint made with this library takes.
export
levels : List Integer
levels = levelsFrom oldestProtocol

||| Reads a job for an endpoint: the options and the program. Left: the name and the text of
||| the refusal, `protocol` for a job of a level the endpoint does not take, `job` for one
||| that is none.
export
getJob : (dir : String) -> IO (Either (String, String) (JobOptions, LBModule))
getJob dir = do
  Right optionsText <- get (optionsFile dir)
    | Left err => pure (Left ("job", err))
  case levelOf optionsText of
    Left err => pure (Left ("job", err))
    Right level => case levelRefusal levels level of
      Just text => pure (Left ("protocol", text))
      Nothing => do
        Right programText <- get (programFile dir)
          | Left err => pure (Left ("job", err))
        pure $ either (\e => Left ("job", e)) Right $ do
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

-- === What an endpoint says of itself

||| What an endpoint rests on: a program or a set of files behind it.
public export
record Part where
  constructor MkPart
  name : String
  ||| Which build it is; shown, never compared
  build : String
  ||| Whether the endpoint can work with it
  ok : Bool
  note : String

||| An endpoint's own description (the call `describe`; a service's capabilities).
public export
record Description where
  constructor MkDescription
  name : String
  build : String
  ||| The levels of a job it takes
  protocols : List Integer
  profiles : List String
  parts : List Part

||| The text of endpoint.json.
export
writeDescription : Description -> String
writeDescription d = document
  [ ("name", JString d.name)
  , ("build", JString d.build)
  , ("protocols", JArray (map int d.protocols))
  , ("profiles", JArray (map JString d.profiles))
  , ("parts", JArray (map (\p => JObject [ ("name", JString p.name), ("build", JString p.build)
                                         , ("ok", JBoolean p.ok), ("note", JString p.note) ]) d.parts)) ]

flag : String -> JSON -> Either String Bool
flag _ (JBoolean b) = Right b
flag what _ = Left (what ++ ": true or false is expected")

readPart : String -> JSON -> Either String Part
readPart what json = do
  ms <- members what json
  [| MkPart (fromMaybe "" <$> opt str "name" ms) (fromMaybe "" <$> opt str "build" ms)
            (fromMaybe True <$> opt flag "ok" ms) (fromMaybe "" <$> opt str "note" ms) |]

||| A description. An open form: a service says more in the same answer, and an endpoint
||| from before the call `describe` less; the levels alone must be there.
export
readDescription : String -> Either String Description
readDescription src = do
  let what = "the endpoint's description"
  json <- maybe (Left (what ++ ": not JSON")) Right (parse src)
  ms <- members what json
  levels <- need what "protocols" ms
  [| MkDescription (fromMaybe "" <$> opt str "name" ms) (fromMaybe "" <$> opt str "build" ms)
                   (case levels of
                      JArray xs => traverse (whole "protocols") xs
                      _ => Left "protocols: a list is expected")
                   (fromMaybe [] <$> opt strings "profiles" ms)
                   (case lookup "parts" ms of
                      Nothing => Right []
                      Just (JArray xs) => traverse (readPart "parts") xs
                      Just _ => Left "parts: a list is expected") |]

||| The file an endpoint writes its description into.
export
descriptionFile : (dir : String) -> String
descriptionFile dir = dir ++ dirSep ++ "endpoint.json"

||| A part an endpoint rests on.
export
part : (name, build : String) -> (ok : Bool) -> (note : String) -> Part
part = MkPart

||| An endpoint made with this library writes what it is into a directory that exists: its
||| name and build, its profiles, its parts; the levels are the library's.
export
describe : (dir : String) -> (name, build : String) -> (profiles : List String) -> List Part -> IO (Either String ())
describe dir name build profiles parts =
  put (descriptionFile dir) (writeDescription (MkDescription name build levels profiles parts))

||| What a client's level and an endpoint's description say of each other: the lines of
||| the chain, and whether everything fits.
export
chainOf : (client, clientBuild : String) -> (endpoint : String) -> Description -> (List String, Bool)
chainOf client clientBuild endpoint d =
  let takes = elem protocolVersion d.protocols
      named = if d.name == "" then endpoint else d.name
      built : String -> String
      built b = if b == "" then "" else " (" ++ b ++ ")"
      fits : Bool -> String
      fits ok = if ok then "fits" else "DOES NOT FIT"
      part : Part -> String
      part p = "part      " ++ p.name ++ built p.build ++ (if p.note == "" then "" else ", " ++ p.note) ++ ": " ++ fits p.ok
  in ( [ "client    " ++ client ++ built clientBuild ++ ", jobs of level " ++ show protocolVersion
       , "endpoint  " ++ named ++ built d.build ++ ", takes jobs of " ++ levelsText d.protocols ++ ": " ++ fits takes ]
       ++ map part d.parts
     , takes && all (.ok) d.parts )
