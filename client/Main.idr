-- Main

module Main

import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.String

import LambdaBase.SExp
import LambdaMachine.Compile.Errors
import LambdaMachine.Help
import LambdaMachine.Lang
import LambdaMachine.LoadFile
import LambdaMachine.Pretty
import LambdaMachine.Repl
import LambdaMachine.ReplParser
import LambdaMachine.ServeJob

import Lib.BuildId
import Lib.Directory
import Lib.Id
import Lib.Pretty
import Lib.Timing

import Massimult.Cloud
import Massimult.Endpoint
import Massimult.Job
import Massimult.Pipeline

import LambdaMachine.Parser

import System
import System.Clock
import System.File

import Text.PrettyPrint.Prettyprinter
%default total

-- Generated at http://www.network-science.de/ascii/
-- Font graffity

welcome : String
welcome = """
 .____                  ___.        .___          _____
 |    |   _____    _____\\_ |__    __| _/____     /     \\
 |    |   \\__  \\  /     \\| __ \\  / __ |\\__  \\   /  \\ /  \\
 |    |___ / __ \\|  Y Y  \\ \\_\\ \\/ /_/ | / __ \\_/    Y    \\
 |_______ (____  /__|_|  /___  /\\____ |(____  /\\____|__  /
         \\/    \\/      \\/    \\/      \\/     \\/         \\/

LambdaMachine - Massive Parallel Processing -
"""
  ++ versionString ++ "\n"

public export
data CLOpt
  = InputFile String
  | Engine String
  | RootPath String
  | DebugLevel Int
  | LetTuples
  | EvalAndExit
  | EmitLB String
  | KeepModule String
  | Endpoint String
  | Threads Integer
  | Profile String
  | Hint String
  | Limit String
  | StdlibDigest
  | Describe
  | Report
  | Dialogue
  | Version
  | Help

ActType : List String -> Type
ActType [] = List CLOpt
ActType (a :: as) = String -> ActType as

record OptDesc where
  constructor MkOpt
  flags : List String
  argdescs : List String
  action : ActType argdescs
  help : Maybe String

options : List OptDesc
options =   [  MkOpt ["--version", "-v"] [] [Version]
                  (Just "Display version string")
            ,  MkOpt ["--help", "-h", "-?"] [] [Help]
                  (Just "Display this help text")
            ,  MkOpt ["--test", "-t"] [] [EvalAndExit]
                  (Just "eval main and exit")
            ,  MkOpt ["--RootPath", "-l"] [""] (\p => [RootPath p])
                  (Just "specify path to the library (several with : between)")
            ,  MkOpt ["--engine", "-n"] [""] (\f => [Engine f])
                  (Just "Lambda (in this program) or Matrima (at an endpoint)")
            ,  MkOpt ["--endpoint"] ["program"] (\f => [Endpoint f])
                  (Just "the endpoint: a program, or the https address of a service; without it $MATRIMA_ENDPOINT, else $MATRIMA_HOME/bin/matrima-job, else matrima-job on the search path")
            ,  MkOpt ["--threads"] ["n"] (\f => [Threads (cast f)])
                  (Just "workers at the endpoint (0 leaves the number to it)")
            ,  MkOpt ["--profile"] ["name"] (\f => [Profile f])
                  (Just "one of the endpoint's profiles")
            ,  MkOpt ["--hint"] ["text"] (\f => [Hint f])
                  (Just "a hint line for the endpoint, beside the program's own (may be given several times)")
            ,  MkOpt ["--limit"] ["key=n"] (\f => [Limit f])
                  (Just "what a run at the endpoint may take at most: core-seconds, wall-seconds, memory-kib, cells, output-bytes or value-bytes")
            ,  MkOpt ["--stdlibDigest"] [] [StdlibDigest]
                  (Just "print the digest of the standard library under the library path and exit")
            ,  MkOpt ["--describe"] [] [Describe]
                  (Just "print what the endpoint says of itself, and whether client, endpoint and what it rests on fit; status 1 when not")
            ,  MkOpt ["--dialogue"] [] [Dialogue]
                  (Just "with -t at a service: the standard input goes line by line as the program asks, also when it is no terminal")
            ,  MkOpt ["--report"] [] [Report]
                  (Just "with -t: the report of the run on standard error, after the value")
            ,  MkOpt ["--debug"] ["n"] (\f => [DebugLevel (cast f)])
                  (Just "Debug level, a sum: 1=count the reductions of engine Lambda, 4=trace (default 3)")
            ,  MkOpt ["--letTuples"] [] [LetTuples]
                  (Just "a let of several bindings becomes one tuple")
            ,  MkOpt ["--emitLB"] ["dir"] (\f => [EmitLB f])
                  (Just "write the program as LambdaBase (<dir>/<module>.lbs, format 2): a .lm file after compile Steps 1-6b, a .lbs file as loaded")
            ,  MkOpt ["--keepModule"] ["module"] (\f => [KeepModule f])
                  (Just "load this module beside the program and keep all its functions (may be given several times)")
            -- accepted and ignored: engine Lambda needs no server
            ,  MkOpt ["--oneTimeServer"] [] [] Nothing
            ]


optUsage : OptDesc -> String
optUsage d
    = maybe "" -- Don't show anything if there's no help string (that means
               -- it's an internal option)
        (\h =>
            let optshow = showSep "," (flags d) ++ " " ++
                    showSep " " (map (\x => "<" ++ x ++ ">") (argdescs d)) in
                optshow ++ pack (replicate (minus 26 (length optshow)) ' ')
                ++ h ++ "\n") (help d)
  where
    showSep : String -> List String -> String
    showSep sep [] = ""
    showSep sep [x] = x
    showSep sep (x :: xs) = x ++ sep ++ showSep sep xs


export
versionMsg : String
versionMsg = "LambdaMachine, the Massimult compiler from LambdaM to LambdaBase " ++ versionString

||| A usage error (an option, the engine): exit status 2, apart from a failed program's 1.
usageError : String -> IO a
usageError msg = do
  ignore (fPutStrLn stderr msg)
  exitWith (ExitFailure 2)

export
usage : String
usage = versionMsg ++ "\n" ++
        "Usage: lambdaMachine [options] [input file]\n\n" ++
        "Available options:\n" ++
        concatMap (\u => "  " ++ optUsage u) options

processArgs : String -> (args : List String) -> List String -> ActType args ->
              Either String (List CLOpt, List String)
processArgs flag [] xs f = Right (f, xs)
processArgs flag (a :: as) [] f
    = Left $ "Missing argument <" ++ a ++ "> for flag " ++ flag
processArgs flag (a :: as) (x :: xs) f
    = processArgs flag as xs (f x)

matchFlag : (d : OptDesc) -> List String ->
            Either String (Maybe (List CLOpt, List String))
matchFlag d [] = Right Nothing -- Nothing left to match
matchFlag d (x :: xs)
    = if x `elem` flags d
         then do args <- processArgs x (argdescs d) xs (action d)
                 Right (Just args)
         else Right Nothing

findMatch : List OptDesc -> List String ->
            Either String (List CLOpt, List String)
findMatch [] [] = Right ([], [])
findMatch [] (f :: args)
    = case unpack f of
           '-' :: _ => Left ("Unknown option: " ++ f)
           _ => Right ([InputFile f], args)
findMatch (d :: ds) args
    = case !(matchFlag d args) of
           Nothing => findMatch ds args
           Just res => Right res

parseOpts : List OptDesc -> List String -> Either String (List CLOpt)
parseOpts opts [] = Right []
parseOpts opts args
   = do (cl, rest) <- findMatch opts args
        cls <- assert_total (parseOpts opts rest) -- 'rest' smaller than 'args'
        pure (cl ++ cls)

export
getOpts : List String -> Either String (List CLOpt)
getOpts opts = parseOpts options opts


export covering
getCmdOpts : IO (Either String (List CLOpt))
getCmdOpts = do
  (_ :: opts) <- getArgs
      | _ => pure (Left "Invalid command line")
  pure $ getOpts opts

-- Run any options (such as --version or --help) which imply printing a
-- message then exiting. Returns wheter the program should continue
covering
quitOpts : List CLOpt -> IO Bool
quitOpts [] = pure True
quitOpts (Version :: _)
    = do id <- buildId
         putStrLn (versionMsg ++ (if id == "" then "" else " (" ++ id ++ ")") ++ ", jobs of level " ++ show protocolVersion)
         pure False
quitOpts (Help :: _)
    = do putStrLn usage
         pure False
quitOpts (_ :: opts) = quitOpts opts

public export
record ParsedOpts where
  constructor MkParsedOpts
  inputFile : Maybe String
  engineName : Maybe String
  rootPath : Maybe String
  debugLevel : Int
  letTuples : Bool
  testMode : Bool
  emitLBDir : Maybe String
  keepModules : List String
  endpoint : Maybe String
  threads : Integer
  profile : String
  hints : List String
  limits : List String
  stdlibDigestOnly : Bool
  describeOnly : Bool
  report : Bool
  dialogue : Bool

defaultParsedOpts : ParsedOpts
defaultParsedOpts = MkParsedOpts Nothing Nothing Nothing defaultDebugLevel False False Nothing [] Nothing 0 "" [] [] False False False False

collectOpts : List CLOpt -> ParsedOpts
collectOpts = foldl step defaultParsedOpts
  where
    step : ParsedOpts -> CLOpt -> ParsedOpts
    step acc opt = case opt of
      InputFile f        => { inputFile := Just f } acc
      Engine s           => { engineName := Just s } acc
      RootPath p         => { rootPath := Just p } acc
      DebugLevel mc      => { debugLevel := mc } acc
      LetTuples          => { letTuples := True } acc
      EvalAndExit        => { testMode := True } acc
      EmitLB d           => { emitLBDir := Just d } acc
      KeepModule m       => { keepModules $= (++ [m]) } acc
      Endpoint e         => { endpoint := Just e } acc
      Threads n          => { threads := n } acc
      Profile p          => { profile := p } acc
      Hint h             => { hints $= (++ [h]) } acc
      Limit l            => { limits $= (++ [l]) } acc
      StdlibDigest       => { stdlibDigestOnly := True } acc
      Describe           => { describeOnly := True } acc
      Report             => { report := True } acc
      Dialogue           => { dialogue := True } acc
      Version            => acc
      Help               => acc

||| `-l`, else `$MASSIMULT_PATH`, else the current directory.
getRoot : ParsedOpts -> IO (Maybe String)
getRoot opts = case rootPath opts of
                  Just lib => pure $ Just lib
                  Nothing  => (Just . fromMaybe ".") <$> getEnv "MASSIMULT_PATH"

||| --emitLB <dir>: the program as one LambdaBase module (format version 2) at
||| <dir>/<main module>.lbs: a .lm file after Steps 1 to 6b, a .lbs file as loaded.
partial
emitLB : FrontOptions -> Maybe String -> Maybe FrontState -> IO ()
emitLB _ Nothing _ = pure ()
emitLB _ (Just dir) Nothing = putStrLn "emitLB: no file loaded"
emitLB opts (Just dir) (Just es) =
  case the (Either String String) (Prelude.(>>=) (lbModuleOf opts es) writeLBModule) of
    Left err => putStrLn ("emitLB: " ++ err)
    Right text => do
      _ <- system ("mkdir -p -- '" ++ fastConcat (map (\c => if c == '\'' then "'\\''" else singleton c) (unpack dir)) ++ "'")
      let name : String = maybe "main" show (mainModuleOf es)
          path : String = dir ++ "/" ++ name ++ ".lbs"
      res <- writeFile path text
      case res of
        Right () => putStrLn ("emitLB: wrote " ++ path)
        Left err => putStrLn ("emitLB: cannot write " ++ path ++ ": " ++ show err)

||| The file of any kind (.lm, .lbs): a load error or a warning is printed; an error leaves
||| the state without a program.
partial
loadInput : String -> ReplState -> IO ReplState
loadInput f state = do
  st <- processREPL (LoadFile f) state
  case feedback st of
    Just str => do
      putStrLn str
      pure ({ feedback := Nothing } st)
    Nothing => pure st

||| `--limit key=n`: one of the limits a job may ask for.
addLimit : Limits -> String -> Either String Limits
addLimit l arg =
  let (key, rest) = break (== '=') arg
      value = parseInteger {a = Integer} (substr 1 (length rest) rest)
  in case (key, value) of
       ("core-seconds", Just n) => Right ({ coreSeconds := Just n } l)
       ("wall-seconds", Just n) => Right ({ wallSeconds := Just n } l)
       ("memory-kib", Just n) => Right ({ memoryKiB := Just n } l)
       ("cells", Just n) => Right ({ cells := Just n } l)
       ("output-bytes", Just n) => Right ({ outputBytes := Just n } l)
       ("value-bytes", Just n) => Right ({ valueBytes := Just n } l)
       _ => Left ("--limit " ++ arg ++ ": not one of core-seconds, wall-seconds, memory-kib, cells, output-bytes, value-bytes with =n")

||| A batch run (`-t` with a file) failed when it ends without a result: the program did not
||| parse, type-check or compile, or its evaluation failed. Exit status 1.
batchFailed : ReplState -> Bool
batchFailed st = isNothing (condFront st >>= evalResult)

partial
processMain : Show ParseError => List CLOpt -> IO ()
processMain opts =
  let parsed = collectOpts opts
      testModeV = testMode parsed
      -- the written program keeps the calls between its functions
      emitOptions : FrontOptions = { letTuples := letTuples parsed } defaultFrontOptions
  in do
    onEndpointV <- the (IO Bool) $ case engineName parsed of
      Nothing => pure False
      Just "Lambda" => pure False
      Just "Matrima" => pure True
      Just other => usageError ("Unknown engine " ++ other ++ " (Lambda runs in this program, Matrima at an endpoint)")
    limitsV <- either usageError pure (foldlM addLimit noLimits (limits parsed))
    root <- getRoot parsed
    when (stdlibDigestOnly parsed) $ do
      digest <- stdlibDigest (rootsOf root)
      putStrLn digest
      exitWith ExitSuccess
    when (describeOnly parsed) $ do
      program <- endpointProgram (endpoint parsed)
      id <- buildId
      answer <- if isService program then describeService program else describeProgram program
      case answer of
        Left err => do
          ignore (fPutStrLn stderr err)
          exitWith (ExitFailure 1)
        Right d => do
          let (chain, fits) = chainOf ("LambdaMachine " ++ versionString) id program d
          traverse_ putStrLn chain
          exitWith (if fits then ExitSuccess else ExitFailure 1)
    let state : ReplState = { condRootPath := root
                            , debugLevel := debugLevel parsed
                            , frontOptions := { letTuples := letTuples parsed } lambdaFrontOptions
                            -- -t on a file prints the result itself; commands piped
                            -- into -t are a REPL and show it
                            , keepModules := map (\m => MkNamespace (split (== '.') m)) (keepModules parsed)
                            , onEndpoint := onEndpointV
                            , endpoint := endpoint parsed
                            , threads := threads parsed
                            , profile := profile parsed
                            , dialogue := dialogue parsed
                            , moreHints := hints parsed
                            , limits := limitsV
                            , renderResult := not (testModeV && isJust (inputFile parsed)) }
                            emptyReplState
    case inputFile parsed of
      Nothing => do
        when (not testModeV) (putStrLn welcome)
        replWithReadline state
      Just f =>
        if testModeV
          then do
            newState <- loadInput f state
            emitLB emitOptions (emitLBDir parsed) (condFront newState)
            Right ready <- withJobInput newState
              | Left err => do putStrLn err; exitWith (ExitFailure 1)
            st <- processREPL (Eval Nothing) ready
            dropJobInput ready
            case condFront st of
              Nothing => putStrLn "No compiler state found"
              Just es =>
                case evalResult es of
                  Nothing => putStrLn (fromMaybe "No result term found" (feedback st))
                  Just lmTm => do
                    clockPrint <- clockTime Duration
                    putStrLn (showDoc (prettyTm {ann = ()} 0 lmTm))
                    printMs <- timing clockPrint
                    when ((debugLevel parsed .&. 4) /= 0) $ putStrLn ("[trace] render + print: " ++ show printMs ++ " ms")
                    -- the value has gone to standard output; the report keeps out of it
                    when (report parsed) $ do
                      fflush stdout
                      maybe (pure ()) (\r => ignore (fPutStrLn stderr r)) (runReport st)
            when (batchFailed st) $ exitWith (ExitFailure 1)
          else case emitLBDir parsed of
            -- --emitLB without -t: the file is written, nothing is evaluated
            Just _ => do
              newState <- loadInput f state
              emitLB emitOptions (emitLBDir parsed) (condFront newState)
              when (isNothing (condFront newState)) $ exitWith (ExitFailure 1)
            Nothing => do
              putStrLn welcome
              newState <- loadInput f state
              replWithReadline newState

||| The program to start this client again: a compiled program's first argument is the
||| file of its code, which lies beside its starter in a directory of its own.
selfProgram : String -> String
selfProgram arg0 =
  let parts = split (== '/') arg0 in
  case reverse (forget parts) of
    (file :: dir :: rest) =>
      if isSuffixOf ".so" file && isSuffixOf "_app" dir
        then joinBy "/" (reverse rest ++ [substr 0 (minus (length dir) 4) dir])
        else arg0
    _ => arg0

partial main : IO ()
main = do args <- getArgs
          -- an endpoint's call: this client as the reference endpoint on engine Lambda
          case args of
            [self, "run", "--job", job, "--result", result] => do serveJob (selfProgram self) job result; exitWith ExitSuccess
            [self, "--serve-job", "--job", job, "--result", result] => do serveJob (selfProgram self) job result; exitWith ExitSuccess
            [_, "--job-child", "--job", job, "--result", result] => do runJobChild job result; exitWith ExitSuccess
            [_, "describe", "--result", result] => do id <- buildId
                                                      describeSelf ("LambdaMachine " ++ versionString) id result
                                                      exitWith ExitSuccess
            _ => pure ()
          Right opts <- getCmdOpts
             | Left err =>
                    do putStrLn err
                       putStrLn usage
                       exitWith (ExitFailure 2)
          continue <- quitOpts opts
          if continue
             then processMain opts
             else pure ()
