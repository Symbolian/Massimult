module LambdaMachine.Repl

import Data.Bits
import Data.IORef
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import LambdaBase.EvalError
import LambdaBase.Lang
import LambdaBase.Pretty
import LambdaBase.SExp
import LambdaMachine.Annotation
import LambdaMachine.CheckWorld
import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables
import LambdaMachine.Complete
import LambdaMachine.Help
import LambdaMachine.InferTypes
import LambdaMachine.Lang
import LambdaMachine.LoadFile
import LambdaMachine.Pretty
import LambdaMachine.ReplParser
import LambdaMachine.Report
import public LambdaMachine.ReplState
import LambdaMachine.SemanticToken
import LambdaMachine.Transform.EliminateBang
import LambdaMachine.Transform.EliminateDo
import LambdaMachine.Transform.EliminateIdiom
import LambdaMachine.Transform.EliminateIf
import LambdaMachine.Transform.EliminateUnderscore
import LambdaMachine.Transform.PreUnliterate
import LambdaMachine.Transform.Qualify
import LambdaMachine.Transform.RunMain
import LambdaMachine.Types
import Lib.Control.EitherReaderSt
import Lib.Control.EitherSt
import Lib.Control.St
import Lib.BuildId
import Lib.Directory
import Lib.Id
import Lib.Names
import Lib.Pretty
import Lib.Readline
import Lib.Timing
import Lib.Pipe
import Massimult.Cloud
import Massimult.Endpoint
import Massimult.Job
import Massimult.Pipeline
import Me.Russoul.Text.Range
import LambdaMachine.Parser
import System
import System.Clock
import System.File
import Text.PrettyPrint.Prettyprinter

%default covering

-- === Evaluation

||| Steps 15, 16 and 18 one by one, from the value in `lbTm` to the typed result: a step
||| that fails is named when the debug level is set.
readBackSteps : (debugLevel : Int) -> FrontState -> IO (Either (CompilerError, Maybe FrontState) FrontState)
readBackSteps debugLevel = back steps
  where
    traceOn : Bool
    traceOn = (debugLevel .&. 4) /= 0
    steps : List (String, FrontState -> Either CompilerError FrontState)
    steps = [ ("normalizeLambda", normalizeLambda)
            , ("toLambdaMachine", toLambdaMachine)
            , ("recoverLiterals", \s => if fromLambdaBase s then Right s else recoverLiterals s) ]
    back : List (String, FrontState -> Either CompilerError FrontState) -> FrontState
        -> IO (Either (CompilerError, Maybe FrontState) FrontState)
    back [] s = pure (Right s)
    back ((name, step) :: rest) s = do
      clockStep <- clockTime Duration
      let r = step s
      traceStep traceOn name clockStep
      case r of
        Left err => do
          when (debugLevel > 0) $ putStrLn (name ++ " failed: " ++ show err)
          pure (Left (err, Just s))
        Right s' => back rest s'

||| Compile, evaluate on engine Lambda and read the value back. With an error comes the
||| state, when the evaluation was reached.
partial
evalFront : FrontOptions -> (debugLevel : Int) -> FrontState
         -> IO (Either (CompilerError, Maybe FrontState) FrontState)
evalFront opts debugLevel es = do
  let traceOn = (debugLevel .&. 4) /= 0
  clockCompile <- clockTime Duration
  let compiled = compileForLambda opts es
  traceStep traceOn "compile" clockCompile
  case compiled of
    Left err => pure (Left (err, Nothing))
    Right es1 => do
      clockEval <- clockTime Duration
      evaluated <- evalLambda debugLevel es1
      traceStep traceOn "eval step" clockEval
      case evaluated of
        Left err => pure (Left (err, Just es1))
        Right es2 => readBackSteps debugLevel es2

||| What a job at an endpoint came to: a run (as an evaluation here ends, with its
||| report), or the endpoint's wish for the program with some modules whole.
data JobOutcome
  = Ran (Either (CompilerError, Maybe FrontState) (FrontState, String))
  | Needs (List String)

||| The program for an endpoint: a LambdaM source through steps 1 to 6b with the calls
||| between its functions kept, a LambdaBase source as loaded.
partial
forEndpoint : ReplState -> FrontState -> Either CompilerError FrontState
forEndpoint state es =
  if fromLambdaBase es then Right es
  else compileToLambdaBase ({ letTuples := (frontOptions state).letTuples } defaultFrontOptions) es

||| A run of a file at a service: the standard input is kept in a file before the job
||| leaves, and a job that is sent again (`Needs`) carries it again. Not a terminal's, and
||| not with `--dialogue`: that input goes line by line as the program asks (`evalJob`).
export
withJobInput : ReplState -> IO (Either String ReplState)
withJobInput state =
  if not (onEndpoint state) || isNothing (condFront state) then pure (Right state) else do
    program <- endpointProgram (endpoint state)
    terminal <- isTerminal 0
    if not (isService program) || terminal || dialogue state then pure (Right state) else do
      Right file <- keepInput
        | Left err => pure (Left err)
      pure (Right ({ jobInput := Just file } state))

||| The kept input goes when the run is over.
export
dropJobInput : ReplState -> IO ()
dropJobInput state = maybe (pure ()) dropInput (jobInput state)

||| Engine Matrima: the program goes to the endpoint as a job, the value comes back as a
||| LambdaBase term and is read with the types that stayed here.
partial
evalJob : ReplState -> FrontState -> IO JobOutcome
evalJob state es =
  case forEndpoint state es of
    Left err => pure (Ran (Left (err, Nothing)))
    Right es1 =>
      case (lbProgram es1, mainModuleOf es1) of
        (Just prog, Just ns) => do
          digest <- stdlibDigest (rootsOf (condRootPath state))
          program <- endpointProgram (endpoint state)
          id <- buildId
          let modul = MkLBModule ns [] (Just (0, withQualifiers ns (MkId "main"))) prog [] []
              options = MkJobOptions protocolVersion (versionString ++ (if id == "" then "" else " (" ++ id ++ ")")) digest (threads state) (profile state)
                          (hints es1 ++ moreHints state) (map show (keepModules state)) (limits state)
          terminal <- isTerminal 0
          let input : Maybe JobInput
              input = case jobInput state of
                        Just file => Just (Kept file)
                        Nothing => if terminal || dialogue state then Just Open else Nothing
          answer <- if isService program then runCloudJob program input options modul
                    else runJob program options modul
          case answer of
            Left msg => pure (Ran (Left (EngineError msg, Nothing)))
            Right (result, value) =>
              case (result.status, value) of
                (Done, Just tm) => do
                  let figures = fromMaybe (MkFigures 0.0 0.0 0.0 0 0 0 0) result.figures
                  back <- readBackSteps (debugLevel state) ({ lbTm := Just tm, lbProgramResult := Just tm } es1)
                  pure (Ran (map (\s => (s, reportJob figures)) back))
                (Done, Nothing) => pure (Ran (Left (EngineError "the endpoint sent no value", Just es1)))
                (NeedsModules, _) => pure (Needs result.needs)
                (Failed, _) =>
                  pure (Ran (Left (EvalError (maybe (OtherError "the endpoint named no error") evalOfError result.error), Just es1)))
                (Killed, _) =>
                  pure (Ran (Left (EngineError ("the endpoint ended the run: " ++ fromMaybe "no reason given" result.killed), Just es1)))
                (Refused, _) =>
                  pure (Ran (Left (EngineError ("the endpoint refused the job"
                                                ++ maybe "" (\e => ": " ++ e.name ++ maybe "" (": " ++) e.text) result.error), Nothing)))
        _ => pure (Ran (Left (LBProgramMissing, Nothing)))

handleCompileStep : (func: FrontState -> Either CompilerError FrontState) -> Bool ->
                      FrontState -> Either CompilerError FrontState
handleCompileStep func takeOrig cs = func (if takeOrig then takeOriginal cs else cs)

-- `:e term`: the term desugared and qualified against the loaded program (not the compiled one,
-- so `:e` works right after `:l`), then bound as `main` (or as `id`) in the comp module of a fresh
-- copy of that program. A term that fails to qualify is an error, never the old main run again.
manipulateProg : Maybe EvalTerm -> FrontState -> Either CompilerError FrontState
manipulateProg Nothing cs = Right (takeOriginal cs)
manipulateProg (Just evalTm) cs =
  case origProg cs of
    Nothing => Right cs
    Just orig@(MkProgram ann mainModuleName modules) =>
      case getMainModule orig of
        Nothing => Right cs
        Just mainMod =>
          let loadTm : Either CompilerError (SnocList SemanticToken, Lang.Tm)
              loadTm =
                let tm = eliminateIdiomTm (termOf evalTm) in
                let tm = St.eval (eliminateBangTm tm) mvarIds04 in
                let tm = eliminateDoTm tm in
                let tm = St.eval (eliminateUnderscoreTm tm) mvarIds05 in
                let tm = eliminateIfTm tm in
                let tm = preUnliterateTm tm Nothing in
                qualifyTm orig mainMod [] tm empty [<]
          in case loadTm of
               Left err => Left err
               Right (_, tm') =>
                 let mainId = withQualifiers mainModuleName (MkId "main")
                     bound : Id -> Decl
                     bound id = MkFunc emptyAnn Nothing Nothing (MkBind emptyAnn id [] tm')
                     comp : List Decl -> List Decl
                     comp decls = case evalTm of
                       SimpleTerm _ => filter (not . binds mainId) decls ++ [bound mainId]
                       BindingTerm id _ => decls ++ [bound id]
                     modules' = map (\mod => if mod.name == compModuleNamespace
                                               then the Module $ {decls := comp mod.decls} mod
                                               else mod) modules
                 in Right ({ transformedProg := Just (MkProgram ann mainModuleName modules') } cs)
  where
    termOf : EvalTerm -> Lang.Tm
    termOf (SimpleTerm tm) = tm
    termOf (BindingTerm _ tm) = tm
    binds : Id -> Decl -> Bool
    binds id (MkFunc _ _ _ (MkBind _ varId _ _)) = varId == id
    binds _ _ = False

-- An error in a `:e` term carries the file "interactive": no source lines to show for it.
showEvalError : CompilerError -> Maybe String -> String
showEvalError er src = case getAnnotation er of
  Just (MkAnn "interactive" _ _) => showError er Nothing
  _ => showError er src

-- `:e term`: inference, then CheckWorld over the program with the term's main (the loaded main
-- was checked at load). Before Step 1.7, so the check sees IORef, STRef and the coercions.
checkedInfer : Bool -> LambdaMachine.Lang.Program -> Either (List CompilerError) InferProgRes
checkedInfer False tp = inferProgControl tp
checkedInfer True tp = case inferProgControl tp of
  Right res => case checkWorld res.subst res.env res.symbolTypes tp of
    [] => Right res
    errs => Left errs
  failed => failed

-- An evaluation's result as Eval's feedback shows it: empty when the caller
-- prints it itself (`renderResult`).
resultText : ReplState -> Maybe LambdaMachine.Lang.Tm -> String
resultText _ Nothing = "No result term found"
resultText state (Just lmTm) =
  if state.renderResult then showDoc (prettyTm {ann = ()} 0 lmTm) else ""

||| Load a file into a fresh state. The error, if any, is also the feedback.
loadFileIntoState : FileName -> ReplState -> IO ReplState
loadFileIntoState filename state = do
  (condError, loaderResult) <- loadAny filename state.condRootPath state.keepModules
  pure $ case condError of
    Just error => { feedback := Just (show error)
                  , condFile := condSource loaderResult } state
    Nothing =>
      case loadedState state.keepModules loaderResult of
        Just es => { feedback := condWarnings loaderResult
                   , condFile := condFile loaderResult
                   , condSource := condSource loaderResult
                   , condFront := Just es } state
        Nothing => { feedback := Just "No program loaded" } state

-- One clause of `:u` for a step of the way to LambdaBase: the program after it.
partial
debugStep : String -> (FrontState -> Either CompilerError FrontState) -> Bool -> ReplState -> ReplState
debugStep label step takeOrig state =
  case condFront state of
    Nothing => { feedback := Just "No file loaded" } state
    Just es =>
      case handleCompileStep step takeOrig es of
        Left er => { feedback := Just (showError er state.condSource) } state
        Right res =>
          case res.transformedProg of
            Nothing => { feedback := Just "No file loaded" } state
            Just tp => { condFront := Just res
                       , feedback := Just (label ++ "\n" ++ showPrettyCompModule tp) } state

-- One clause of `:u` for a step of the way back.
backStep : (FrontState -> Either CompilerError FrontState) -> (FrontState -> String) -> ReplState -> ReplState
backStep step shown state =
  case condFront state of
    Nothing => { feedback := Just "No file loaded" } state
    Just es =>
      case step es of
        Left er => { feedback := Just (showError er state.condSource) } state
        Right res => { condFront := Just res, feedback := Just (shown res) } state

export partial
processREPL :
     ReplCommand
  -> ReplState
  -> IO ReplState

processREPL (Load name) state = processREPL (LoadFile (resolveLoadPath state.condFile name)) state

processREPL Reload state =
  case condFile state of
    Just fn => processREPL (LoadFile fn) state
    Nothing => pure ({ feedback := Just "No file given" } state)

processREPL (LoadFile filename) state = loadFileIntoState filename state

processREPL (Eval condEvalTm) state =
  case condFront state of
    Nothing => pure ({ feedback := Just "No file loaded" } state)
    Just cs =>
      if fromLambdaBase cs
        -- a LambdaBase source: its main, from the loaded program, without Step 18
        then case condEvalTm of
          Just _ => pure ({ feedback := Just "a LambdaBase source evaluates its main only" } state)
          Nothing => run id cs
        else case manipulateProg condEvalTm cs of
          Left er => pure ({ feedback := Just (showEvalError er state.condSource) } state)
          Right cs' =>
            case transformedProg cs' of
              Nothing => pure ({ feedback := Just "No program loaded" } state)
              Just tp =>
                case checkedInfer (isJust condEvalTm) tp of
                  Left err => pure ({ feedback := Just (unlines (map (\e => "ERROR " ++ showEvalError e state.condSource) err))
                                    } state)
                  Right res =>
                    -- Inference's renumbered comp module is put back, so that the ids of the
                    -- literals are the ones their types are kept under.
                    -- restoreFront: the state keeps the types and literals of the load: `:c`
                    -- compiles from the program as loaded, whose literal ids fit only that pair.
                    let (env', tp') = runMainProgram res.env ({modules := substituteComp res.compModule tp.modules} tp)
                        cs'' : FrontState =
                          { typeEnv := Just env',
                            literalTypes := Just res.literalTys,
                            transformedProg := Just tp'
                            } cs'
                        restoreFront : FrontState -> FrontState
                        restoreFront s = { typeEnv := typeEnv cs,
                                           literalTypes := literalTypes cs } s
                    in case condEvalTm of
                         Just (BindingTerm id _) => pure ({ condFront := Just (restoreFront cs'')
                                                          , feedback := Just ("Add binding for " ++ show id)
                                                          } state)
                         _ => run restoreFront cs''
  where
    finish : (FrontState -> FrontState) -> Either (CompilerError, Maybe FrontState) (FrontState, String) -> IO ReplState
    finish keep (Left (er, Just cs')) = pure ({ feedback := Just (showError er state.condSource ++ "\n")
                                              , condFront := Just ({ evalResult := Nothing } (keep cs')) } state)
    finish keep (Left (er, Nothing)) = pure ({ feedback := Just (showError er state.condSource) } state)
    finish keep (Right (res, report)) =
      pure ({ condFront := Just (keep res)
            , runReport := Just report
            , feedback := Just (resultText state (evalResult res) ++ "\n" ++ report) } state)

    -- The endpoint wants modules whole: main's file is loaded again with them and sent once
    -- more. An expression typed here, or a LambdaBase source, cannot be loaded anew.
    again : List String -> IO ReplState
    again mods =
      let new = filter (\m => not (elem m (map show (keepModules state)))) mods in
      case (condEvalTm, condFile state, new) of
        (Nothing, Just file, _ :: _) => do
          -- a path without a library gave the endpoint no digest: likely why it asks
          known <- holdsLibrary (rootsOf (condRootPath state))
          when (not known) $ ignore (fPutStrLn stderr (noLibrary (fromMaybe "." (condRootPath state))))
          st <- loadFileIntoState file ({ keepModules $= (++ map (\m => MkNamespace (split (== '.') m)) new) } state)
          case condFront st of
            Nothing => pure st
            Just _ => processREPL (Eval Nothing) st
        _ => pure ({ feedback := Just ("the endpoint needs these modules whole: " ++ joinBy ", " mods) } state)

    -- The evaluation on the engine of the state, from the prepared program.
    run : (FrontState -> FrontState) -> FrontState -> IO ReplState
    run keep es =
      if onEndpoint state
        then do
          outcome <- evalJob state es
          case outcome of
            Ran r => do putStr "\n"; finish keep r
            -- no line of its own for a job that did not run: the next one prints it
            Needs mods => again mods
        else do
          r <- evalFront (frontOptions state) (debugLevel state) es
          putStr "\n"
          finish keep (map (\s => (s, reportEval s)) r)

processREPL (Check term) state =
  let tve = fromMaybe primEnv (condFront state >>= typeEnv)
  in case condFront state >>= transformedProg >>= getMainModule of
        Just mainModule =>
          case infer tve term (MkInferSt nullSubst typeVarProvider [] empty empty empty empty) of
            Left err => pure ({ feedback := Just (showError err state.condSource)} state)
            Right (MkInferSt subst _ _ _ _ _ _, ty) => pure ({ feedback := Just (show (closeOver (subst, ty)))} state)
        Nothing => pure ({ feedback := Just "No compiler state available"} state)

-- Original program
processREPL (Display "o") state =
  case condFront state of
    Just es =>
      case origProg es of
        Just p => pure ({ feedback := Just (showPretty p)} state)
        Nothing => pure ({ feedback := Just "No original programm"} state)
    Nothing =>  pure ({ feedback := Just "No file loaded"} state)

-- Lambda base program
processREPL (Display "b") state =
  case condFront state of
    Just es => pure ({ feedback := Just (case lbProgram es of
                                           Just prog => showLBProgram prog
                                           Nothing => "No lambda base program available")} state)
    Nothing =>  pure ({ feedback := Just "No file loaded"} state)

-- The value of the lambda base program
processREPL (Display "br") state =
  case condFront state of
    Just es => pure ({ feedback := Just (case lbProgramResult es of
                                           Just tm => showPretty tm
                                           Nothing => "No lambda base program result available")} state)
    Nothing =>  pure ({ feedback := Just "No file loaded"} state)

-- Transformed program
processREPL (Display "p") state =
  case condFront state of
    Just es =>
      case transformedProg es of
        Just p => pure ({ feedback := Just (showPretty p)} state)
        Nothing => pure ({ feedback := Just "No transformed program"} state)
    Nothing =>  pure ({ feedback := Just "No file loaded"} state)

-- Result
processREPL (Display "r") state =
  case condFront state of
    Just es => pure ({ feedback := Just (case evalResult es of
                                           Just er => showPretty er
                                           Nothing => "No result available")
                     } state)
    Nothing =>  pure ({ feedback := Just "No file loaded"} state)

-- Types
processREPL (Display "t") state =
  case condFront state of
    Just es => case typeEnv es of
                Just es' => pure ({ feedback := Just (prettyPrintTypeEnv es')} state)
                Nothing => pure ({ feedback := Just "No type environment available"} state)
    Nothing  => pure ({ feedback := Just "No file loaded"} state)

processREPL (Display x) state = pure ({ feedback := Just ("Unknown display option " ++ x)} state)

-- A change of the engine starts from the file again.
processREPL (Engine en) state = do
  let state' : ReplState = case en of
        Nothing        => { feedback := Just (if onEndpoint state then "Matrima" else "Lambda") } state
        Just "Lambda"  => { condFront := Nothing, onEndpoint := False } state
        Just "Matrima" => { condFront := Nothing, onEndpoint := True } state
        Just e         => { feedback := Just "Unknown engine: \{e}" } state
  case condFile state' of
    Just fn => do
      state'' <- processREPL (LoadFile fn) state'
      pure $ { feedback := feedback state' } state''
    Nothing => pure state'

processREPL Compile state =
  case condFront state of
    Nothing => pure ({ feedback := Just "No file loaded"} state)
    Just es =>
      let compiled = if onEndpoint state
                       then Prelude.(>>=) (forEndpoint state (takeOriginal es)) toLambdaBase
                       else compileForLambda (frontOptions state) (takeOriginal es)
      in case compiled of
        Left er => pure ({ feedback := Just (showError er state.condSource)} state)
        Right res => pure ({ condFront := Just res
                           , feedback := Just (reportCompile (if onEndpoint state then "Matrima" else "Lambda") res)} state)

processREPL (Debug "unliterate") state = pure (debugStep "unliterate" unliterate True state)
processREPL (Debug "removepatterns") state = pure (debugStep "removePattern" removePatterns False state)
processREPL (Debug "removeunused") state = pure (debugStep "removeUnused" removeUnused False state)
processREPL (Debug "setconstructorindexes") state =
  pure (debugStep "setConstructorIndexes" setConstructorIndexes False state)
processREPL (Debug "removerecursion") state =
  pure (debugStep "removeRecursion" (removeRecursion (frontOptions state).recursion) False state)
processREPL (Debug "removeletexprs") state =
  pure (debugStep "removeLetExprs" (removeLetExprs (frontOptions state).letTuples) False state)

-- toLambdaBase
processREPL (Debug "tolambdabase") state =
  pure (backStep toLambdaBase (\res => "toLambdaBase\n" ++ maybe "No LB term found" showPretty (lbTm res)) state)

-- eval
processREPL (Debug "eval") state =
  case condFront state of
    Nothing => pure ({ feedback := Just "No file loaded"} state)
    Just es => if onEndpoint state then pure ({ feedback := Just "eval is a step of engine Lambda; :e runs the program at the endpoint" } state) else do
      res <- evalLambda (debugLevel state) es
      case res of
        Left er => pure ({ feedback := Just (showError er state.condSource) } state)
        Right res => pure ({ condFront := Just res
                           , feedback := Just ("Received result\n" ++ reportEval res) } state)

processREPL (Debug "normalizelambda") state =
  pure (backStep normalizeLambda (\res => maybe "No LB term found" showPretty (lbTm res)) state)
processREPL (Debug "tolambdamachine") state =
  pure (backStep toLambdaMachine (\res => maybe "No result term found" (const "OK") (evalResult res)) state)
processREPL (Debug "recoverliterals") state =
  pure (backStep recoverLiterals
          (\res => maybe "No result term found" (\lmTm => show (prettyTm {ann = ()} 0 lmTm)) (evalResult res)) state)

processREPL (Debug x) state = pure ({ feedback := Just ("Unknown debug command " ++ x)} state)

processREPL (Setup (DebugLevel Nothing)) state =
  pure ({ feedback := Just ("Debug level " ++ show (debugLevel state)) } state)
processREPL (Setup (DebugLevel (Just i))) state =
  pure ({ debugLevel := fromInteger i,
          feedback := Just ("Debug level set to " ++ show i)
        } state)
processREPL (Setup (Threads Nothing)) state =
  pure ({ feedback := Just ("Worker thread count " ++ show (threads state)) } state)
processREPL (Setup (Threads (Just i))) state =
  pure ({ threads := i, feedback := Just ("Worker thread count set to " ++ show i) } state)
processREPL (Setup (Cells Nothing)) state =
  pure ({ feedback := Just ("Max cells " ++ maybe "left to the endpoint" show (cells (limits state))) } state)
processREPL (Setup (Cells (Just i))) state =
  pure ({ limits->cells := Just i, feedback := Just ("Max cells set to " ++ show i) } state)
processREPL (Setup (Profile Nothing)) state =
  pure ({ feedback := Just ("Profile " ++ (if profile state == "" then "the endpoint's default" else profile state)) } state)
processREPL (Setup (Profile (Just p))) state =
  pure ({ profile := p, feedback := Just ("Profile set to " ++ p) } state)
processREPL (Setup (Endpoint Nothing)) state = do
  program <- endpointProgram (endpoint state)
  pure ({ feedback := Just ("Endpoint " ++ program) } state)
processREPL (Setup (Endpoint (Just e))) state =
  pure ({ endpoint := Just e, feedback := Just ("Endpoint set to " ++ e) } state)

processREPL (Help Nothing) state = pure ({ feedback := Just helpText} state)
processREPL (Help (Just str)) state = pure ({ feedback := Just (showHelp str)} state)

processREPL Quit state = pure ({ feedback := Just "Bye for now!", quit := True } state)

export partial
repl :
     Show ParseError
  => IORef ReplState
  -> ReplState
  -> IO ()
repl ref replState = do
  -- the Tab completer reads the state of the line being edited
  writeIORef ref replState
  let prompt = case condFile replState of
                  Nothing => "LambdaMachine> "
                  Just n  => nameFromPath n ++ "> "
  tty <- stdinIsTerminal
  -- On a TTY use readline for history and Tab completion.
  -- On a pipe/file, fall back to plain getLine. Returning Nothing on EOF
  -- (empty string + fEOF) ensures we don't loop on exhausted input;
  -- we only check after an empty read so that the last real command
  -- (e.g. :q) is still processed before we see EOF.
  mInp : Maybe String <- if tty
            then readline prompt
            else do putStr prompt; s <- getLine; eof <- fEOF stdin; pure (if eof && null s then Nothing else Just s)
  case mInp of
    Nothing  => pure ()
    Just inp =>
      -- `:complete <text>`: what Tab would offer for the text's last word (a testing aid)
      if isPrefixOf ":complete " inp
        then do
          cs <- completeLine replState (substr 10 (length inp) inp)
          putStrLn (unwords cs)
          repl ref replState
        else do
          when (tty && not (null inp)) $ addHistory inp
          case replLine inp of
            Left err => Prelude.do
              printLn err
              repl ref replState
            Right cmd => Prelude.do
              newState <- processREPL cmd replState
                          >>=
                          (\ns => case feedback ns of
                              Just str => do  putStrLn str
                                              pure ({feedback := Nothing} ns)
                              Nothing  => pure ns)
              if quit newState /= True
                then repl ref newState
                else pure ()

export partial
replWithReadline :
     Show ParseError
  => ReplState
  -> IO ()
replWithReadline replState = do
  ref <- newIORef replState
  -- registered once: the FFI locks every callback (the ref carries the state)
  setCompleter (\l, w => readIORef ref >>= \st => LambdaMachine.Complete.complete st l w)
  home <- getEnv "HOME"
  let histFile = fromMaybe "." home ++ "/.lm_history"
  stifleHistory 100
  loadHistory histFile
  repl ref replState
  saveHistory histFile
