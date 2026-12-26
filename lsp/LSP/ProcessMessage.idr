module LSP.ProcessMessage

import Data.List
import Data.List1
import Data.Maybe
import Data.OneOf
import Data.SnocList
import Data.SortedMap
import Data.SortedSet
import Data.String
import LSP.Capabilities
import LSP.Configuration
import LSP.Diagnostics
import LSP.Log
import LSP.Ref
import LSP.Response
import LSP.SemanticTokens
import LSP.Utils
import LambdaMachine.LoadFile
import LambdaMachine.SemanticToken
import LambdaMachine.Annotation
import Language.JSON
import Language.LSP.Message
import Language.LSP.Utils
import Language.LSP.VirtualDocument
import Lib.Directory
import Me.Russoul.Text.Range
import System
import System.Clock
import System.Directory
import System.File
import System.File.ReadWrite
import System.Path
import Text.PrettyPrint.Prettyprinter
import Lib.Id
import Lib.Pretty
import Lib.Directory
import LambdaMachine.Lang
import LambdaMachine.Types
import LambdaMachine.Pretty
import Me.Russoul.Text.Position

isError : Ref LSPConf LSPConfiguration => DocumentURI -> IO Bool
isError uri = gets LSPConf (contains uri . errorFiles)

-- The open documents as the loader's overlay, by path: an import that is open is read unsaved too.
overlay : Ref LSPConf LSPConfiguration => IO (SortedMap String String)
overlay = do
  docs <- gets LSPConf documents
  pure (fromList (map (\(uri, (_, text)) => (uri.path, text)) (SortedMap.toList docs)))

-- The lines a position in this file is counted in: its open document's, else the file's.
sourceLines : Ref LSPConf LSPConfiguration => String -> IO (List String)
sourceLines path = do
  docs <- gets LSPConf documents
  case find (\(uri, _) => uri.path == path) (SortedMap.toList docs) of
    Just (_, (_, text)) => pure (lines text)
    Nothing => either (const []) lines <$> readFile path

-- The URI the editor knows a file by: an open document's, else a file URI made from the path.
uriOfPath : Ref LSPConf LSPConfiguration => String -> IO (Maybe URI)
uriOfPath path = do
  docs <- gets LSPConf documents
  case find (\(uri, _) => uri.path == path) (SortedMap.toList docs) of
    Just (uri, _) => pure (Just uri)
    Nothing => pure (fromJSON (JString ("file://" ++ path)))

-- The line of the main file importing the file at `path` (`import A.B` for .../A/B.lm); the
-- first line for a file imported by an import.
importLine : List String -> String -> Int
importLine ls path = go 0 ls
  where
    imports : String -> Bool
    imports l = case words l of
      ["import", m] => isSuffixOf ("/" ++ pack (map (\c => if c == '.' then '/' else c) (unpack m)) ++ ".lm") path
      _ => False

    go : Int -> List String -> Int
    go _ [] = 0
    go i (l :: rest) = if imports l then i else go (i + 1) rest

-- Publishes one load's diagnostics file by file, and clears those the main file's previous
-- load left on files this one reports nothing for (an import's error, since mended).
publishLoad : Ref LSPConf LSPConfiguration => URI -> List (URI, Maybe Int, List Diagnostic) -> IO ()
publishLoad main items = do
  before <- gets LSPConf (fromMaybe [] . lookup main . diagnosed)
  traverse_ (\(u, v, ds) => sendDiagnosticList u v ds) items
  let reported = map (\(u, _, _) => u) items
  traverse_ (\u => sendDiagnosticList u Nothing []) (filter (\u => not (elem u reported)) before)
  update LSPConf { diagnosed $= insert main [u | (u, _, ds) <- items, not (null ds)] }

loadURI : Ref LSPConf LSPConfiguration
       => InitializeParams
       -> URI
       -> Maybe Int
       -> IO (Either String ())
loadURI conf uri version = Prelude.do
  logI "Loading file \{show uri}"
  gen <- gets LSPConf generation
  update LSPConf ({openFile := Just (uri, gen)})
  let fpath = uri.path
  let caps = (publishDiagnostics <=< textDocument) . capabilities $ conf
  workspace <- gets LSPConf workspaceFolder
  enc <- gets LSPConf semanticTokenOffsetEncoding
  docs <- overlay
  -- the roots: the workspace, then those of $MASSIMULT_PATH (a library kept elsewhere)
  more <- getEnv "MASSIMULT_PATH"
  let roots = workspace ++ maybe "" (\p => cast rootSep ++ p) more
  (Nothing, res) <- loadAndTypecheckOverlay docs fpath (Just roots) []
    | (Just err, res) => do
       logE (show err)
       -- the error goes to its own file, counted in that file's lines; an import's error leaves
       -- the main file a pointer to it at the import
       let errFile = maybe fpath (.file) (mbAnnotation err)
       ls <- sourceLines errFile
       let range = mbAnnotation err <&> (toClientRange enc ls . toRange)
       diag <- toDiagnostic caps uri (range, pretty $ show err)
       target <- if errFile == fpath then pure Nothing else uriOfPath errFile
       case target of
         Nothing => publishLoad uri [(uri, version, [diag])]
         Just t => do
           mainLines <- sourceLines fpath
           let l = importLine mainLines errFile
               at = MkRange (MkPosition l 0) (MkPosition l (utf16Col (lineAt mainLines l) (cast (length (lineAt mainLines l)))))
               pointer = pointerDiagnostic at ("the imported " ++ errFile ++ " does not check")
                                          (MkLocation t (fromMaybe dummyRange range)) (show err)
           tv <- gets LSPConf (map fst . lookup t . documents)
           publishLoad uri [(t, tv, [diag]), (uri, version, [pointer])]
       update LSPConf {errorFiles $= insert uri, symbolTypes := Nothing, subst := Nothing}
       pure $ Left (show err)
  logI "File type checked successfully"
  case (res.condSemanticTokens, res.condSource, res.condSymbolTypes, res.condSubst) of
    (Just toks, Just src, Just symbolTypes, Just subst) => do
      update LSPConf {
            semanticTokens := Just (src, toks)
          , symbolTypes := Just symbolTypes
          , subst := Just subst
      }
    _ => pure ()
  publishLoad uri [(uri, version, [])]
  pure $ Right ()

-- Loads the document unless it is the one loaded since the last edit of any open document.
loadIfNeeded : Ref LSPConf LSPConfiguration
            => InitializeParams -> URI -> IO (Either String ())
loadIfNeeded conf uri = do
  version <- gets LSPConf (map fst . lookup uri . documents)
  gen <- gets LSPConf generation
  loaded <- gets LSPConf openFile
  if loaded == Just (uri, gen)
     then pure $ Right ()
     else loadURI conf uri version

-- An open document changed: every analysis may differ now, an error mark too (an import's).
edited : Ref LSPConf LSPConfiguration => IO ()
edited = update LSPConf { generation $= (+ 1), errorFiles := empty }

withURI : Ref LSPConf LSPConfiguration
       => InitializeParams
       -> URI
       -> IO (Either ResponseError a)
       -> IO (Either ResponseError a)
       -> IO (Either ResponseError a)
withURI conf uri err k = do
  False <- isError uri
    | _ => logW "Trying to load \{show uri} which has errors" >> err
  case !(loadIfNeeded conf uri) of
       Right () => k
       Left err => do
         logE "Error while loading \{show uri}: \{show err}"
         pure $ Left (MkResponseError (Custom 3) err JNull)

||| Guard for requests that requires a successful initialization before being allowed.
whenInitializedRequest : Ref LSPConf LSPConfiguration => (InitializeParams -> IO (Either ResponseError a)) -> IO (Either ResponseError a)
whenInitializedRequest k =
  case !(gets LSPConf initialized) of
       Just conf => k conf
       Nothing => do logE "Cannot process requests before initalization"
                     pure $ Left $ serverNotInitialized

||| Guard for requests that cannot be sent after the shutdown protocol.
whenNotShutdownRequest : Ref LSPConf LSPConfiguration => IO (Either ResponseError a) -> IO (Either ResponseError a)
whenNotShutdownRequest k =
  if !(gets LSPConf isShutdown)
     then do logE "Cannot process requests after shutdown"
             pure $ Left $ invalidRequest "Server has been shutdown"
     else k

||| whenInitializedRequest + whenNotShutdownRequest
whenActiveRequest : Ref LSPConf LSPConfiguration => (InitializeParams -> IO (Either ResponseError a)) -> IO (Either ResponseError a)
whenActiveRequest = whenNotShutdownRequest . whenInitializedRequest

||| Guard for notifications that requires a successful initialization before being allowed.
whenInitializedNotification : Ref LSPConf LSPConfiguration => (InitializeParams -> IO ()) -> IO ()
whenInitializedNotification k =
  case !(gets LSPConf initialized) of
       Just conf => k conf
       Nothing => do logE "Cannot process notification before initialization"
                     sendUnknownResponseMessage $ serverNotInitialized

||| Guard for notifications that cannot be sent after the shutdown protocol.
whenNotShutdownNotification : Ref LSPConf LSPConfiguration => IO () -> IO ()
whenNotShutdownNotification k =
  if !(gets LSPConf isShutdown)
     then do logE "Cannot process notifications after shutdown"
             sendUnknownResponseMessage $ invalidRequest "Server has been shutdown"
     else k

||| whenInitializedNotification + whenNotShutdownNotification
whenActiveNotification : Ref LSPConf LSPConfiguration => (InitializeParams -> IO ()) -> IO ()
whenActiveNotification = whenNotShutdownNotification . whenInitializedNotification

processSettings : Ref LSPConf LSPConfiguration => JSON -> IO ()
processSettings (JObject xs) = do
  case lookup "logFile" xs of
       Just (JString fname) => changeLogFile fname
       Just _ => logE "Incorrect type for log file location, expected string"
       Nothing => pure ()
  case lookup "workspace" xs of
      Just (JString path) => do
        update LSPConf ({ workspaceFolder := path})
        logI "Workspace path set to \{path}"
      _ => pure ()
processSettings _ = logE "Incorrect type for options"


export
handleRequest :
       Ref LSPConf LSPConfiguration
    => (method : Method Client Request)
    -> (params : MessageParams method)
    -> IO (Either ResponseError (ResponseResult method))

handleRequest Initialize params = Prelude.do
  logI "Received initialization request"

  whenJust params.initializationOptions processSettings

  update LSPConf ({initialized := Just params})
  logI "Server initialized and configured"
  pure $ pure $ MkInitializeResult serverCapabilities (Just serverInfo)

handleRequest Shutdown params = do
  logI "Received shutdown request"
  -- In a future multithreaded model, we must guarantee that all pending request are still executed.
  update LSPConf ({isShutdown := True})
  logI "Server ready to be shutdown"
  pure $ pure $ (the (Maybe Null) Nothing)

handleRequest TextDocumentHover params = whenActiveRequest $ \conf => do
  let
    inner : (FileName, Me.Russoul.Text.Range.Range, a)
         -> (FileName, Me.Russoul.Text.Range.Range, a)
         -> (FileName, Me.Russoul.Text.Range.Range, a)
    inner lhs@(_, MkRange p0 p1, _) rhs@(_, MkRange q0 q1, _) =
      if (p0 <= q0 && q0 <= p1) && (p0 <= q1 && q1 <= p1)
        then rhs
        else lhs

    innermost : List (FileName, Me.Russoul.Text.Range.Range, a) -> Maybe (FileName, Me.Russoul.Text.Range.Range, a)
    innermost [] = Nothing
    innermost (x :: xs) = Just $ foldl inner x xs

  logI "Received hover request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri
    (pure $ Left (MkResponseError RequestCancelled "Document Errors" JNull)) $ do
      enc <- gets LSPConf semanticTokenOffsetEncoding
      ls <- sourceLines params.textDocument.uri.path
      let p = fromClient enc ls params.position
      Just symbolTypes <- gets LSPConf symbolTypes
        | _ => pure $ Left $ MkResponseError RequestCancelled "Document Errors" JNull
      Just subst <- gets LSPConf subst
        | _ => pure $ Left $ MkResponseError RequestCancelled "Document Errors" JNull
      let file = params.textDocument.uri.path
      let Just (_, _, ty) = innermost $ filter
              (\(filename, MkRange p0 p1, _) => filename == params.textDocument.uri.path && p0 <= p && p <= p1)
              symbolTypes
        | _ => do
          let markupContent = MkMarkupContent PlainText "Can't find a typed symbol at that location"
          let hover = MkHover (make markupContent) Nothing
          pure $ pure (make hover)
      let ty = applySubstTy subst ty
      let line = showPretty ty
      let markupContent = MkMarkupContent PlainText line
      let hover = MkHover (make markupContent) Nothing
      pure $ pure (make hover)

handleRequest TextDocumentDefinition params = whenActiveRequest $ \conf => do
  logW "Received an unsupported definition request"
  pure $ pure $ make MkNull

handleRequest TextDocumentCodeAction params = whenActiveRequest $ \conf => do
  logW "Received an unsupported code-action request"
  pure $ pure $ make MkNull

handleRequest TextDocumentSignatureHelp params = whenActiveRequest $ \conf => do
  logW "Received an unsupported signature-help request"
  pure $ pure $ make MkNull

handleRequest TextDocumentDocumentSymbol params = whenActiveRequest $ \conf => do
  logW "Received an unsupported document-symbol request"
  pure $ pure $ make MkNull

handleRequest TextDocumentCodeLens params = whenActiveRequest $ \conf => do
  -- TODO: still unimplemented, but send empty message to avoid errors
  -- in clients since it's a common request
  logW "Received an unsupported codeLens request"
  pure $ pure $ make MkNull

handleRequest TextDocumentCompletion params = whenActiveRequest $ \conf => do
  -- TODO: still unimplemented, but send empty message to avoid errors
  -- in clients since it's a common request
  logW "Received an unsupported completion request"
  pure $ pure $ make MkNull

handleRequest TextDocumentDocumentLink params = whenActiveRequest $ \conf => do
  -- TODO: still unimplemented, but send empty message to avoid errors
  -- in clients since it's a common request
  logW "Received an unsupported documentLink request"
  pure $ pure $ make MkNull

handleRequest TextDocumentSemanticTokensFull params = whenActiveRequest $ \conf => do
    withURI conf params.textDocument.uri
      (pure $ Left (MkResponseError RequestCancelled "Document Errors" JNull)) $ do
      let fname = params.textDocument.uri.path
      tokss <- gets LSPConf semanticTokens
      workspace <- gets LSPConf workspaceFolder
      let Just (source, toks) = tokss
        | _ => pure $ pure $ make MkNull
      let toks = filter (\tok => (workspace </> tok.file) == fname) toks
      encodedToks <- getSemanticTokens source toks
      pure $ pure $ (make $ encodedToks)
handleRequest method params = whenActiveRequest $ \conf => do
    logW "Received a not supported \{show (toJSON method)} request"
    pure $ Left methodNotFound

export
handleNotification :
       Ref LSPConf LSPConfiguration
    => (method : Method Client Notification)
    -> (params : MessageParams method)
    -> IO ()

handleNotification Exit params = do
  logI "Received exit notification"
  status <- if !(gets LSPConf isShutdown)
               then logI "Quitting the server..." >> pure ExitSuccess
               else logC "Quitting the server without a proper shutdown" >> pure (ExitFailure 1)
  exitWith status

handleNotification TextDocumentDidOpen params = whenActiveNotification $ \conf => do
  let doc = params.textDocument
  logI "Received didOpen notification for \{show doc.uri}"
  update LSPConf { documents $= insert doc.uri (doc.version, doc.text) }
  edited
  ignore $ loadURI conf doc.uri (Just doc.version)

handleNotification TextDocumentDidSave params = whenActiveNotification $ \conf => do
  let uri = params.textDocument.uri
  logI "Received didSave notification for \{show uri}"
  -- the saved text when the client sends it (the save options ask for it)
  whenJust params.text $ \t =>
    update LSPConf { documents $= \ds => insert uri (maybe 0 fst (lookup uri ds), t) ds }
  edited
  ignore $ loadURI conf uri !(gets LSPConf (map fst . lookup uri . documents))
  when (fromMaybe False $ conf.capabilities.workspace >>= semanticTokens >>= refreshSupport) $ do
    logI "Sending semantic tokens for \{show uri}"
    sendRequestMessage_ WorkspaceSemanticTokensRefresh Nothing

-- The document takes the edit; the next request analyses the new version, unsaved.
handleNotification TextDocumentDidChange params = whenActiveNotification $ \conf => do
  let uri = params.textDocument.uri
  logI "Received didChange notification for \{show uri}"
  Just (_, old) <- gets LSPConf (lookup uri . documents)
    | Nothing => logW "didChange for \{show uri}, which is not open"
  case changeVirtualContent params.contentChanges old of
    Left err => logE "Cannot apply the change to \{show uri}: \{err}"
    Right new => do
      update LSPConf { documents $= insert uri (params.textDocument.version, new) }
      edited

handleNotification TextDocumentDidClose params = whenActiveNotification $ \conf => do
  let uri = params.textDocument.uri
  logI "Received didClose notification for \{show uri}"
  -- the file is read from disk again, by whatever imports it
  update LSPConf { documents $= delete uri }
  edited
  logI "File \{show uri} closed"

handleNotification method params = whenActiveNotification $ \conf =>
  logW "Received unhandled notification for method \{stringify $ toJSON method}"

