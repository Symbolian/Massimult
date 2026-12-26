module LSP.Response

import Data.List1
import Data.OneOf
import Data.String
import System.File
import Text.PrettyPrint.Prettyprinter

import Me.Russoul.Text.Range
import Me.Russoul.Text.Position


import Language.JSON
import Language.LSP.Message
import Language.LSP.Severity
import Language.LSP.Utils
import LSP.Configuration
import LSP.Diagnostics
import LSP.Log
import LSP.Utils
import LSP.Ref


||| Header for messages on-the-wire.
||| By specification only Content-Length is mandatory.
header : Int -> String
header l = "Content-Length: " ++ show l ++ "\r\n\r\n"

||| Response message for method not found or not implemented yet.
export
methodNotFound : ResponseError
methodNotFound = MkResponseError MethodNotFound "Method not implemented yet" JNull

||| Response message for error while parsing a new message received.
export
parseError : ResponseError
parseError = MkResponseError ParseError "Parse error" JNull

||| Response message for internal server errors.
export
internalError : String -> ResponseError
internalError msg = MkResponseError InternalError msg JNull

||| Response message for invalid requests.
export
invalidRequest : String -> ResponseError
invalidRequest msg = MkResponseError InvalidRequest msg JNull

||| Response message for invalid parameters to an otherwise valid method.
export
invalidParams : String -> ResponseError
invalidParams msg = MkResponseError InvalidParams msg JNull

||| Response message for messages received before initialization.
export
serverNotInitialized : ResponseError
serverNotInitialized = MkResponseError ServerNotInitialized "" JNull

writeResponse : Ref LSPConf LSPConfiguration
             => JSON
             -> IO ()
writeResponse msg = do
  let body = stringify msg
  let header = header (cast $ length body)
  outputHandle <- gets LSPConf outputHandle
  Right () <- fPutStr outputHandle (header ++ body)
    | Left err => log Error "Can't write response in writeResponse, reason: \{show err}"
  fflush outputHandle

||| Sends a new notification from the server to the client.
export
sendNotificationMessage : Ref LSPConf LSPConfiguration
                       => (method : Method Server Notification)
                       -> (params : MessageParams method)
                       -> IO ()
sendNotificationMessage method params = do
  let msg = toJSON $ MkNotificationMessage method params
  writeResponse msg
  logI "Sent notification message for method \{stringify $ toJSON method}"
  logD "Notification sent: \{stringify msg}"

||| Sends a request from the server to the client ignoring the result
||| TODO when client sends response we fail to parse it
export
sendRequestMessage_ : Ref LSPConf LSPConfiguration
                   => (method : Method Server Request)
                   -> (params : MessageParams method)
                   -> IO ()
sendRequestMessage_ method params = do
  requestId <- gets LSPConf nextRequestId
  let msg = toJSON $ MkRequestMessage (make $ cast {to = Int} requestId) method params
  update LSPConf {nextRequestId := requestId + 1}
  writeResponse (toJSON msg)
  logI "Sent request message for method \{stringify $ toJSON method}"
  logD "Request sent: \{stringify msg}"

||| Sends a response message to a request received from the client.
export
sendResponseMessage : Ref LSPConf LSPConfiguration
                   => (method : Method Client Request)
                   -> ResponseMessage method
                   -> IO ()
sendResponseMessage method resp = do
  let msg = toJSON resp
  writeResponse msg
  logI "Sent response message for method \{stringify $ toJSON method}"
  logD "Response sent: \{stringify msg}"

||| Sends an error response to an unknown method.
export
sendUnknownResponseMessage : Ref LSPConf LSPConfiguration => ResponseError -> IO ()
sendUnknownResponseMessage err = do
  -- The method type Initialize is irrelevant since the message is unknown, can use any method, the message would be the same.
  writeResponse (toJSON {a = ResponseMessage Initialize} (Failure (make MkNull) err))
  logI "Sent response to unknown method"

||| Publishes diagnostics already built (an empty list clears the file's).
export
sendDiagnosticList : Ref LSPConf LSPConfiguration
                  => (uri : DocumentURI) -> (version : Maybe Int) -> List Diagnostic -> IO ()
sendDiagnosticList uri version diagnostics = Prelude.do
  let params = MkPublishDiagnosticsParams uri version diagnostics
  logI "Sending diagnostic message for \{show uri}"
  sendNotificationMessage TextDocumentPublishDiagnostics params

