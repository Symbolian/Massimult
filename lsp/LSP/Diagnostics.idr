module LSP.Diagnostics

import Data.OneOf
import Data.String
import LSP.Configuration
import LSP.Log
import LSP.Utils
import Language.JSON
import Language.LSP.Message
import Me.Russoul.Text.Position
import Me.Russoul.Text.Range
import System.File
import System.Path
import Text.PrettyPrint.Prettyprinter
import Text.PrettyPrint.Prettyprinter.Render.Terminal


-- the range already counted as the client counts (LSP.Utils.toClientRange)
buildDiagnostic : Maybe Language.LSP.Message.Location.Range -> Doc () -> Maybe (List DiagnosticRelatedInformation) -> Diagnostic
buildDiagnostic r error related =
  MkDiagnostic
    { range = fromMaybe dummyRange r
    , severity = Just Error
    , code = Nothing
    , codeDescription = Nothing
    , source = Just "lm"
    , message = show error
    , tags = Nothing
    , relatedInformation = related
    , data_ = Nothing
    }

||| Computes a LSP `Diagnostic` from a compiler error.
|||
||| @caps The client capabilities related to diagnostics
||| @uri The URI of the source file.
||| @err The compiler error.
export
toDiagnostic : (caps : Maybe PublishDiagnosticsClientCapabilities)
            -> (uri : URI)
            -> (error : (Maybe Language.LSP.Message.Location.Range, Doc ()))
            -> IO Diagnostic
toDiagnostic caps uri (r, doc) = do
  pure $ buildDiagnostic r doc Nothing

||| A diagnostic in the main file for an error in a file it imports: the error itself is
||| published under that file, this one points at it (its related location).
export
pointerDiagnostic : Language.LSP.Message.Location.Range -> String -> Location -> String -> Diagnostic
pointerDiagnostic r msg at err = buildDiagnostic (Just r) (pretty msg) (Just [MkDiagnosticRelatedInformation at err])

