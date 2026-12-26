module LSP.Configuration

import Data.SortedMap
import Data.SortedSet
import LambdaMachine.Lang
import LambdaMachine.Types
import LambdaMachine.SemanticToken
import Language.LSP.Message.CodeAction
import Language.LSP.Message.Hover
import Language.LSP.Message.Initialize
import Language.LSP.Message.Location
import Language.LSP.Message.URI
import Lib.Id
import Lib.Directory
import System.File
import Me.Russoul.Text.Range


||| Label for the configuration reference.
public export
data LSPConf : Type where

public export
data SemanticTokenOffsetEncoding : Type where
  Codepoint : SemanticTokenOffsetEncoding
  UTF16 : SemanticTokenOffsetEncoding

||| Type for the LSP server configuration.
public export
record LSPConfiguration where
  constructor MkLSPConfiguration
  ||| File handle where to read LSP messages.
  inputHandle : File
  ||| File handle where to output LSP messages.
  outputHandle : File
  ||| File handle where to put log messages.
  logHandle : File
  ||| If the initialization protocol has succeded, it contains the client configuration.
  ||| @see https://microsoft.github.io/language-server-protocol/specifications/specification-3-16/#initialize
  initialized : Maybe InitializeParams
  ||| True if the client has completed the shutdown protocol.
  ||| @see https://microsoft.github.io/language-server-protocol/specifications/specification-3-16/#shutdown
  isShutdown : Bool
  ||| The currently loaded file, if any, and the generation it was loaded at.
  openFile : Maybe (DocumentURI, Int)
  ||| Counts the edits of the open documents: a load stays current while none changed, since
  ||| a file's analysis reads every open import.
  generation : Int
  ||| The open documents, version and text, saved or not: the loader reads them before the disk.
  documents : SortedMap DocumentURI (Int, String)
  ||| Files with errors
  errorFiles : SortedSet DocumentURI
  ||| Per loaded file, the files its last load left diagnostics on (itself, an import): its
  ||| next load clears those it no longer reports.
  diagnosed : SortedMap DocumentURI (List DocumentURI)
  ||| File source and semantic tokens of the loaded file.
  semanticTokens : Maybe (String, SnocList SemanticToken)
  symbolTypes : Maybe (List (FileName, Me.Russoul.Text.Range.Range, Ty))
  ||| Substitution map after checking the whole program
  subst : Maybe Subst
  ||| next id for requests to the server
  nextRequestId : Nat
  semanticTokenOffsetEncoding : SemanticTokenOffsetEncoding
  ||| Workspace of LambdaM
  workspaceFolder : String

||| Server default configuration. Uses standard input and standard output for input/output.
export
defaultConfig : String -> LSPConfiguration
defaultConfig workspaceFolder =
  MkLSPConfiguration
    { inputHandle                 = stdin
    , outputHandle                = stdout
    , logHandle                   = stderr
    , initialized                 = Nothing
    , isShutdown                  = False
    , openFile                    = Nothing
    , documents                   = empty
    , errorFiles                  = empty
    , diagnosed                   = empty
    , generation                  = 0
    , semanticTokens              = Nothing
    , nextRequestId               = 0
    , semanticTokenOffsetEncoding = UTF16
    , workspaceFolder             = workspaceFolder
    , symbolTypes                 = Nothing
    , subst                       = Nothing
    }

