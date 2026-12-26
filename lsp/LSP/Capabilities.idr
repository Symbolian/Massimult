module LSP.Capabilities

import Language.JSON
import Language.LSP.Message

import LambdaMachine.SemanticToken

-- whole texts: the server keeps every open document and analyses it unsaved
syncOptions : TextDocumentSyncOptions
syncOptions = MkTextDocumentSyncOptions
  { openClose = Just True
  , change = Just Full
  , willSave = Nothing
  , willSaveWaitUntil = Nothing
  , save = Just (make (MkSaveOptions (Just True)))
  }

decor : List SemanticTag
decor = [Local, Function, Constructor, TypeVar, TypeConstructor, Namespace, Hole, Keyword, Comment]

encodeDecorAsString : SemanticTag -> String
encodeDecorAsString Local           = "local"
encodeDecorAsString Function        = "function"
encodeDecorAsString Constructor     = "constructor"
encodeDecorAsString TypeVar         = "typevar"
encodeDecorAsString TypeConstructor = "typeconstructor"
encodeDecorAsString Namespace       = "namespace"
encodeDecorAsString Hole            = "hole"
encodeDecorAsString Keyword         = "keyword"
encodeDecorAsString Comment         = "comment"

||| Convert Decoration to legend index
export
encodeDecorAsNum : SemanticTag -> Int
encodeDecorAsNum Local           = 0
encodeDecorAsNum Function        = 1
encodeDecorAsNum Constructor     = 2
encodeDecorAsNum TypeVar         = 3
encodeDecorAsNum TypeConstructor = 4
encodeDecorAsNum Namespace       = 5
encodeDecorAsNum Hole            = 6
encodeDecorAsNum Keyword         = 7
encodeDecorAsNum Comment         = 8

semanticTokensLegend : SemanticTokensLegend
semanticTokensLegend = MkSemanticTokensLegend
  (map encodeDecorAsString decor)
  []

semanticTokensOptions : SemanticTokensOptions
semanticTokensOptions = MkSemanticTokensOptions
  semanticTokensLegend
  (Just (make False))
  (Just (make True))


||| Default server capabilities to be sent to clients during the initialization protocol: the
||| implemented ones only, document sync, hover and semantic tokens (diagnostics are pushed).
export
serverCapabilities : ServerCapabilities
serverCapabilities =
  MkServerCapabilities { textDocumentSync                 = Just (make syncOptions)
                       , completionProvider               = Nothing
                       , hoverProvider                    = Just (make True)
                       , signatureHelpProvider            = Nothing
                       , definitionProvider               = Nothing
                       , declarationProvider              = Nothing
                       , typeDefinitionProvider           = Nothing
                       , implementationProvider           = Nothing
                       , referencesProvider               = Nothing
                       , documentHighlightProvider        = Nothing
                       , documentSymbolProvider           = Nothing
                       , codeActionProvider               = Nothing
                       , codeLensProvider                 = Nothing
                       , documentLinkProvider             = Nothing
                       , colorProvider                    = Nothing
                       , documentFormattingProvider       = Nothing
                       , documentRangeFormattingProvider  = Nothing
                       , documentOnTypeFormattingProvider = Nothing
                       , renameProvider                   = Nothing
                       , foldingRangeProvider             = Nothing
                       , executeCommandProvider           = Nothing
                       , selectionRangeProvider           = Nothing
                       , linkedEditingRangeProvider       = Nothing
                       , callHierarchyProvider            = Nothing
                       , semanticTokensProvider           = Just (make semanticTokensOptions)
                       , monikerProvider                  = Nothing
                       , workspaceSymbolProvider          = Nothing
                       , workspace                        = Nothing
                       , experimental                     = Nothing
                       }

||| Server information to be sent to clients during the initialization protocol.
export
serverInfo : ServerInfo
serverInfo = MkServerInfo { name = "massimult-lsp", version = Just "0.1" }

