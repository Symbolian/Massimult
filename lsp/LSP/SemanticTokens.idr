module LSP.SemanticTokens

import Data.List
import Data.SnocList
import Data.String
import LSP.Ref
import Language.LSP.Message
import LSP.Capabilities
import LSP.Configuration
import LSP.Log
import LSP.Utils
import LambdaMachine.SemanticToken
import Me.Russoul.Text.Position
import Lib.Directory

%hide Language.LSP.Message.Location.Position

||| encode using relative tokens according to the LSP spec
encode : Position -> List SemanticToken -> List Int
encode _ [] = []
encode (MkPosition relLine relStartChar) (MkSemanticToken _ (sl, sc) (el, ec) decor :: xs) =
  encoding ++ encode (MkPosition sl sc) xs
 where
  ||| Line, StartChar, Length, TokenType, TokenModifiers
  encoding : List Int
  encoding = [ sl - relLine
             , if sl == relLine then sc - relStartChar else sc
             , ec - sc
             , encodeDecorAsNum decor
             , 0]

||| Convert codepoint offsets to UTF16 offsets (LSP.Utils.utf16Col, as every other position).
convertTokens : Ref LSPConf LSPConfiguration => (lastLineNum : Int) -> List String -> List SemanticToken -> IO (List SemanticToken)
convertTokens _ _ [] = pure []
convertTokens lastLineNum lines (MkSemanticToken file (sl, sc) (el, ec) ann :: rest) =
  case drop (cast $ sl - lastLineNum) lines of
    startLine :: restLines => do
      when (sl /= el) $
        logD $ "[DEBUG] multiline token: " ++ file
            ++ " (" ++ show sl ++ "," ++ show sc ++ ")-(" ++ show el ++ "," ++ show ec ++ ")"
            ++ " ann=" ++ show ann
      let sc' = utf16Col startLine sc
      let endLine = case drop (cast $ el - sl) (startLine :: restLines) of
                      l :: _ => l
                      []     => startLine -- Must not happen
      let ec' = utf16Col endLine ec
      ((MkSemanticToken file (sl, sc') (el, ec') ann) ::) <$> convertTokens sl (startLine :: restLines) rest
    [] => pure [] -- Must not happen


||| Get the semantic tokens from the Metadata
export
getSemanticTokens : Ref LSPConf LSPConfiguration => String -> SnocList SemanticToken -> IO SemanticTokens.SemanticTokens
getSemanticTokens source toks = do
  whichKindOfOffsetToDo <- gets LSPConf semanticTokenOffsetEncoding
  let ls = lines source
  logD "Encoding semantic highlightning metadata:"
  logD (show toks)
  encodedTokens <-
       case whichKindOfOffsetToDo of
         UTF16 => encode (MkPosition 0 0) <$> convertTokens 0 ls (sort $ cast toks)
         Codepoint => pure $ encode (MkPosition 0 0) (sort $ cast toks)
  pure $ MkSemanticTokens Nothing encodedTokens
