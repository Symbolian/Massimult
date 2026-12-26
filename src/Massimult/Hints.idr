module Massimult.Hints

import Data.List
import Data.Maybe
import Data.String

%default covering

||| The hint lines of a source text: the comments that begin with `%autopar`, behind the
||| comment marker of LambdaM (`--`) or of LambdaBase (`;`). Each comes without the marker
||| and without the word; what a hint means is decided where the program runs.
export
pragmaLines : String -> List String
pragmaLines src = mapMaybe one (lines src)
  where
    -- the comment marker of LambdaM (`--`) or of LambdaBase (`;`), then `%autopar`
    one : String -> Maybe String
    one l =
      let t = trim l
          body = if isPrefixOf "--" t then Just (trim (substr 2 (length t) t))
                 else if isPrefixOf ";" t then Just (trim (substr 1 (length t) t))
                 else Nothing
      in case body of
           Just b => if isPrefixOf "%autopar " b then Just (trim (substr 9 (length b) b)) else Nothing
           Nothing => Nothing
