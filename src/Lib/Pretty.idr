-- Lib.Pretty: Pretty printer type class

module Lib.Pretty

import Text.PrettyPrint.Prettyprinter
import Text.PrettyPrint.Prettyprinter.Render.String
import Data.String
export infixr 5 <$$>
public export
(<$$>) : Doc ann -> Doc ann -> Doc ann
(<$$>) x y = x <+> line <+> y

export
showToDoc : Show a => a -> Doc ann
showToDoc = fromString . show

export
preferredLineWidth : Int
preferredLineWidth = 120

||| Linear rendering of a laid-out document: contrib's `renderString` and the
||| `Show` instance append right-nested, quadratic in the output length.
export
renderLinear : SimpleDocStream ann -> String
renderLinear stream = fastConcat (go stream [<])
  where
    go : SimpleDocStream ann -> SnocList String -> List String
    go SEmpty acc = acc <>> []
    go (SChar c rest) acc = go rest (acc :< singleton c)
    go (SText _ t rest) acc = go rest (acc :< t)
    go (SLine i rest) acc = go rest (acc :< (singleton '\n' ++ pack (replicate (cast i) ' ')))
    go (SAnnPush _ rest) acc = go rest acc
    go (SAnnPop rest) acc = go rest acc

||| `show` of a document (the default layout), rendered linearly.
export
showDoc : Doc ann -> String
showDoc doc = renderLinear (layoutPretty defaultLayoutOptions doc)

export
showPretty : Pretty a => a -> String
showPretty this =
  let doc = pretty {ann = ()} this
  in  renderLinear (layoutPretty (MkLayoutOptions (AvailablePerLine preferredLineWidth 1.0)) doc)
