-- LambdaBase.Pretty: Pretty printer for the LambdaBase term language

module LambdaBase.Pretty

import LambdaBase.Prim

import Data.Fin

import LambdaBase.Lang

import Lib.Id
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
import Text.PrettyPrint.Prettyprinter.Render.String
%default covering

mutual
  prettyMultiLambda : {0 ann : Type} -> Id -> LBTm -> Doc ann
  prettyMultiLambda varId (LAbs varId' nbody) = showToDoc varId <++> prettyMultiLambda varId' nbody
  prettyMultiLambda varId tm = showToDoc varId <++> dot <++> prettyTm 0 tm

  collectApp : {0 ann : Type} -> LBTm -> (Doc ann, List (Doc ann))
  collectApp (LApp l r) =
    let (f, args) = collectApp l
    in (f, args ++ [prettyTm 2 r])
  collectApp tm = (prettyTm 1 tm, [])

  prettyTupleNext : {0 ann : Type} -> LBTuple -> Doc ann
  prettyTupleNext MkLBUnit = pretty "}"
  prettyTupleNext (MkLBTuple tm rest) = pretty "," <++> prettyTm 0 tm <+> prettyTupleNext rest

  prettyTuple : {0 ann : Type} -> LBTuple -> Doc ann
  prettyTuple MkLBUnit = pretty "{}"
  prettyTuple (MkLBTuple tm rest) = pretty "{" <+> prettyTm 0 tm <+> prettyTupleNext rest

  prettyTag : {0 ann : Type} -> Maybe Id -> Doc ann
  prettyTag Nothing = pretty "_"
  prettyTag (Just tag) = showToDoc tag

  prettyBranches : {0 ann : Type} -> LBBranches -> Doc ann
  prettyBranches MkLBNoBranches = neutral
  prettyBranches (MkLBBranches tag x rhs MkLBNoBranches) =
    prettyTag tag <++> showToDoc x <++> pretty "=>" <++> prettyTm 0 rhs
  prettyBranches (MkLBBranches tag x rhs branches) =
    prettyTag tag <++> showToDoc x <++> pretty "=>" <++> prettyTm 0 rhs <+> line <+> pipe <++> prettyBranches branches

  export
  prettyTm : {0 ann : Type} -> Fin 3 -> LBTm -> Doc ann
  prettyTm lvl (LVar varId) = showToDoc varId
  prettyTm lvl (LCall name) = showToDoc name
  prettyTm lvl t@(LApp {}) = parenthesise (finToNat lvl > 1) $
    let (f, args) = collectApp t
    in nest 2 (fillSep (f :: args))
  prettyTm lvl (LAbs varId body) = parenthesise (finToNat lvl > 0) $
    backslash <++> prettyMultiLambda varId body
  prettyTm lvl (LY a) = pretty "Y" <+> showToDoc a
  prettyTm lvl (LPrim primitive) = showToDoc primitive
  prettyTm lvl (LTuple tuple) = parenthesise (finToNat lvl > 2) $
    prettyTuple tuple
  prettyTm lvl (LSelect n) = parenthesise (finToNat lvl > 1) $
    pretty "'" <+> showToDoc n
  prettyTm lvl (LInj tag idx t) = parenthesise (finToNat lvl > 1) $
    pretty "Inj" <++> showToDoc tag <++> prettyTm 2 t
  prettyTm lvl (LCase scrutinee branches) = parenthesise (finToNat lvl > 0) $
    pretty "case" <++> prettyTm 1 scrutinee <++> pretty "of"
    <+> nest 2 (line <+> prettyBranches branches)

export
Pretty LBTm where
  pretty {ann} tm = prettyTm {ann} 0 tm

export
Pretty LBFunc where
  pretty {ann} (MkFunc name body) = showToDoc name <++> equals <++> nest 2 (prettyTm {ann} 0 body)

||| `LBProgram` is a plain `List LBFunc`, so this is a named function rather than a
||| `Pretty` instance (which would clash with the library's generic `Pretty (List a)`).
||| A blank line separates each function for readability.
export
prettyLBProgram : {0 ann : Type} -> LBProgram -> Doc ann
prettyLBProgram funcs = concatWith (\x, y => x <+> line <+> line <+> y) (map pretty funcs)

||| Line width used when rendering a whole `LBProgram` -- narrower than
||| `Lib.Pretty.preferredLineWidth` since these terms nest deeply.
lbProgramLineWidth : Int
lbProgramLineWidth = 100

||| Renders a whole `LBProgram`, one function per (possibly wrapped) block,
||| separated by blank lines, wrapped at `lbProgramLineWidth`.
export
showLBProgram : LBProgram -> String
showLBProgram funcs =
  renderString (layoutPretty (MkLayoutOptions (AvailablePerLine lbProgramLineWidth 1.0)) (prettyLBProgram {ann = ()} funcs))

export covering
Show LBTm where
  show t = show (pretty {ann = ()} t)

export covering
Show LBFunc where
  show f = show (pretty {ann = ()} f)
