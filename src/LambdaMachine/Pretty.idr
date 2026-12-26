-- LambdaMachine.Pretty: Pretty printer for core machine language

module LambdaMachine.Pretty

import LambdaBase.Prim

import Data.Fin
import Data.List

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang

import Lib.Id
import Lib.Other
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default covering

flattenTupleTy : Ty -> List Ty
flattenTupleTy (TCon _ (MkId "Internal.Unit") []) = []
flattenTupleTy (TCon _ (MkId "Unit") []) = []
flattenTupleTy (TCon _ (MkId "Internal.Tuple") [a, rest]) = a :: flattenTupleTy rest
flattenTupleTy (TCon _ (MkId "Tuple") [a, rest]) = a :: flattenTupleTy rest
flattenTupleTy other = [other]

flattenArrayTy : Ty -> List Ty
flattenArrayTy (TCon _ (MkId "Internal.Unit") []) = []
flattenArrayTy (TCon _ (MkId "Unit") []) = []
flattenArrayTy (TCon _ (MkId "Internal.Empty") []) = []
flattenArrayTy (TCon _ (MkId "Empty") []) = []
flattenArrayTy (TCon _ (MkId "Internal.Array") [a]) = [a]
flattenArrayTy (TCon _ (MkId "Array") [a]) = [a]
flattenArrayTy (TCon _ (MkId "Internal.Array") [a, rest]) = a :: flattenArrayTy rest
flattenArrayTy (TCon _ (MkId "Array") [a, rest]) = a :: flattenArrayTy rest
flattenArrayTy other = [other]

joinComma : {0 ann : Type} -> List (Doc ann) -> Doc ann
joinComma [] = neutral
joinComma [x] = x
joinComma (x :: xs) = x <+> pretty "," <++> joinComma xs

-- T 2 ... 2
-- 1 -> 0
export
prettyTy : {0 ann : Type} -> (lvl : Fin 3) -> Ty -> Doc ann
prettyTy _ (TVar _ id _) = showToDoc id
prettyTy _ (TCon _ id' []) = showToDoc id'
prettyTy _ (TCon _ (MkId "Data.List.List") [ty]) =
    pretty "[" <+> prettyTy 0 ty <+> pretty "]"
prettyTy _ (TCon _ (MkId "List") [ty]) =
    pretty "[" <+> prettyTy 0 ty <+> pretty "]"
prettyTy _ t@(TCon _ (MkId "Internal.Tuple") _) =
    pretty "{" <+> joinComma (map (prettyTy 0) (flattenTupleTy t)) <+> pretty "}"
prettyTy _ t@(TCon _ (MkId "Tuple") _) =
    pretty "{" <+> joinComma (map (prettyTy 0) (flattenTupleTy t)) <+> pretty "}"
prettyTy _ t@(TCon _ (MkId "Internal.Array") _) =
    pretty "#[" <+> joinComma (map (prettyTy 0) (flattenArrayTy t)) <+> pretty "]"
prettyTy _ t@(TCon _ (MkId "Array") _) =
    pretty "#[" <+> joinComma (map (prettyTy 0) (flattenArrayTy t)) <+> pretty "]"
prettyTy lvl (TCon _ (MkId "Internal.IOArray") [a]) =
    parenthesise (finToNat lvl > 1) (pretty "IOArray" <++> prettyTy 2 a)
prettyTy lvl (TCon _ (MkId "Internal.IORef") [a]) =
    parenthesise (finToNat lvl > 1) (pretty "IORef" <++> prettyTy 2 a)
prettyTy lvl (TCon _ (MkId "Internal.STWorld") [s]) =
    parenthesise (finToNat lvl > 1) (pretty "STWorld" <++> prettyTy 2 s)
prettyTy lvl (TCon _ (MkId "Internal.STArray") [s, a]) =
    parenthesise (finToNat lvl > 1) (pretty "STArray" <++> prettyTy 2 s <++> prettyTy 2 a)
prettyTy lvl (TCon _ (MkId "Internal.STRef") [s, a]) =
    parenthesise (finToNat lvl > 1) (pretty "STRef" <++> prettyTy 2 s <++> prettyTy 2 a)
prettyTy lvl (TCon _ (MkId "Internal.Chan") [a]) =
    parenthesise (finToNat lvl > 1) (pretty "Chan" <++> prettyTy 2 a)
prettyTy lvl t@(TCon _ id' tys@(_ :: _)) = parenthesise (finToNat lvl > 1) (align (showToDoc id' <++> hang 2 (fillSep (map (prettyTy 2) tys))))
prettyTy lvl (TArrow _ l r) = parenthesise (finToNat lvl > 0) (prettyTy 1 l <++> pretty "->" <++> prettyTy 0 r)

export
Pretty Constr where
  pretty {ann} (MkConstr _ constr []) = showToDoc constr
  pretty {ann} (MkConstr _ constr texprs) =
    showToDoc constr <++> sep (map (prettyTy {ann} 2) texprs)

-- C 1 ... 1
export
prettyPattern : {0 ann : Type} -> Fin 2 -> Pattern -> Doc ann
prettyPattern lvl (PatternConstr _ constr []) = showToDoc constr
prettyPattern lvl (PatternConstr _ constr patterns) = parenthesise (finToNat lvl > 0) $
  align (showToDoc constr <++> hang 2 (fillSep (map (prettyPattern 1) patterns)))
prettyPattern lvl (PatternVar _ varId) = showToDoc varId
prettyPattern lvl (PatternTuple _ ps) =
  pretty "{" <+> joinComma (map (prettyPattern 0) ps) <+> pretty "}"
prettyPattern lvl (PatternArray _ ps) =
  pretty "#[" <+> joinComma (map (prettyPattern 0) ps) <+> pretty "]"

export
Pretty Pattern where
  pretty {ann} pat = prettyPattern {ann} 0 pat

export
Pretty Literal where
  pretty (MkInt integer) = showToDoc integer
  pretty (MkDouble d) = showToDoc d
  pretty (MkStr str) = pretty (showStringLit str)
  pretty (MkCrash str) = showToDoc ("*Crash " ++ str)
  pretty MkUnitLit = pretty "{}"

export
Pretty LiteralId where
  pretty (MkLiteralId ann lit) = showToDoc lit

export
covering
Pretty PreferredNum where
  pretty Nat = pretty "Nat"
  pretty BinNat = pretty "BinNat"
  pretty BinInt = pretty "BinInt"
  pretty BinPos = pretty "BinPos"
  pretty BinRat = pretty "BinRat"
  pretty Ternary = pretty "Ternary"
  pretty PrimInt = pretty "Int"

mutual
  export
  prettyMultiLambda : {0 ann : Type} -> Pattern -> Tm -> Doc ann
  prettyMultiLambda pattern (TmAbs _ npattern nbody) = prettyPattern 1 pattern <++> prettyMultiLambda npattern nbody
  prettyMultiLambda pattern tm = prettyPattern 1 pattern <++> dot <++> prettyTm 0 tm

  prettyListRest : {0 ann : Type} -> Tm -> Doc ann
  prettyListRest (TmConstr _ (MkId "Data.List.Nil") _ _ ) = pretty "]"
  prettyListRest (TmApp _ (TmApp _ (TmConstr _ (MkId "Data.List.Cons") _ _) left) right) =
    pretty "," <++> prettyTm 0 left <+> prettyListRest right
  prettyListRest tm = error $ "prettyListRest"

  isPrettyList : Tm -> Bool
  isPrettyList (TmConstr _ (MkId "Data.List.Nil") _ _) = True
  isPrettyList tm@(TmApp _ (TmApp _ (TmConstr _ (MkId "Data.List.Cons") _ _) left) right) =
    isPrettyList right
  isPrettyList tm = False

  prettyTupleNext : {0 ann : Type} -> LMTuple -> Doc ann
  prettyTupleNext MkLMUnit = pretty "}"
  prettyTupleNext (MkLMTuple l r) = pretty "," <++> prettyTm 0 l <+> prettyTupleNext r

  prettyArrayNext : {0 ann : Type} -> LMArray -> Doc ann
  prettyArrayNext MkLMEmpty = pretty "]"
  prettyArrayNext (MkLMArray l r) = pretty "," <++> prettyTm 0 l <+> prettyArrayNext r

  prettyTuple : {0 ann : Type} -> LMTuple -> Doc ann
  prettyTuple MkLMUnit = pretty "}"
  prettyTuple (MkLMTuple l r) = prettyTm 0 l <+> prettyTupleNext r

  prettyArray : {0 ann : Type} -> LMArray -> Doc ann
  prettyArray MkLMEmpty = pretty "]"
  prettyArray (MkLMArray l r) = prettyTm 0 l <+> prettyArrayNext r

  -- An application `f a1 … an` as its head and its arguments.
  appSpine : Tm -> List Tm -> (Tm, List Tm)
  appSpine (TmApp _ l r) args = appSpine l (r :: args)
  appSpine tm args = (tm, args)

  -- An application the generic case of `prettyTm` prints (a `Data.List.Cons` cell has its own).
  isChainApp : Tm -> Bool
  isChainApp (TmApp _ (TmApp _ (TmConstr _ (MkId "Data.List.Cons") _ _) _) _) = False
  isChainApp (TmApp _ _ _) = True
  isChainApp _ = False

  -- The arguments of an application. The last one, when it is an application itself,
  -- continues the chain at the same indentation instead of nesting 2 deeper: an untyped
  -- (LambdaBase) result keeps a list as `CONS 1 (CONS 2 (CONS 3 …))`, and an indentation
  -- growing with the depth made its text quadratic in the length (issue 305).
  argDocs : {0 docAnn : Type} -> List Tm -> List (Doc docAnn)
  argDocs [] = []
  argDocs [a] = [if isChainApp a then parens (chainLink a) else prettyTm 2 a]
  argDocs (a :: as) = prettyTm 2 a :: argDocs as

  -- An application in the last argument of another: its arguments under the enclosing nest.
  chainLink : {0 docAnn : Type} -> Tm -> Doc docAnn
  chainLink t =
    let (f, args) = collectApp t
    in f <++> fillSep args

  collectApp : {0 docAnn : Type} -> Tm -> (Doc docAnn, List (Doc docAnn))
  collectApp tm =
    let (h, args) = appSpine tm []
    in (prettyTm 1 h, argDocs args)

  export
  prettyTm : {0 ann : Type} -> Fin 3 -> Tm -> Doc ann
  prettyTm lvl (TmVar _ varId) = showToDoc varId
  prettyTm lvl (TmHole _ holeId) = showToDoc holeId
  prettyTm lvl (TmConstr _ (MkId "Data.List.Nil") _ _) = pretty "[]"
  prettyTm lvl t@(TmApp _ (TmApp _ (TmConstr _ (MkId "Data.List.Cons") _ _) left) right) =
    if isPrettyList t
      then pretty "[" <+> prettyTm 0 left <+> prettyListRest right
      else pretty "Cons" <++> prettyTm 2 left <++> prettyTm 2 right
  prettyTm lvl t@(TmTuple _ tuple) = pretty "{" <+> prettyTuple tuple
  prettyTm lvl t@(TmArray _ array) = pretty "#[" <+> prettyArray array
  prettyTm lvl t@(TmApp _ _ _) = parenthesise (finToNat lvl > 1) $
    let (f, args) = collectApp t
    in f <++> nest 2 (fillSep args)
  prettyTm lvl (TmAbs _ pattern body) = parenthesise (finToNat lvl > 0) $
    backslash <++> prettyMultiLambda pattern body
  prettyTm lvl (TmLet _ bindings body) = parenthesise (finToNat lvl > 0) $
    pretty "let"
    <+> nest 2 (hardline <+> vcat (map pretty bindings))
    <$$> pretty "in"
    <+> nest 2 (hardline <+> prettyTm 0 body)
  prettyTm lvl (TmIf _ cond pos neg) = parenthesise (finToNat lvl > 0) $
    indent 0 $
      pretty "if" <++> prettyTm 0 cond
        <$$>
      indent 2 (pretty "then" <++> prettyTm 0 pos)
        <$$>
      indent 2 (pretty "else" <++> prettyTm 0 neg)
  prettyTm lvl (TmCase _ tm cases) = parenthesise (finToNat lvl > 0) $
    pretty "case" <++> prettyTm 0 tm <++> pretty "of"
    <+> nest 2 (hardline <+> vcat (map pretty cases))
  prettyTm lvl (TmConstr _ id _ _) = pretty (getUnqualified id)

  prettyTm lvl (TmLiteral _ l idl) = pretty l -- useful for testing: <+> "[id " <+> pretty idl <+> pretty "]"
  prettyTm lvl (TmPrim _ p) = showToDoc p
  prettyTm lvl (TmSelect _ nat) = pretty ("'" ++ show nat)
  prettyTm lvl (TmPick _ nat) = pretty ("#" ++ show nat)
  prettyTm lvl (TmAmbiguous _ names) =
    pretty "{?" <+> concatWith (\x, y => x <+> pretty "|" <+> y) (map showToDoc names) <+> pretty "?}"
  prettyTm lvl (TmUsing _ vars nums scope) = parenthesise (finToNat lvl > 0) $
          pretty "using"
     <++> brackets (align (fillSep (punctuate comma (map showToDoc (map snd vars))) <++> pretty "|" <+> pretty nums))
     <++> pretty "in"
     <++> prettyTm 0 scope
  prettyTm lvl (TmDo _ doBlock) = parenthesise (finToNat lvl > 0) $
    indent 0 $
      pretty "do"
        <$$>
      indent 2 (vcat (map prettyDoClause doBlock.init ++ [prettyTm 0 (snd doBlock.last)]))
  prettyTm lvl (TmIdiom _ tm) = pretty "[|" <++> prettyTm 0 tm <++> pretty "|]"
  prettyTm lvl (TmBang _ tm) = pretty "!" <+> prettyTm 2 tm

  export
  prettyDoClause : {0 ann : Type} -> DoClause -> Doc ann
  prettyDoClause (DoBinder _ varId tm) = showToDoc varId <++> pretty "<-" <++> prettyTm 0 tm
  prettyDoClause (DoLet _ varId tm) = pretty "let" <++> showToDoc varId <++> pretty "=" <++> prettyTm 0 tm
  prettyDoClause (DoExpr _ tm) = prettyTm 0 tm

  export
  Pretty CaseExpression where
    pretty {ann} (MkCase _ pattern term) = prettyPattern {ann} 0 pattern <++> pretty "=>" <++> prettyTm {ann} 0 term

  export
  Pretty Binding where
    pretty {ann} t@(MkBind _ name [] body) = showToDoc name <++> equals <++> prettyTm {ann} 0 body
    pretty {ann} t@(MkBind _ name patterns body) =
      showToDoc name <++> sep (map (prettyPattern {ann} 1) patterns) <++> equals <++> prettyTm {ann} 0 body

  export
  Pretty DataDecl where
    pretty {ann} (MkDataDecl _ tid [] constr) =
      pretty "data" <++> showToDoc tid <++> equals <++> sep (intersperse pipe (map pretty constr))
    pretty {ann} (MkDataDecl _ tid vars constr) =
      pretty "data" <++> showToDoc tid <++> sep (map showToDoc vars) <++>
        equals <++> sep (intersperse pipe (map pretty constr))

export
Pretty Tm where
  pretty {ann} tm = prettyTm {ann} 0 tm

export
Pretty Ty where
  pretty {ann} ty = prettyTy {ann} 0 ty

export
Pretty LMTuple where
  pretty {ann} tm = prettyTuple {ann} tm

export
Pretty LMArray where
  pretty {ann} tm = prettyArray {ann} tm

export
Pretty Decl where
  pretty {ann} (MkUsing _ list nums) =
         pretty "using"
    <++> brackets (sep (intersperse comma (map showToDoc (map snd list))) <++> pretty "|" <+> pretty nums)
  --pretty "using" <++> pretty (map snd list) <++> pretty nums
  pretty {ann} (MkFunc  _ _ Nothing b) = pretty b
  pretty {ann} (MkFunc _ _ (Just typeExpr) b@(MkBind _ name _ _)) =
    showToDoc name <++> colon <++> prettyTy {ann} 0 typeExpr
    <$$> pretty b
  pretty {ann} (MkFuncType _ varId ty) =
    showToDoc varId <++> colon <++> prettyTy {ann} 0 ty
  pretty {ann} (MkData _ da) = pretty da
  pretty {ann} (MkMutual _ das ) = pretty das

export
Pretty Import where
  pretty {ann} (MkImport _ imps) = showToDoc imps

export
Pretty Module where
  pretty {ann} (MkModule _ ns imports decls) =
    pretty "Module:"
    <++> (align $ vsep [showToDoc ns])
    <$$> pretty "Import:"
    <++> (align $ vsep [sep (map pretty imports)])
    <$$> pretty "Decls:"
    <++> (align $ vsep [vcat (map pretty decls)])

export
Pretty Program where
  pretty {ann} (MkProgram _ _ modules) =
         pretty "Program:" <++> (align $ vcat (map pretty modules))

export
covering
Show Binding where
  show b = show (pretty {ann = ()} b)

export
covering
Show Pattern where
  show p = show (pretty {ann = ()} p)

export
covering
Show Program where
  show p = show (pretty {ann = ()} p)

export
covering
Show Decl where
  show d = show (pretty {ann = ()} d)
