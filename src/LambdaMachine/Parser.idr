
-- LambdaMachine.Parser.lidr: Parser for LambdaMachine

module LambdaMachine.Parser

import LambdaBase.Prim
import Data.List
import Data.List1
import Data.Maybe
import Data.SnocList
import LambdaMachine.Annotation
import LambdaMachine.Lang
import LambdaMachine.Common
import LambdaMachine.Lexer
import LambdaMachine.Pretty
import LambdaMachine.SemanticToken
import Lib.Directory
import Lib.Extension.Data.String
import Lib.Id
import Lib.Other
import Me.Russoul.Text.Parser
import Me.Russoul.Text.Position
import Me.Russoul.Text.Range
import System.File.Error
import System.File.ReadWrite
import Text.Bounded


%hide Me.Russoul.Text.Parser.column

%default covering

public export
record State where
  constructor MkState
  skipIndentCheck : Bool
  semanticTokens : SnocList SemanticToken

initialState : State
initialState = MkState {skipIndentCheck = False, semanticTokens = [<]}

public export
Show State where
  show (MkState skip tokens) =
    "MkState {skipIndentCheck = \{show skip}}"

export
skip : State -> State
skip = {skipIndentCheck := True}

export
noSkip : State -> State
noSkip = {skipIndentCheck := False}

public export
Rule : Type -> Type
Rule ty = Grammar State Token ty

||| Starting point of the next token
location : Rule (Int, Int)
location = fst <$> bounds peek >>= \case
  Just x => pure $ cast $ x.start
  Nothing => cast <$> position

||| Starting column of the next token
column : Rule Int
column = snd <$> location

withBounds : Rule a -> Rule (FilePos, FilePos, a)
withBounds t = do
  p <- location
  (bounds, val) <- bounds t
  pure (fromMaybe p (map (cast . start) bounds), fromMaybe p (map (cast . end) bounds), val)

||| Parse the given rule and record a semantic token with the given tag.
tag : FileName -> SemanticTag -> Rule a -> Rule a
tag f t p = do
  (start, end, x) <- withBounds p
  update {semanticTokens $= (:< MkSemanticToken f start end t)}
  pure x

withStart : Rule a -> Rule (FilePos, a)
withStart t = do
  (start, _, res) <- withBounds t
  pure (start, res)

withEnd : Rule a -> Rule (FilePos, a)
withEnd t = do
  (_, end, res) <- withBounds t
  pure (end, res)

withStart_ : Rule a -> Rule FilePos
withStart_ t = fst <$> withStart t

withEnd_ : Rule a -> Rule FilePos
withEnd_ t = fst <$> withEnd t

public export
data ParseError : Type where
  ParseFail : List1 (ParsingError Token State) -> ParseError
  ParseIncomplete : List1 (Range, Token) -> ParseError
  LexFail : (Int, Int, String) -> ParseError

export
loc : ParseError -> Either Range Position
loc (ParseFail (e ::: _)) = e.range
loc (ParseIncomplete ((r, _) ::: _)) = Left r
loc (LexFail (l, c, _)) = Right (MkPosition l c)

export
Show ParseError where
  -- TODO: Print errors beautiful
  show (ParseFail (hd ::: tl)) = "Parse errors: " ++ show hd
  show (ParseIncomplete ((r, hd) ::: tl)) = "Parse incomplete " ++ show (cast {to = (Int, Int)} r.start) ++ ": " ++ show hd
  show (LexFail (c, l, str))
      = "Lex error at " ++ show (c, l) ++ " input " ++ str

export
runParser : String -> FileName -> Rule ty -> Either ParseError (State, ty)
runParser contents filename p = case lmLex contents of
  Left err => Left $ LexFail err
  Right (semanticTokens, toks) =>
    case parseWith ({semanticTokens := semanticTokens filename} initialState) p (map transform toks) of
      Left failures    => Left $ ParseFail (singleton failures)
      Right (st, _, val, [])  => Right (st, val)
      Right (_, _, val, (t :: ts)) => Left $ ParseIncomplete (t ::: ts)
 where
  transform : forall ty. WithBounds ty -> (Range, ty)
  transform x = (cast x.bounds, x.val)

public export
record IndentInfo where
  [noHints]
  constructor MkIndentInfo
  value : Int

noIndent : IndentInfo
noIndent = MkIndentInfo 0

||| Parse one token with the given condition. The token must be indented strictly more than the
||| provided "parent" indentation.
export
terminalI : IndentInfo => String -> (Token -> Maybe a) -> Rule a
terminalI ruleName f = do
  doSkip <- get <&> skipIndentCheck
  col <- column
  guard ("\{ruleName}: indentation check failed") (doSkip || col > (the IndentInfo %search).value)
  result <- Text.Parser.terminal ruleName f
  update noSkip
  pure result

export
symbol : IndentInfo => String -> Rule ()
symbol req = terminalI "symbol '\{req}'" $
  \case
    Symbol s => toMaybe (s == req) ()
    _ => Nothing

export
keyword : IndentInfo => String -> Rule ()
keyword req = terminalI "keyword '\{req}'" $
  \case
    Keyword s => toMaybe (s == req) ()
    _ => Nothing

export
idUpper : IndentInfo => Rule String
idUpper = terminalI "idUpper" $
  \case
    Ident s => toMaybe (isUpper (assert_total $ strHead s)) s
    _ => Nothing


export
idLower : IndentInfo => Rule String
idLower = terminalI "idLower" $
  \case
    Ident s =>
      toMaybe (isLower (assert_total $ strHead s) || (assert_total $ strHead s) == '_') s
    _ => Nothing

||| A reserved primitive-operation name (the lexer emits `Prim` only for
||| lexemes in `LambdaBase.Prim.prims`, so `getPrimOp` cannot miss).
export
primOp : IndentInfo => Rule Prim
primOp = terminalI "primitive" $
  \case
    Prim s => getPrimOp s
    _ => Nothing

export
filename : Rule String
filename = terminal "filename" $
  \case
    Ident s => Just s
    Symbol s => Just s
    Filename s => Just s
    -- path segments may spell a keyword or a primitive (`data/`, `if.lm`)
    Keyword s => Just s
    Prim s => Just s
    _ => Nothing

tabulate : IndentInfo => Rule IndentInfo
tabulate = do
  newBaseIndent <- column
  guard "Indent farther inside" (newBaseIndent > (the IndentInfo %search).value)
  pure (MkIndentInfo newBaseIndent)

ensureIndent : IndentInfo -> Rule ()
ensureIndent info = do
  col <- column
  guard "case block indentation" (col == info.value)
  update skip

idUpperQualified : IndentInfo => Rule String
idUpperQualified = do
  qualifiers <- many $ do
    id <- idUpper
    symbol "."
    pure id
  id <- idUpper
  pure (concat (intersperse "." (qualifiers ++ [id])))

idLowerQualified : IndentInfo => Rule String
idLowerQualified = do
  qualifiers <- many $ do
    id <- idUpper
    symbol "."
    pure id
  id <- idLower
  pure (concat (intersperse "." (qualifiers ++ [id])))

idHole : IndentInfo => Rule String
idHole = terminal "idHole" $
  \case
    Hole s => Just s
    _ => Nothing

export
intParser : IndentInfo => Rule Integer
intParser = terminal "int" $
  \case
    IntLiteral i => Just i
    _ => Nothing

literal : IndentInfo => Rule Literal
literal = terminal "literal" $
  \case
    IntLiteral i => Just (MkInt i)
    DoubleLiteral d => Just (MkDouble d)
    StrLiteral s => MkStr <$> unescape s
    CrashLiteral x => MkCrash <$> unescape x
    _ => Nothing

buildTupleType : Ann -> List1 Ty -> Ty
buildTupleType ann (ty ::: []) =
    TCon ann (MkId "Tuple") [ty, TCon ann (MkId "Unit") []]
buildTupleType ann (ty ::: (t :: ts)) =
    TCon ann (MkId "Tuple") [ty, buildTupleType ann (t ::: ts)]

-- #[t]: the homogeneous, length-erased Array t.
buildArrayType : Ann -> Ty -> Ty
buildArrayType ann ty = TCon ann (MkId "Array") [ty]

mutual
  typeSugar : IndentInfo => FileName -> Rule Ty
  typeSugar file =
      Text.Parser.do   -- [a] sugar: List a
          (start, end, ty) <- withBounds $ Text.Parser.do
              tag file Keyword (symbol "[")
              ty <- typeExpr file
              tag file Keyword (symbol "]")
              pure ty
          pure (TCon (MkAnn file start end) (MkId "List") [ty])
    <|> Text.Parser.do   -- {a, b} sugar: Tuple a (Tuple b Unit)
          (start, end, tys) <- withBounds $ Text.Parser.do
              tag file Keyword (symbol "{")
              tys <- sepBy1 (tag file Keyword (symbol ",")) (typeExpr file)
              tag file Keyword (symbol "}")
              pure tys
          pure (buildTupleType (MkAnn file start end) tys)
    <|> Text.Parser.do   -- #[a] sugar: Array a
          (start, end, ty) <- withBounds $ Text.Parser.do
              tag file Keyword (symbol "#[")
              ty <- typeExpr file
              tag file Keyword (symbol "]")
              pure ty
          pure (buildArrayType (MkAnn file start end) ty)

  typeExpr : IndentInfo => FileName -> Rule Ty
  typeExpr file = Text.Parser.do -- Arrow
      (start, end, leftTypes, rightType) <- withBounds [|
          (
           some (typeExprNested2 file <* tag file Keyword (symbol "->"))
          ,
           typeExprNested2 file
          )
      |]
      pure $ foldr (\ ele, acc => TArrow (MkAnn file start end) ele acc) rightType leftTypes    -- Variable
    <|> do  -- Variable
      (start, end, varId) <- tag file TypeVar $ withBounds idLower
      pure (TVar (MkAnn file start end) (MkId varId) True)
    <|> typeSugar file
    <|> Text.Parser.do    -- Complex constructor
      (start, end, typeId, tdecls) <- withBounds [| (tag file TypeConstructor idUpperQualified, many (typeExprNested file)) |]
      pure (TCon (MkAnn file start end) (MkId typeId) tdecls)


  -- Here arrows and complex constructors need to be in parenthesis
  typeExprNested : IndentInfo => FileName -> Rule Ty
  typeExprNested file = assert_total $ do
  -- Variable
      (start, end, varId) <- tag file TypeVar $ withBounds idLower
      pure (TVar (MkAnn file start end) (MkId varId) True)
    <|> typeSugar file
    <|> Text.Parser.do   -- Arrow
      tag file Keyword (symbol "(")
      (start, end, leftTypes, rightType) <- withBounds [|
        (
         some (typeExprNested2 file <* symbol "->")
        ,
         typeExprNested2 file
        )
      |]
      tag file Keyword (symbol ")")
      pure $ foldr (\ ele, acc => TArrow (MkAnn file start end) ele acc) rightType leftTypes
    <|> do    -- Single constructor
      (start, end, typeId) <- tag file TypeConstructor $ withBounds idUpperQualified
      pure (TCon (MkAnn file start end) (MkId typeId) [])
    <|> Text.Parser.do    -- Complex constructor
      tag file Keyword (symbol "(")
      (start, end, typeId, tdecls) <- withBounds [| (tag file TypeConstructor idUpperQualified, many (typeExprNested file)) |]
      tag file Keyword (symbol ")")
      pure (TCon (MkAnn file start end) (MkId typeId) tdecls)


  -- Here arrows need to be in parenthesis, but not complex constructors
  typeExprNested2 : IndentInfo => FileName -> Rule Ty
  typeExprNested2 file = do
  -- Variable
      (start, end, varId) <- tag file TypeVar $ withBounds idLower
      pure (TVar (MkAnn file start end) (MkId varId) True)
    <|> typeSugar file
    <|> Text.Parser.do    -- (Complex) constructor
      (start, end, typeId, tdecls) <- withBounds [| (tag file TypeConstructor idUpperQualified, many (typeExprNested file)) |]
      pure (TCon (MkAnn file start end) (MkId typeId) tdecls)
    <|> Text.Parser.do   -- Arrow
      tag file Keyword (symbol "(")
      (start, end, leftTypes, rightType) <- withBounds [|
        (,)
        (some (typeExprNested2 file <* tag file Keyword (symbol "->")))
        (typeExprNested2 file)
      |]
      tag file Keyword (symbol ")")
      pure $ foldr (\ ele, acc => TArrow (MkAnn file start end) ele acc) rightType leftTypes


mutual
  pattern : IndentInfo => FileName -> Rule Pattern
  pattern file = do
      start <- tag file Keyword $ withStart_ (symbol "(")
      commit
      constrId <- tag file Constructor idUpperQualified
      patterns <- many (pattern file)
      end <- tag file Keyword $ withEnd_ (symbol ")")
      pure (PatternConstr (MkAnn file start end) (MkId constrId) patterns)
    <|> do
      (start, end, constrId) <- tag file Constructor $ withBounds idUpperQualified
      commit
      pure (PatternConstr (MkAnn file start end) (MkId constrId) [])
    <|> do
      start <- tag file Constructor $ withStart_ $ symbol "{"
      commit
      pats <- sepBy (tag file Constructor $ symbol ",") (pattern file)
      end <- tag file Constructor $ withEnd_ $ symbol "}"
      pure (PatternTuple (MkAnn file start end) pats)
    <|> do
      start <- withStart_ $ symbol "#["
      commit
      pats <- sepBy (symbol ",") (pattern file)
      end <- withEnd_ $ symbol "]"
      pure (PatternArray (MkAnn file start end) pats)
    <|> do
      start <- tag file Constructor $ withStart_ $ symbol "["
      commit
      pats <- sepBy (tag file Constructor $ symbol ",") (patternElem file)
      rest <- optional (tag file Constructor (symbol "|") *> patternElem file)
      end  <- tag file Constructor $ withEnd_ $ symbol "]"
      let ann  = MkAnn file start end
          tail = fromMaybe (PatternConstr ann (MkId "Data.List.Nil") []) rest
          build : List Pattern -> Pattern
          build []        = tail
          build (p :: ps) = PatternConstr ann (MkId "Data.List.Cons") [p, build ps]
      pure (build pats)
    <|> do
      (start, end, varId) <- tag file Local $ withBounds idLower
      pure (PatternVar (MkAnn file start end) (MkId varId))

  -- Parses an applied constructor pattern or any other pattern.
  -- Used in list element positions to allow e.g. [Just x | xs].
  patternElem : IndentInfo => FileName -> Rule Pattern
  patternElem file =
    (do (start, end, constrId, patterns) <- withBounds [| (,) (tag file Constructor idUpperQualified) (many (pattern file)) |]
        pure (PatternConstr (MkAnn file start end) (MkId constrId) patterns))
    <|> pattern file

  patternCase : IndentInfo => FileName -> Rule Pattern
  patternCase file = do
      (start, end, constrId, patterns) <- withBounds [| (,) (tag file Constructor idUpperQualified) (many (pattern file)) |]
      pure (PatternConstr (MkAnn file start end) (MkId constrId) patterns)
    <|> do
      start <- tag file Constructor $ withStart_ $ symbol "{"
      commit
      pats <- sepBy (tag file Constructor $ symbol ",") (pattern file)
      end <- tag file Constructor $ withEnd_ $ symbol "}"
      pure (PatternTuple (MkAnn file start end) pats)
    <|> do
      start <- withStart_ $ symbol "#["
      commit
      pats <- sepBy (symbol ",") (pattern file)
      end <- withEnd_ $ symbol "]"
      pure (PatternArray (MkAnn file start end) pats)
    <|> do
      start <- tag file Constructor $ withStart_ $ symbol "["
      commit
      pats <- sepBy (tag file Constructor $ symbol ",") (patternElem file)
      rest <- optional (tag file Constructor (symbol "|") *> patternElem file)
      end  <- tag file Constructor $ withEnd_ $ symbol "]"
      let ann  = MkAnn file start end
          tail = fromMaybe (PatternConstr ann (MkId "Data.List.Nil") []) rest
          build : List Pattern -> Pattern
          build []        = tail
          build (p :: ps) = PatternConstr ann (MkId "Data.List.Cons") [p, build ps]
      pure (build pats)
    <|> do
      (start, end, varId) <- tag file Local $ withBounds idLower
      pure (PatternVar (MkAnn file start end) (MkId varId))

-- Nat | BinNat | BinInt | BinPos | BinRat
preferredNum : IndentInfo => FileName -> Rule PreferredNum
preferredNum file = idUpper >>= \case
  "Nat" => pure Nat
  "BinNat" => pure BinNat
  "BinInt" => pure BinInt
  "BinPos" => pure BinPos
  "BinRat" => pure BinRat
  "Ternary" => pure Ternary
  "Int" => pure PrimInt
  _ => fail "Illegal num type"

usingIdList : IndentInfo => FileName -> Rule (List (Ann, Id), Maybe PreferredNum)
usingIdList file = do
  tag file Keyword (symbol "[")
  qualifications <- sepBy
     (tag file Keyword (symbol ","))
     (do
         (s, e, x) <- withBounds (MkId <$> (tag file Constructor idUpperQualified <|> idLowerQualified))
         pure (MkAnn file s e, x))
  optPreferredNum <- optional (tag file Keyword (symbol "|") *> tag file Keyword (preferredNum file))
  tag file Keyword (symbol "]")
  pure (qualifications, optPreferredNum)

-- A single element of a let block.  Carrying name information for same-name
-- binding groups (multi-clause local functions) vs. opaque structural desugars.
data LetPart : Type where
  -- Named function clause: let f pat... = rhs
  LPNamed  : Ann -> VarId -> List Pattern -> Tm -> LetPart
  -- Structural destructuring already desugared to Tm->Tm (tuple/array/list/ctor)
  LPStruct : (Tm -> Tm) -> LetPart

-- Fold a list of LetParts into a term.  Consecutive LPNamed entries with the
-- same name are merged into a single TmLet (multi-clause local function).
letPartsToTm : List LetPart -> Tm -> Tm
letPartsToTm [] body = body
letPartsToTm (LPStruct f :: rest) body = f (letPartsToTm rest body)
letPartsToTm (LPNamed ann name pats rhs :: rest) body =
  let (group, remaining) = span (\lp => case lp of
                                    LPNamed _ n _ _ => n == name
                                    LPStruct _       => False) rest
      extra = mapMaybe (\lp => case lp of
                                  LPNamed a n p r => Just (MkBind a n p r)
                                  LPStruct _       => Nothing) group
      binds = MkBind ann name pats rhs :: extra
  in TmLet ann binds (letPartsToTm remaining body)

mutual
  letSingleBinding : IndentInfo -> FileName -> Rule LetPart
  letSingleBinding indent file = do
    (start, bindId) <- tag file Local $ withStart idLower
    patterns <- many (pattern file)
    tag file Keyword $ symbol "="
    (end, rhs) <- withEnd (term file)
    let ann = MkAnn file start end
    pure (LPNamed ann (MkId bindId) patterns rhs)

  letBinding : IndentInfo -> FileName -> Rule LetPart
  letBinding indent file =
    -- Tuple destructuring: { pattern, ... } = rhs  (Ext 1: full patterns allowed)
    -- Desugars to: (\(p1, p2, ...) => body) rhs  via PatternTuple in TmAbs position
    (do
      start <- tag file Keyword $ withStart_ $ symbol "{"
      commit
      pats <- sepBy (tag file Keyword $ symbol ",") (pattern file)
      tag file Keyword $ symbol "}"
      tag file Keyword $ symbol "="
      (end, rhs) <- withEnd (term file)
      let pann = MkAnn file start end
      pure (LPStruct (\body => TmApp emptyAnn (TmAbs emptyAnn (PatternTuple pann pats) body) rhs)))
    -- Array destructuring: #[ pattern, ... ] = rhs  (Ext 1: full patterns allowed)
    <|> (do
      start <- withStart_ $ symbol "#["
      commit
      pats <- sepBy (symbol ",") (pattern file)
      symbol "]"
      tag file Keyword $ symbol "="
      (end, rhs) <- withEnd (term file)
      let pann = MkAnn file start end
      pure (LPStruct (\body => TmApp emptyAnn (TmAbs emptyAnn (PatternArray pann pats) body) rhs)))
    -- List destructuring: [ pattern, ... ] = rhs  or  [ pattern, ... | pattern ] = rhs
    -- (Ext 1: full patterns in element positions)
    <|> (do
      start   <- tag file Constructor $ withStart_ $ symbol "["
      commit
      pats    <- sepBy (tag file Constructor $ symbol ",") (patternElem file)
      restPat <- optional (tag file Constructor (symbol "|") *> patternElem file)
      tag file Constructor $ symbol "]"
      tag file Keyword $ symbol "="
      (end, rhs) <- withEnd (term file)
      let pann = MkAnn file start end
          tail = fromMaybe (PatternConstr pann (MkId "Data.List.Nil") []) restPat
          build : List Pattern -> Pattern
          build []        = tail
          build (p :: ps) = PatternConstr pann (MkId "Data.List.Cons") [p, build ps]
      pure (LPStruct (\body => TmApp emptyAnn (TmAbs emptyAnn (build pats) body) rhs)))
    -- Ext 4: Constructor pattern binding — let Ctor args = rhs
    -- Desugars to TmApp (TmAbs (PatternConstr ...) body) rhs, mirroring tuple destructuring.
    -- Partial by design: crashes at runtime on a mismatch.
    <|> (do
      (start, end, constrId, pats) <- withBounds [| (,) (tag file Constructor idUpperQualified) (many (pattern file)) |]
      tag file Keyword $ symbol "="
      commit
      (rhsEnd, rhs) <- withEnd (term file)
      let ann = MkAnn file start rhsEnd
          p   = PatternConstr (MkAnn file start end) (MkId constrId) pats
      pure (LPStruct (\body => TmApp ann (TmAbs ann p body) rhs)))
    -- Normal / function-style binding
    <|> letSingleBinding indent file

  caseExpression : IndentInfo -> FileName -> Rule CaseExpression
  caseExpression indent file = do
    (start, p) <- withStart (patternCase file)
    tag file Keyword $ symbol "=>"
    (end, body) <- withEnd (term file)
    pure (MkCase (MkAnn file start end) p body)

  doLet : IndentInfo => FileName -> Rule DoClause
  doLet file = do
    start <- tag file Keyword $ withStart_ (keyword "let")
    commit
    x <- tag file Local idLower
    tag file Keyword $ symbol "="
    commit
    (end, body) <- withEnd $ term file
    let ann = MkAnn file start end
    pure (DoLet ann (MkId x) body)

  doBinder : IndentInfo => FileName -> Rule DoClause
  doBinder file = do
    (start, x) <- tag file Local $ withStart idLower
    tag file Keyword $ symbol "<-"
    commit
    (end, body) <- withEnd $ term file
    let ann = MkAnn file start end
    pure (DoBinder ann (MkId x) body)

  doExpr : IndentInfo => FileName -> Rule DoClause
  doExpr file = withBounds (term file) <&> \(start, end, t) => DoExpr (MkAnn file start end) t

  doClause : IndentInfo => FileName -> Rule DoClause
  doClause file = doLet file <|> doBinder file <|> doExpr file

  validateDoBlock : FileName -> Ann -> SnocList DoClause -> DoClause -> List DoClause -> Rule DoBlock
  validateDoBlock file ann0 acc (DoBinder {}) [] = fail "Last expression in a do-block can't be a binder"
  validateDoBlock file ann0 acc (DoLet {}) [] = fail "Last expression in a do-block can't be a let"
  validateDoBlock file ann0 acc (DoExpr ann t) [] = pure $ MkDoBlock ann0 (cast acc) (ann, t)
  validateDoBlock file ann0 acc clause (x :: xs) = validateDoBlock file ann0 (acc :< clause) x xs

  -- t{5} ::= !t{≥5}
  -- t{0} ::= if t then t else t
  --        | using [x̄] t
  --        | case t of ...
  -- f $ g $ x
  sterm : IndentInfo => FileName -> Rule Tm
  sterm file = do
      start <- withStart_ (tag file Keyword $ keyword "if")
      commit
      condition <- term file
      tag file Keyword $ keyword "then"
      commit
      positive <- term file
      tag file Keyword $ keyword "else"
      commit
      (end, negative) <- withEnd (term file)
      pure (TmIf (MkAnn file start end) condition positive negative)
    <|> do
      start <- tag file Keyword $ withStart_ (keyword "let")
      commit
      parts <- do
        innerIndent <- tabulate
        ps <- some $ do
          ensureIndent innerIndent
          letBinding innerIndent file
        pure (forget ps)
      tag file Keyword $ keyword "in"
      (end, body) <- withEnd (term file)
      pure (letPartsToTm parts body)
    <|> do
      start <- tag file Keyword $ withStart_ (keyword "do")
      commit
      (end, clauses) <- do innerIndent <- tabulate; withEnd $ some $ do
        ensureIndent innerIndent
        doClause @{innerIndent} file
      doBlock <- validateDoBlock file (MkAnn file start end) [<] (head clauses) (tail clauses)
      pure (TmDo (MkAnn file start end) doBlock)
    <|> do
      start <- tag file Keyword $ withStart_ (keyword "using")
      commit
      (ids, optPreferredNum) <- usingIdList file
      (end, scope) <- withEnd (term file)
      pure (TmUsing (MkAnn file start end) ids optPreferredNum scope)
    <|> do
      start <- tag file Keyword $ withStart_ (keyword "case")
      commit
      tm <- term file
      tag file Keyword $ keyword "of"
      (end, cases) <- do innerIndent <- tabulate; withEnd $ some $ do
        ensureIndent innerIndent
        caseExpression innerIndent file -- FIX: For "empty" data type the list of cases can be empty
      pure (TmCase (MkAnn file start end) tm (forget cases))
    <|> do
      start <- tag file Keyword $ withStart_ $ symbol "\\"
      commit
      args <- some (pattern file)
      tag file Keyword $ symbol "."
      (end, body) <- withEnd $ term file
      let ann = MkAnn file start end
      let lambdas = foldr (\e, b => TmAbs ann e b) body args
      pure lambdas
    <|> do
          start <- tag file Constructor $ withStart_ $ symbol "{"
          commit
          tms <- sepBy (tag file Constructor $ symbol ",") (term file)
          end <- tag file Constructor $ withEnd_ $ symbol "}"
          let combine : List Tm -> LMTuple
              combine [] = MkLMUnit
              combine (t :: ts) = MkLMTuple t (combine ts)
              ann = MkAnn file start end
          pure $ TmTuple ann (combine tms)
    <|> do
          start <- tag file Keyword $ withStart_ $ symbol "[|"
          commit
          inner <- term file
          end <- tag file Keyword $ withEnd_ $ symbol "|]"
          pure (TmIdiom (MkAnn file start end) inner)
    <|> do
          start <- withStart_ $ symbol "#["
          commit
          tms <- sepBy (symbol ",") (term file)
          end <- withEnd_ $ symbol "]"
          let combine : List Tm -> LMArray
              combine [] = MkLMEmpty
              combine (t :: ts) = MkLMArray t (combine ts)
              ann = MkAnn file start end
          pure $ TmArray ann (combine tms)
    <|> do
      start <- tag file Keyword $ withStart_ $ symbol "("
      fst ::: tms <- sepBy1 (tag file Keyword $ symbol ",") (term file)
      end <- tag file Keyword $ withEnd_ $ symbol ")"
      pure $ foldr
        (\ele, acc =>
          TmApp --FIXME: Sometimes "(", "," and ")" shall be annotated as Constructor
            (annotationTm ele )
            (TmApp (annotationTm ele)
            (TmConstr (annotationTm ele) (MkId "Pair") Nothing Nothing) ele) acc
        )
        fst
        tms
    <|> do
          start <- tag file Constructor $ withStart_ $ symbol "["
          commit
          tms  <- sepBy (tag file Constructor $ symbol ",") (term file)
          rest <- optional (tag file Constructor (symbol "|") *> term file)
          end  <- tag file Constructor $ withEnd_ $ symbol "]"
          let ann  = MkAnn file start end
              tail = fromMaybe (TmConstr ann (MkId "Data.List.Nil") Nothing Nothing) rest
              combine : Ann -> List Tm -> Tm
              combine ann [] = tail
              combine ann (t :: ts) =
                TmApp
                  ann
                  (TmApp
                    ann
                    (TmConstr ann (MkId "Data.List.Cons") Nothing Nothing)
                    t
                  )
                  (combine ann ts)
          pure (combine ann tms)
    <|> do
      start <- tag file Keyword $ withStart_ $ symbol "!"
      commit
      (end, inner) <- withEnd (sterm file)
      pure (TmBang (MkAnn file start end) inner)
    <|> do
      (start, end, n) <- tag file Function $ withBounds (do
        symbol "'"
        commit
        intParser)
      pure (TmSelect (MkAnn file start end) (cast n))
    <|> do
      (start, end, n) <- withBounds (do
        symbol "#"
        commit
        intParser)
      pure (TmPick (MkAnn file start end) (cast n))
    <|> do
      (start, end, cid) <- tag file Constructor $ withBounds idUpperQualified
      pure (TmConstr (MkAnn file start end) (MkId cid) Nothing Nothing)
    <|> do
      (start, end, var) <- withBounds idLowerQualified
      pure (TmVar (MkAnn file start end) (MkId var))
    <|> do
      (start, end, p) <- tag file Function $ withBounds primOp
      pure (TmPrim (MkAnn file start end) p)
    <|> do
      (start, end, var) <- tag file Hole $ withBounds idHole
      pure (TmHole (MkAnn file start end) (MkId var))
    <|> do
      (start, end, lit) <- tag file Constructor $ withBounds literal
      pure (TmLiteral (MkAnn file start end) lit emptyLid)

  public export
  appterm : IndentInfo => FileName -> Rule Tm
  appterm file = do
    (start, end, sterms) <- withBounds $ some (sterm file)
    pure (mkApp (MkAnn file start end) (forget sterms))
  where mkApp : Ann -> List Tm -> Tm
        mkApp ann [t] = t
        mkApp ann (hd :: tl) = foldl (\acc, e => TmApp ann acc e) hd tl
        mkApp ann [] = assert_total $ error ("Parser>>appterm: impossible" ++ show ann)

  public export
  term : IndentInfo => FileName -> Rule Tm
  term file = do
    (start, end, h ::: t) <- withBounds $ sepBy1 (tag file Keyword (symbol "$")) (appterm file)
    pure (mkApp (MkAnn file start end) h t)
  where mkApp : Ann -> Tm -> List Tm -> Tm
        mkApp ann h [] = h
        mkApp ann h (t :: ts) = TmApp ann h (mkApp ann t ts)


constrDecl : IndentInfo => FileName -> Rule Constr
constrDecl file = do
  (start, end, constrId, typeExprs) <- withBounds [| (,) (tag file Constructor idUpper) (many (typeExprNested file)) |]
  pure (MkConstr (MkAnn file start end) (MkId constrId) typeExprs)

continueDataDecl : IndentInfo => (Int, Int) -> FileName -> Rule DataDecl
continueDataDecl start file = do
  (start, end, dataId, typeVars, (), constr) <- withBounds [|
    (,,,)
      (tag file TypeConstructor idUpper)
      (many (tag file TypeVar idLower))
      (tag file Keyword $ symbol "=")
      (sepBy (tag file Keyword $ symbol "|") (constrDecl file))
  |]
  pure (MkDataDecl (MkAnn file start end) (MkId dataId) (map MkId typeVars) constr)

dataDecl : IndentInfo => FileName -> Rule DataDecl
dataDecl file = do
  start <- location
  col <- column
  tag file Keyword $ keyword "data"
  commit
  continueDataDecl @{MkIndentInfo col} start file

usingDecl : IndentInfo => FileName -> Rule Decl
usingDecl file = do
  start <- location
  col <- column
  tag file Keyword $ keyword "using"
  commit
  (end, ids, optPreferredNum) <- withEnd $ usingIdList @{MkIndentInfo col} file
  pure (MkUsing (MkAnn file start end) ids optPreferredNum)

funType : IndentInfo => FileName -> Rule Ty
funType file = do
    tag file Keyword $ symbol ":"
    commit
    texpr <- typeExpr file
    pure texpr

funDecl : IndentInfo => FileName -> String -> Rule Binding
funDecl file funName = do
    start <- location
    p <- many (pattern file)
    tag file Keyword $ symbol "="
    commit
    (end, body) <- withEnd $ term file
    -- Ext 3: optional where clause — desugars to let ... in body
    mbWhere <- optional $ do
      keyword "where"
      commit
      innerIndent <- tabulate
      ps <- some $ do
        ensureIndent innerIndent
        letBinding innerIndent file
      pure (forget ps)
    let finalBody = case mbWhere of
          Nothing    => body
          Just parts => letPartsToTm parts body
    pure (MkBind (MkAnn file start end) (MkId funName) p finalBody)

mutual
  continueMutual : IndentInfo => FilePos -> FileName -> Rule Decl
  continueMutual start file = do
    (end, decls) <- withEnd $
      some (do ensureIndent %search; parseDecl file)
    pure $ MkMutual (MkAnn file start end) (forget decls)

  parseDecl : IndentInfo => FileName -> Rule Decl
  parseDecl file = do
        (start, end, d) <- withBounds (dataDecl file)
        pure (MkData (MkAnn file start end) d)
    <|> usingDecl file
    <|> do
        start <- location
        funName <- tag file Function idLower
        commit
        mbT <- optional (withEnd (funType file))
        case mbT of
          Nothing => do
            (end, bind) <- withEnd (funDecl file funName)
            pure (MkFunc (MkAnn file start end) (Just (bindingArity bind)) Nothing bind)
          Just (tyEnd, type') => do
            mbClause <- optional $ do
              ensureIndent %search
              funName2 <- tag file Function idLower
              (end2, bind) <- withEnd (funDecl file funName2)
              if getIdString bind == funName
                then pure (end2, bind)
                else fail ("unmatching names " ++ funName ++ " " ++ getIdString bind)
            case mbClause of
              Just (end2, bind) =>
                pure (MkFunc (MkAnn file start end2) (Just (bindingArity bind)) (Just type') bind)
              Nothing =>
                pure (MkFuncType (MkAnn file start tyEnd) (MkId funName) type')
    <|> do -- Parse mutual block here
        start <- tag file Keyword $ withStart_ $ keyword "mutual"
        commit
        indent <- tabulate
        continueMutual @{indent} start file

parseImport : FileName -> Rule Import
parseImport file = do
  let %hint
      indentInfo : IndentInfo
      indentInfo = noIndent
  ensureIndent noIndent
  start <- location
  tag file Keyword $ keyword "import"
  commit
  (end, ids) <- tag file Namespace $ withEnd (sepBy1 (symbol ".") idUpper)
  pure (MkImport (MkAnn file start end) (MkNamespace ids))

parseModule : FileName -> Rule Namespace
parseModule file = do
  let %hint
      indentInfo : IndentInfo
      indentInfo = noIndent
  ensureIndent noIndent
  tag file Keyword $ keyword "module"
  (end, ids) <- tag file Namespace $ withEnd $ sepBy1 (symbol ".") idUpper
  pure (MkNamespace ids)

export
moduleParser : FileName -> Rule Module
moduleParser file = do
  (start, end, mod, imps, decls) <- withBounds [|
    (,,)
      (parseModule file)
      (many (parseImport file))
      (
        [] <$ eof
      <|>
        many (ensureIndent noIndent >> parseDecl @{noIndent} file)
      )
  |]
  pure (MkModule (MkAnn file start end) mod imps decls)
