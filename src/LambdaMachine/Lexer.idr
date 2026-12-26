-- LambdaMachine.Lexer.lidr: Lexer for LambdaMachine

module LambdaMachine.Lexer

import LambdaBase.Prim
import Data.List
import Data.String
import LambdaMachine.SemanticToken
import Lib.Control.St
import Lib.Directory
import Text.Bounded
import Text.Lexer

import Data.List
import Data.String

import Text.Bounded
import Text.Lexer
%default total

public export
data Token = Ident String
           | Filename String
           | Symbol String
           | Hole String
           | Keyword String
           | Prim String
           | Comment String
           | Space String
           | IntLiteral Integer
           | DoubleLiteral Double
           | StrLiteral String
           | CrashLiteral String

export
Show Token where
  show (Ident x)   = "identifier " ++ x
  show (Filename x) = "filename " ++ x
  show (Symbol x)  = "symbol " ++ x
  show (Hole x)  = "hole " ++ x
  show (Keyword x) = "keyword " ++ x
  show (Prim x) = "prim " ++ x
  show (IntLiteral x) = "intLiteral " ++ show x
  show (DoubleLiteral x) = "doubleLiteral " ++ show x
  show (StrLiteral x) = "strLiteral " ++ x
  show (CrashLiteral x) = "*Crash" ++ show x
  show (Comment x) = "comment [" ++ x ++ "] "
  show (Space _) = "spaces"

export
ident : Lexer
ident = pred startIdent <+> many (pred validIdent)
  where
   startIdent : Char -> Bool
   startIdent '_' = True
   startIdent x = isAlpha x

   validIdent : Char -> Bool
   validIdent '_' = True
   validIdent '\'' = True
   validIdent x = isAlphaNum x

export
-- TODO : Not be so liberal
filenameLex : Lexer
filenameLex = some (pred (\x => not (isSpace x)))

export
hole : Lexer
hole = is '?' <+> ident

export
comment : Lexer
comment
   =  is '-' <+> is '-'                  -- comment opener
  <+> many (is '-') <+> reject (is '}')  -- not a closing delimiter
  <+> many (isNot '\n')                  -- till the end of line

||| Reserved words
export
keywords : List String
keywords = ["data", "let", "in", "do", "using", "if", "then", "else", "case", "of", "import", "module", "mutual", "where"]

export
symbolString : String
symbolString = ",;.:()<>{}[]=|\\*'-/#!$"

doubleLex : Lexer
doubleLex = digits <+> is '.' <+> digits <+> opt (oneOf "eE" <+> opt (oneOf "+-") <+> digits)

export
rawTokens : TokenMap Token
rawTokens =
   [(comment, Comment),
    -- Doubles need digits on BOTH sides of the dot (never `.5`/`3.`), optional
    -- exponent. Must precede the digits rules: the lexer is first-match-wins.
    -- The rule guarantees well-formedness, so `cast` (Chez's correctly rounded
    -- reader) is safe here.
    (doubleLex, \x => DoubleLiteral (cast x)),
    (is '-' <+> doubleLex, \x => DoubleLiteral (cast x)),
    (digits, \x => IntLiteral (cast x)),
    (is '-' <+> digits, \x => IntLiteral (cast x)),
    (stringLit, \x => StrLiteral (stripQuotes x)),
    -- The lexeme includes the *Crash prefix; drop up to the opening quote
    -- before stripping (plain stripQuotes would keep `Crash "` in the message).
    (exact "*Crash" <+> spaces <+> stringLit, \x => CrashLiteral (stripQuotes (pack (dropWhile (/= '"') (unpack x))))),
    (exact "=>", Symbol),
    (exact "->", Symbol),
    (exact "<-", Symbol),
    (exact "#[", Symbol),
    (exact "[|", Symbol),
    (exact "|]", Symbol),
    (oneOf symbolString, Symbol),
    (spaces, Space),
    (hole, Hole),
    (ident, \x => if x `elem` keywords
                    then Keyword x
                      else if x `elem` prims
                        then Prim x
                        else Ident x),
    (filenameLex, Filename )                    ]

  where
    stripQuotes : String -> String
    -- ASSUMPTION! Only total because we know we're getting quoted strings.
    stripQuotes = assert_total (strTail . reverse . strTail . reverse)

||| Decode the minimal escape set \\ \" \n \t; any other backslash sequence is
||| Nothing (the parser's literal rule turns that into a parse error). A bare
||| trailing backslash cannot occur: stringLit always consumes the escaped char.
export
unescape : String -> Maybe String
unescape s = pack <$> go (unpack s)
  where
    go : List Char -> Maybe (List Char)
    go [] = Just []
    go ('\\' :: '\\' :: rest) = ('\\' ::) <$> go rest
    go ('\\' :: '"'  :: rest) = ('"'  ::) <$> go rest
    go ('\\' :: 'n'  :: rest) = ('\n' ::) <$> go rest
    go ('\\' :: 't'  :: rest) = ('\t' ::) <$> go rest
    go ('\\' :: _) = Nothing
    go (c :: rest) = (c ::) <$> go rest

export
lmLex : String -> Either (Int, Int, String) (FileName -> SnocList (SemanticToken), List (WithBounds Token))
lmLex str =
  case lexTo (const False) rawTokens str of
       (tokenData, (l, c, "")) =>
         let (toks, _) = St.List.for_ tokenData tagComment (const [<]) in
         Right (toks, filter (useful . val) tokenData)
       (_, fail) => Left fail
    where
      useful : Token -> Bool
      useful (Comment _) = False
      useful (Space _)   = False
      useful _ = True

      tagComment : WithBounds Token -> St (FileName -> SnocList SemanticToken) ()
      tagComment (MkBounded (Comment _) _ bounds) =
        update (\f, file => f file :< MkSemanticToken file (bounds.startLine, bounds.startCol) (bounds.endLine, bounds.endCol) Comment)
      tagComment _ = St.unit

export
testLex : String -> String
testLex inp =
  case lmLex inp of
    Right (_, td) => unlines (map (\ d => show d) td)
    Left error => show error
