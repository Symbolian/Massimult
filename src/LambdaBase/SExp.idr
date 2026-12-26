-- LambdaBase.SExp: reads a LambdaBase program written as S-expressions (.lbs)

module LambdaBase.SExp

import LambdaBase.Prim
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import LambdaBase.Lang
import Lib.Id

%default covering

-- The format: docs/lambdabase-language-manual (sections 3 to 6), designed in
-- docs/lambdabase-toolchain-concept §3. Version 2 has a module header
-- and imports; version 1, as the Idris 2 backend in idris_backend/named_ir_dump
-- writes it, is one flat program named by its main function's qualifier:
--
--   file   ::= (lambdabase 2 (module NAME) header* (func NAME term) ...)
--            | (lambdabase 1 (main NAME) (func NAME term) ...)
--   header ::= (import NAME)           another .lbs module, found by the loader
--            | (main NAME)             the entry, `<module>.main`; required in the
--                                      file given to the client, forbidden in an
--                                      imported module
--   term   ::= NAME                      variable
--            | (call NAME)               top-level function
--            | (lam (NAME ...) term)     nested abstraction
--            | (app term term ...)       left-nested application
--            | (y N) | (sel N)
--            | (tuple term ...)
--            | (inj NAME N term)         constructor NAME with index N
--            | (case term (alt TAG NAME term) ...)   TAG is a NAME or _
--            | (int N) | (double D) | (str "...") | (op NAME) | (world) | (hole NAME)
--
-- A NAME is a bare symbol or a string. `;` starts a comment. Strings use the
-- escapes \" \\ \n \t \r and \xHEX; (a code point). Function names are fully
-- qualified; the loader (LambdaBase.LoadFile) merges the modules into one table.

||| One parsed .lbs file. `calls` lists every `(call f)` with its line, for the
||| loader's check over the merged program.
public export
record LBModule where
  constructor MkLBModule
  name : Namespace
  imports : List (Nat, Namespace)
  main : Maybe (Nat, Id)
  functions : LBProgram
  calls : List (Nat, String)
  ||| `; %autopar` hint lines of the file, in order (the loader fills them in)
  pragmas : List String

data SExp = SAtom Nat String | SStr Nat String | SList Nat (List SExp)

lineOf : SExp -> Nat
lineOf (SAtom l _) = l
lineOf (SStr l _) = l
lineOf (SList l _) = l

-- *** Reading S-expressions

isDelimiter : Char -> Bool
isDelimiter c = isSpace c || c == '(' || c == ')' || c == '"' || c == ';'

hexValue : List Char -> Maybe Int
hexValue [] = Nothing
hexValue cs = foldl step (Just 0) cs
  where
  step : Maybe Int -> Char -> Maybe Int
  step acc c = do
    n <- acc
    d <- if isDigit c then Just (ord c - ord '0')
         else if c >= 'a' && c <= 'f' then Just (ord c - ord 'a' + 10)
         else if c >= 'A' && c <= 'F' then Just (ord c - ord 'A' + 10)
         else Nothing
    pure (n * 16 + d)

-- The string body after the opening quote: (contents, rest after the closing quote).
readString : Nat -> List Char -> SnocList Char -> Either String (String, List Char, Nat)
readString l [] acc = Left ("line " ++ show l ++ ": unterminated string")
readString l ('"' :: rest) acc = Right (pack (cast acc), rest, l)
readString l ('\\' :: 'x' :: rest) acc =
  let (digits, rest') = break (== ';') rest in
  case (hexValue digits, rest') of
    (Just n, ';' :: rest'') => readString l rest'' (acc :< chr n)
    _ => Left ("line " ++ show l ++ ": bad \\x escape")
readString l ('\\' :: c :: rest) acc =
  case c of
    '"' => readString l rest (acc :< '"')
    '\\' => readString l rest (acc :< '\\')
    'n' => readString l rest (acc :< '\n')
    't' => readString l rest (acc :< '\t')
    'r' => readString l rest (acc :< '\r')
    _ => Left ("line " ++ show l ++ ": unknown escape \\" ++ singleton c)
readString l (c :: rest) acc = readString (if c == '\n' then S l else l) rest (acc :< c)

-- Whitespace and comments, counting lines.
skip : Nat -> List Char -> (Nat, List Char)
skip l ('\n' :: rest) = skip (S l) rest
skip l (';' :: rest) = skip l (dropWhile (/= '\n') rest)
skip l cs@(c :: rest) = if isSpace c then skip l rest else (l, cs)
skip l [] = (l, [])

mutual
  -- One expression, after skipping whitespace and comments.
  readExp : Nat -> List Char -> Either String (SExp, List Char, Nat)
  readExp l0 cs0 =
    let (l, cs) = skip l0 cs0 in
    case cs of
      [] => Left "unexpected end of file"
      '(' :: rest => do
        (xs, rest', l') <- readList l rest [<]
        pure (SList l xs, rest', l')
      ')' :: _ => Left ("line " ++ show l ++ ": unexpected )")
      '"' :: rest => do
        (s, rest', l') <- readString l rest [<]
        pure (SStr l s, rest', l')
      _ => let (name, rest') = break isDelimiter cs in Right (SAtom l (pack name), rest', l)

  -- List elements up to and including the closing parenthesis.
  readList : Nat -> List Char -> SnocList SExp -> Either String (List SExp, List Char, Nat)
  readList l0 cs0 acc =
    let (l, cs) = skip l0 cs0 in
    case cs of
      [] => Left ("line " ++ show l ++ ": missing )")
      ')' :: rest => Right (cast acc, rest, l)
      _ => do
        (x, rest', l') <- readExp l cs
        readList l' rest' (acc :< x)

-- Only whitespace and comments may follow the top-level expression.
atEnd : List Char -> Bool
atEnd = null . snd . skip 0

-- The decimal numeral of a double. A subnormal one is shown with the number of its
-- significant bits behind a bar (5e-324|1): the digits before the bar read back as the
-- same double, since its neighbours lie one unit of that precision apart.
numeral : Double -> String
numeral d = pack (takeWhile (/= '|') (unpack (show d)))

-- A double that has no decimal numeral, as the 16 hex digits of its 64 bits.
specialBits : Double -> Maybe String
specialBits d =
  if d /= d then Just "7ff8000000000000"
  else if d == 1.0 / 0.0 then Just "7ff0000000000000"
  else if d == -1.0 / 0.0 then Just "fff0000000000000"
  else Nothing

hexInteger : List Char -> Maybe Integer
hexInteger [] = Nothing
hexInteger cs = foldl step (Just 0) cs
  where
  step : Maybe Integer -> Char -> Maybe Integer
  step acc c = do
    n <- acc
    d <- hexValue [c]
    pure (n * 16 + cast d)

-- The double of 64 bits (IEEE 754 binary64).
doubleOfBits : Integer -> Double
doubleOfBits bits =
  let sign : Double = if bits >= 9223372036854775808 then -1.0 else 1.0
      e = (bits `div` 4503599627370496) `mod` 2048
      m = bits `mod` 4503599627370496
  in if e == 2047 then (if m == 0 then sign / 0.0 else 0.0 / 0.0)
     else if e == 0 then sign * cast m * pow 2.0 (-1074.0)
     else sign * (1.0 + cast m / 4503599627370496.0) * pow 2.0 (cast (e - 1023))

-- *** S-expressions to LambdaBase

err : SExp -> String -> Either String a
err e msg = Left ("line " ++ show (lineOf e) ++ ": " ++ msg)

name : SExp -> Either String Id
name (SAtom _ s) = Right (MkId s)
name (SStr _ s) = Right (MkId s)
name e = err e "expected a name"

number : SExp -> Either String Nat
number e@(SAtom _ s) = maybe (err e ("expected a number, got " ++ s)) Right (parsePositive s)
number e = err e "expected a number"

prim : SExp -> Either String Prim
prim e@(SList _ [SAtom _ "int", SAtom _ n]) =
  maybe (err e ("bad integer " ++ n)) (Right . mkPrimInt) (parseInteger n)
prim e@(SList _ [SAtom _ "double", SAtom _ d]) =
  -- `parseDouble` only checks the form: its value loses the sign of -0.5 and -0.0 (it
  -- adds the fraction to a whole part of 0). Chez's reader, `cast`, rounds correctly.
  maybe (err e ("bad double " ++ d)) (const (Right (MkPrimDouble (cast d)))) (parseDouble d)
prim e@(SList _ [SAtom _ "double-bits", SAtom _ h]) =
  maybe (err e ("bad double bits " ++ h)) (Right . MkPrimDouble . doubleOfBits) (hexInteger (unpack h))
-- a handle of an evaluation, as a value may hold one: it names nothing outside its run
prim e@(SList _ [SAtom _ "handle", SAtom _ kind, SAtom _ n]) =
  case (kind, parseInteger {a = Int} n) of
    ("port", Just i) => Right (MkPrimPort i)
    ("socket", Just i) => Right (MkPrimSocket i)
    ("chan", Just i) => Right (MkPrimChan i)
    _ => err e "unknown handle"
prim (SList _ [SAtom _ "str", SStr _ s]) = Right (MkPrimStr s)
prim (SList _ [SAtom _ "world"]) = Right MkPrimWorld
prim (SList _ [SAtom _ "hole", n]) = MkPrimHole <$> name n
prim e@(SList _ [SAtom _ "op", SAtom _ o]) =
  maybe (err e ("unknown primitive operation " ++ o)) Right (getPrimOp o)
prim e = err e "unknown form"

mutual
  term : SExp -> Either String LBTm
  term e@(SAtom _ _) = LVar <$> name e
  term e@(SStr _ _) = LVar <$> name e
  term (SList _ [SAtom _ "call", f]) = LCall <$> name f
  term (SList _ [SAtom _ "lam", SList _ xs, body]) =
    [| mkLAbs (traverse name xs) (term body) |]
  term (SList _ (SAtom _ "app" :: f :: args)) =
    [| app (term f) (traverse term args) |]
  term (SList _ [SAtom _ "y", n]) = LY <$> number n
  term (SList _ [SAtom _ "sel", n]) = LSelect <$> number n
  term (SList _ (SAtom _ "tuple" :: ts)) = LTuple . LBTuple.fromList <$> traverse term ts
  term (SList _ [SAtom _ "inj", c, n, t]) = [| LInj (name c) (number n) (term t) |]
  term (SList _ (SAtom _ "case" :: s :: alts)) =
    [| LCase (term s) (LBBranch.fromList <$> traverse alt alts) |]
  term e = LPrim <$> prim e

  alt : SExp -> Either String (Maybe Id, Id, LBTm)
  alt (SList _ [SAtom _ "alt", t, v, rhs]) = [| (\c, x, r => (c, x, r)) (tag t) (name v) (term rhs) |]
    where
    tag : SExp -> Either String (Maybe Id)
    tag (SAtom _ "_") = Right Nothing
    tag t' = Just <$> name t'
  alt e = err e "expected (alt TAG NAME term)"

function : SExp -> Either String LBFunc
function (SList _ [SAtom _ "func", f, body]) = [| MkFunc (name f) (term body) |]
function e = err e "expected (func NAME term)"

mainModuleOf : SExp -> Id -> Either String Namespace
mainModuleOf e mainId =
  case splitQualified mainId of
    (q :: qs, "main") => Right (MkNamespace (q ::: qs))
    _ => err e ("the main function must be a qualified name ending in .main, got " ++ show mainId)

namespaceOf : SExp -> Either String Namespace
namespaceOf e = do
  MkId s <- name e
  case split (== '.') s of
    q ::: qs => if any (== "") (q :: qs) then err e ("bad module name " ++ s)
                                         else Right (MkNamespace (q ::: qs))

-- Every (call NAME) in a function body, with its line. A `lam`'s parameter list
-- is skipped: it holds names, not terms.
callsIn : SExp -> List (Nat, String)
callsIn (SList l [SAtom _ "call", SAtom _ f]) = [(l, f)]
callsIn (SList l [SAtom _ "call", SStr _ f]) = [(l, f)]
callsIn (SList _ [SAtom _ "lam", _, body]) = callsIn body
callsIn (SList _ xs) = concatMap callsIn xs
callsIn _ = []

-- The headers and functions of a version 2 module, in any order.
headers : Namespace -> List SExp -> Either String LBModule
headers ns = go (MkLBModule ns [] Nothing [] [] [])
  where
    go : LBModule -> List SExp -> Either String LBModule
    go m [] = Right ({ imports $= reverse, functions $= reverse, calls $= reverse } m)
    go m (e@(SList l [SAtom _ "import", n]) :: rest) = do
      ns' <- namespaceOf n
      go ({ imports $= ((l, ns') ::) } m) rest
    go m (e@(SList l [SAtom _ "main", n]) :: rest) = do
      mainId <- name n
      when (isJust m.main) (err e "main declared twice")
      when (mainId /= withQualifiers ns (MkId "main"))
           (err e ("the main function must be " ++ show (withQualifiers ns (MkId "main")) ++ ", got " ++ show mainId))
      go ({ main := Just (l, mainId) } m) rest
    go m (e@(SList _ (SAtom _ "func" :: _)) :: rest) = do
      f <- function e
      go ({ functions $= (f ::), calls $= (reverse (callsIn e) ++) } m) rest
    go m (e :: _) = err e "expected (import NAME), (main NAME) or (func NAME term)"

||| Parse the contents of a .lbs file: one module, not yet checked against its
||| imports (that is the loader's work).
export
parseLBModule : String -> Either String LBModule
parseLBModule src = do
  (top, rest, _) <- readExp 1 (unpack src)
  if not (atEnd rest) then Left "text after the program" else pure ()
  case top of
    SList _ (SAtom _ "lambdabase" :: SAtom _ "1" :: mainDecl@(SList l [SAtom _ "main", m]) :: funcs) => do
      mainId <- name m
      ns <- mainModuleOf mainDecl mainId
      prog <- traverse function funcs
      pure (MkLBModule ns [] (Just (l, mainId)) prog (concatMap callsIn funcs) [])
    SList _ (SAtom _ "lambdabase" :: SAtom _ "2" :: SList _ [SAtom _ "module", m] :: rest) => do
      ns <- namespaceOf m
      headers ns rest
    SList _ (SAtom _ "lambdabase" :: SAtom _ "2" :: e :: _) => err e "expected (module NAME)"
    SList _ (SAtom _ "lambdabase" :: v :: _) => err v "unsupported format version (expected 1 or 2)"
    e => err e "expected (lambdabase 2 (module NAME) ...) or (lambdabase 1 (main NAME) ...)"

||| The function names defined twice in a program.
export
duplicateFunctions : LBProgram -> List Id
duplicateFunctions prog =
  let names = map (\(MkFunc f _) => f) prog in nub (names \\ nub names)

||| The first `(call f)` of `calls` whose `f` the program does not define.
export
undefinedCall : LBProgram -> List (Nat, String) -> Maybe (Nat, String)
undefinedCall prog calls =
  let names = map (\(MkFunc f _) => show f) prog
  in find (\(_, f) => not (elem f names)) calls

-- *** Writing S-expressions (version 2)

-- A name that the reader would not take back as one bare atom is written as a string.
atomOrStr : String -> SExp
atomOrStr s = if s == "" || any isDelimiter (unpack s) then SStr 0 s else SAtom 0 s

escapeStr : String -> String
escapeStr = concatMap esc . unpack
  where
    esc : Char -> String
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\t' = "\\t"
    esc '\r' = "\\r"
    esc c = if ord c < 32 then "\\x" ++ hex (ord c) ++ ";" else singleton c
      where
        digit : Int -> Char
        digit d = if d < 10 then chr (ord '0' + d) else chr (ord 'a' + d - 10)
        hex : Int -> String
        hex n = if n < 16 then singleton (digit n) else hex (n `div` 16) ++ singleton (digit (n `mod` 16))

list : String -> List SExp -> SExp
list tag xs = SList 0 (SAtom 0 tag :: xs)

nat : Nat -> SExp
nat n = SAtom 0 (show n)

-- The inverse of `getPrimOp`: the surface name of a primitive operation.
primOpName : Prim -> Maybe String
primOpName p = find (\n => getPrimOp n == Just p) prims

mutual
  toSExp : LBTm -> Either String SExp
  toSExp (LVar x) = Right (atomOrStr (show x))
  toSExp (LCall f) = Right (list "call" [atomOrStr (show f)])
  toSExp t@(LAbs _ _) =
    case decodeAbs t of
      Just (xs, body) => (\b => list "lam" [SList 0 (map (atomOrStr . show) xs), b]) <$> toSExp body
      Nothing => Left "impossible: an abstraction without variables"
  toSExp t@(LApp _ _) =
    let (f, args) = spine t [] in
    (\f', args' => list "app" (f' :: args')) <$> toSExp f <*> traverse toSExp args
  toSExp (LY n) = Right (list "y" [nat n])
  toSExp (LSelect n) = Right (list "sel" [nat n])
  toSExp (LTuple ts) = list "tuple" <$> traverse toSExp (LBTuple.toList ts)
  toSExp (LInj c n t) = (\t' => list "inj" [atomOrStr (show c), nat n, t']) <$> toSExp t
  toSExp (LCase s brs) = (\s', alts => list "case" (s' :: alts)) <$> toSExp s <*> branches brs
  toSExp (LPrim p) = primSExp p

  spine : LBTm -> List LBTm -> (LBTm, List LBTm)
  spine (LApp f a) args = spine f (a :: args)
  spine f args = (f, args)

  branches : LBBranches -> Either String (List SExp)
  branches MkLBNoBranches = Right []
  branches (MkLBBranches tag x rhs rest) = do
    rhs' <- toSExp rhs
    rest' <- branches rest
    pure (list "alt" [maybe (SAtom 0 "_") (atomOrStr . show) tag, atomOrStr (show x), rhs'] :: rest')

  primSExp : Prim -> Either String SExp
  primSExp (MkPrimInt i) = Right (list "int" [SAtom 0 (show i)])
  primSExp (MkPrimDouble d) = Right (case specialBits d of
                                       Just bits => list "double-bits" [SAtom 0 bits]
                                       Nothing => list "double" [SAtom 0 (numeral d)])
  primSExp (MkPrimPort h) = Right (list "handle" [SAtom 0 "port", SAtom 0 (show h)])
  primSExp (MkPrimSocket h) = Right (list "handle" [SAtom 0 "socket", SAtom 0 (show h)])
  primSExp (MkPrimChan h) = Right (list "handle" [SAtom 0 "chan", SAtom 0 (show h)])
  primSExp (MkPrimStr s) = Right (list "str" [SStr 0 s])
  primSExp MkPrimWorld = Right (list "world" [])
  primSExp (MkPrimHole h) = Right (list "hole" [atomOrStr (show h)])
  primSExp (MkPrimY n) = Right (list "y" [SAtom 0 (show n)])
  primSExp (MkPrimSelect n) = Right (list "sel" [SAtom 0 (show n)])
  primSExp MkPrimUnit = Right (list "tuple" [])
  primSExp p = maybe (Left ("cannot write the primitive " ++ show p)) (\n => Right (list "op" [SAtom 0 n])) (primOpName p)

-- One line when it fits in `width` from `indent`, else the head on the first line and
-- each element on its own, two deeper; the reader skips the layout.
render : Nat -> SExp -> String
render indent e =
  let flat = renderFlat e in
  if indent + length flat <= width then flat else
    case e of
      SList _ (x :: xs) =>
        let inner = indent + 2 in
        "(" ++ renderFlat x ++ concatMap (\y => "\n" ++ replicate inner ' ' ++ render inner y) xs ++ ")"
      _ => flat
  where
    width : Nat
    width = 100
    renderFlat : SExp -> String
    renderFlat (SAtom _ s) = s
    renderFlat (SStr _ s) = "\"" ++ escapeStr s ++ "\""
    renderFlat (SList _ xs) = "(" ++ concat (intersperse " " (map renderFlat xs)) ++ ")"

||| The text of a module in format version 2; Left names a term it cannot write.
export
writeLBModule : LBModule -> Either String String
writeLBModule m = do
  funcs <- traverse (\(MkFunc f body) => (\b => list "func" [atomOrStr (show f), b]) <$> toSExp body) m.functions
  let imports : List SExp = map (\(_, ns) => list "import" [SAtom 0 (show ns)]) m.imports
      mainDecl : List SExp = case m.main of
                               Just (_, mainId) => [list "main" [atomOrStr (show mainId)]]
                               Nothing => []
      header : List SExp = list "module" [SAtom 0 (show m.name)] :: imports ++ mainDecl
  -- the hint lines first, as the comments the loader reads them from
  pure (concatMap (\h => "; %autopar " ++ h ++ "\n") m.pragmas
        ++ "(lambdabase 2" ++ concatMap (\x => "\n  " ++ render 2 x) (header ++ funcs) ++ ")\n")

-- The text of an expression without layout, in pieces: a deep value stays linear.
flat : SExp -> List String -> List String
flat (SAtom _ s) rest = s :: rest
flat (SStr _ s) rest = "\"" :: escapeStr s :: "\"" :: rest
flat (SList _ xs) rest = "(" :: go xs (")" :: rest)
  where
    go : List SExp -> List String -> List String
    go [] r = r
    go [x] r = flat x r
    go (x :: ys) r = flat x (" " :: go ys r)

||| A term as text on one line: the form in which a value travels. Left names a term it
||| cannot write.
export
writeTerm : LBTm -> Either String String
writeTerm t = (\e => fastConcat (flat e ["\n"])) <$> toSExp t

||| The term of a text that holds one term and nothing else.
export
readTerm : String -> Either String LBTm
readTerm src = do
  (e, rest, _) <- readExp 1 (unpack src)
  if atEnd rest then term e else Left "more than one term"

||| The text of a module with every function on one line: the form in which a program
||| travels. The layout of `writeLBModule` costs time that grows with the square of a
||| term's depth (a unary number of some thousands takes minutes); this one is linear.
export
writeLBModuleFlat : LBModule -> Either String String
writeLBModuleFlat m = do
  funcs <- traverse (\(MkFunc f body) => (\b => list "func" [atomOrStr (show f), b]) <$> toSExp body) m.functions
  let imports : List SExp = map (\(_, ns) => list "import" [SAtom 0 (show ns)]) m.imports
      mainDecl : List SExp = case m.main of
                               Just (_, mainId) => [list "main" [atomOrStr (show mainId)]]
                               Nothing => []
      header : List SExp = list "module" [SAtom 0 (show m.name)] :: imports ++ mainDecl
  pure (fastConcat (map (\h => "; %autopar " ++ h ++ "\n") m.pragmas
                    ++ "(lambdabase 2" :: foldr (\x, rest => "\n  " :: flat x rest) [")\n"] (header ++ funcs)))
