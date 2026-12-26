module LSP.Utils

import System.File
import System.Path
import System.Directory
import System

import Me.Russoul.Text.Range
import Me.Russoul.Text.Position

import Language.LSP.Message

import LSP.Configuration
import LSP.Ref

||| Gets a specific component of a reference, using the supplied projection.
export
gets : {0 label : Type} -> (l : label) -> Ref l a => (a -> b) -> IO b
gets l f = f <$> get l

export
dirExists : String -> IO Bool
dirExists dir = do Right d <- openDir dir
                       | Left _ => pure False
                   closeDir d
                   pure True

-- Create subdirectories, if they don't exist
export
covering
mkdirAll : String -> IO (Either FileError ())
mkdirAll dir = if parse dir == emptyPath
                  then pure (Right ())
                  else do exist <- dirExists dir
                          if exist
                             then pure (Right ())
                             else do Right () <- case parent dir of
                                          Just parent => mkdirAll parent
                                          Nothing => pure (Right ())
                                        | err => pure err
                                     createDir dir

public export
dummyPosition : LSP.Message.Location.Position
dummyPosition = MkPosition 0 0

public export
dummyRange : Language.LSP.Message.Location.Range
dummyRange = MkRange dummyPosition dummyPosition

public export
Cast Me.Russoul.Text.Position.Position Language.LSP.Message.Location.Position where
  cast (MkPosition x y) = MkPosition x y

public export
Cast Me.Russoul.Text.Range.Range Language.LSP.Message.Location.Range where
  cast (MkRange start end) = MkRange (cast start) (cast end)

public export
Cast Language.LSP.Message.Location.Position Me.Russoul.Text.Position.Position where
  cast (MkPosition x y) = MkPosition x y

-- Positions --------------------------------------------------------------------------------

||| The UTF-16 column of a codepoint column on a line: a character past U+FFFF takes two units.
export
utf16Col : String -> Int -> Int
utf16Col line col = go 0 0 (unpack line)
  where
    go : Int -> Int -> List Char -> Int
    go i acc [] = acc + (col - i)
    go i acc (c :: cs) = if i >= col then acc else go (i + 1) (acc + (if ord c > 0xFFFF then 2 else 1)) cs

||| The codepoint column of a UTF-16 column; one inside a surrogate pair is its character's.
export
codepointCol : String -> Int -> Int
codepointCol line u = go 0 0 (unpack line)
  where
    go : Int -> Int -> List Char -> Int
    go i acc [] = i + (u - acc)
    go i acc (c :: cs) =
      let w = if ord c > 0xFFFF then 2 else 1
      in if acc + w > u then i else go (i + 1) (acc + w) cs

export
lineAt : List String -> Int -> String
lineAt [] _ = ""
lineAt (x :: xs) l = if l <= 0 then x else lineAt xs (l - 1)

||| A position from the client (UTF-16 columns, unless the server counts codepoints) as the
||| compiler's codepoint position, by the text of its line.
export
fromClient : SemanticTokenOffsetEncoding -> List String -> Language.LSP.Message.Location.Position
          -> Me.Russoul.Text.Position.Position
fromClient Codepoint _ p = cast p
fromClient UTF16 ls (MkPosition l c) = MkPosition l (codepointCol (lineAt ls l) c)

||| A compiler range as the client counts it; every range and position the server sends
||| goes through this or fromClient, the semantic tokens through utf16Col.
export
toClientRange : SemanticTokenOffsetEncoding -> List String -> Me.Russoul.Text.Range.Range
             -> Language.LSP.Message.Location.Range
toClientRange Codepoint _ r = cast r
toClientRange UTF16 ls (MkRange (MkPosition l0 c0) (MkPosition l1 c1)) =
  MkRange (MkPosition l0 (utf16Col (lineAt ls l0) c0)) (MkPosition l1 (utf16Col (lineAt ls l1) c1))

-- JSON -------------------------------------------------------------------------------------

||| JSON text with its \u escapes decoded to the characters, for Language.JSON, which misreads
||| lowercase hex digits and pairs no surrogates: a pair becomes its character, a lone surrogate
||| U+FFFD; a quote, a backslash and a control character stay escaped (uppercase hex).
export
decodeUnicodeEscapes : String -> String
decodeUnicodeEscapes s = pack (go (unpack s))
  where
    hexDigit : Char -> Maybe Int
    hexDigit c = if c >= '0' && c <= '9' then Just (ord c - ord '0')
                 else if c >= 'a' && c <= 'f' then Just (ord c - ord 'a' + 10)
                 else if c >= 'A' && c <= 'F' then Just (ord c - ord 'A' + 10)
                 else Nothing

    hex4 : List Char -> Maybe (Int, List Char)
    hex4 (a :: b :: c :: d :: rest) =
      case (hexDigit a, hexDigit b, hexDigit c, hexDigit d) of
        (Just w, Just x, Just y, Just z) => Just (((w * 16 + x) * 16 + y) * 16 + z, rest)
        _ => Nothing
    hex4 _ = Nothing

    upperHex : Int -> List Char
    upperHex n = map (\k => digit ((n `div` k) `mod` 16)) [4096, 256, 16, 1]
      where digit : Int -> Char
            digit d = if d < 10 then chr (ord '0' + d) else chr (ord 'A' + d - 10)

    go : List Char -> List Char
    go [] = []
    go ('\\' :: 'u' :: rest) = case hex4 rest of
      Nothing => '\\' :: 'u' :: go rest
      Just (hi, rest') =>
        if hi >= 0xD800 && hi <= 0xDBFF
          then case rest' of
                 ('\\' :: 'u' :: more) => case hex4 more of
                   Just (lo, rest'') =>
                     if lo >= 0xDC00 && lo <= 0xDFFF
                       then chr (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) :: go rest''
                       else '\xFFFD' :: go rest'
                   Nothing => '\xFFFD' :: go rest'
                 _ => '\xFFFD' :: go rest'
        else if hi >= 0xDC00 && hi <= 0xDFFF then '\xFFFD' :: go rest'
        else if hi < 0x20 || hi == 0x22 || hi == 0x5C then '\\' :: 'u' :: upperHex hi ++ go rest'
        else chr hi :: go rest'
    -- any other escape pair stays as it is, so an escaped backslash never starts a \u
    go ('\\' :: c :: rest) = '\\' :: c :: go rest
    go (c :: rest) = c :: go rest

