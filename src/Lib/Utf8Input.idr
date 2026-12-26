module Lib.Utf8Input

-- One code point from a stream, for prim_getChar and prim_readChar
-- (primitive-semantics-spec, Standard IO and File IO): the Idris engines read their own
-- stdin and their ports with it, and the client reads its stdin with it for an engine
-- that runs elsewhere.

import Lib.CStdio
import System.File

%default covering

||| What reading one code point finds. `BadUtf8` is a byte that cannot start a
||| sequence, a sequence the stream cuts short, a continuation byte out of range, an
||| overlong form, a surrogate or a code point past U+10FFFF; the bytes read up to the
||| first bad one are consumed.
public export
data CharRead = CodePoint Int | EndOfInput | ReadError | BadUtf8

||| One code point of `f`, decoded from UTF-8 a byte at a time. Reading the stream's own
||| buffer (`readByte`) leaves its end-of-file flag where a line read would (`fEOF`), and
||| lets `prim_getChar` and `prim_getLine` take turns on one stdin as on a C stream.
export
readCodePoint : File -> IO CharRead
readCodePoint f = do
  b <- readByte f
  if b < 0 then ended EndOfInput
    else if b < 128 then pure (CodePoint b)                  -- 0xxxxxxx
    else if b >= 194 && b <= 223 then more 1 (b - 192) 128   -- 110xxxxx, not C0/C1
    else if b >= 224 && b <= 239 then more 2 (b - 224) 2048  -- 1110xxxx
    else if b >= 240 && b <= 244 then more 3 (b - 240) 65536 -- 11110xxx, to F4
    else pure BadUtf8
  where
  -- a byte that is not there: `atEnd` at the end of the stream, a read error otherwise
  ended : CharRead -> IO CharRead
  ended atEnd = do
    err <- streamError f
    pure (if err then ReadError else atEnd)

  -- `k` continuation bytes onto `cp`; `lo` is the least code point of this length
  more : Nat -> Int -> Int -> IO CharRead
  more Z cp lo =
    pure (if cp < lo || (cp >= 55296 && cp <= 57343) || cp > 1114111 then BadUtf8 else CodePoint cp)
  more (S k) cp lo = do
    c <- readByte f
    if c < 0 then ended BadUtf8
      else if c >= 128 && c <= 191 then more k (cp * 64 + (c - 128)) lo else pure BadUtf8
