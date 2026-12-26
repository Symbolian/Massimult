module Lib.CStdio

-- The C calls behind every IO effect, as foreign procedures looked up once. The Chez
-- backend writes a `%foreign "C:..."` as `((foreign-procedure "name" ...) args)` inside
-- the function, so each call looks the symbol up again: on macOS a dyld search of every
-- loaded image, about 20 microseconds, which was most of what a `prim_getLine`,
-- `prim_putStr` or `fEOF` cost an engine of this process, and most of what the client spends on
-- a stdio request of an engine that runs elsewhere. Each definition here keeps its procedure on a
-- symbol's property list the first time it runs. They call the same C functions with the
-- same argument types as the base library's (`System.File`, `Network.FFI`), so they
-- behave exactly as those do, on the same streams and buffers.

import Data.Buffer
import System.File
import System.File.Types

%default covering

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:fgetc 'proc #f) (let ([f (foreign-procedure \"fgetc\" (void*) int)]) (putprop 'massimult-ffi:fgetc 'proc f) f)) p))"
prim__fgetc : FilePtr -> PrimIO Int

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:eof 'proc #f) (let ([f (foreign-procedure \"idris2_eof\" (void*) int)]) (putprop 'massimult-ffi:eof 'proc f) f)) p))"
prim__eof : FilePtr -> PrimIO Int

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:error 'proc #f) (let ([f (foreign-procedure \"idris2_fileError\" (void*) int)]) (putprop 'massimult-ffi:error 'proc f) f)) p))"
prim__error : FilePtr -> PrimIO Int

%foreign "scheme,chez:(lambda (p s) ((or (getprop 'massimult-ffi:writeLine 'proc #f) (let ([f (foreign-procedure \"idris2_writeLine\" (void* string) int)]) (putprop 'massimult-ffi:writeLine 'proc f) f)) p s))"
prim__writeLine : FilePtr -> String -> PrimIO Int

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:fflush 'proc #f) (let ([f (foreign-procedure \"fflush\" (void*) int)]) (putprop 'massimult-ffi:fflush 'proc f) f)) p))"
prim__flush : FilePtr -> PrimIO Int

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:readLine 'proc #f) (let ([f (foreign-procedure \"idris2_readLine\" (void*) void*)]) (putprop 'massimult-ffi:readLine 'proc f) f)) p))"
prim__readLine : FilePtr -> PrimIO AnyPtr

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:isNull 'proc #f) (let ([f (foreign-procedure \"idris2_isNull\" (void*) int)]) (putprop 'massimult-ffi:isNull 'proc f) f)) p))"
prim__isNull : AnyPtr -> PrimIO Int

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:getString 'proc #f) (let ([f (foreign-procedure \"idris2_getString\" (void*) string)]) (putprop 'massimult-ffi:getString 'proc f) f)) p))"
prim__getString : AnyPtr -> PrimIO String

%foreign "scheme,chez:(lambda (p) ((or (getprop 'massimult-ffi:free 'proc #f) (let ([f (foreign-procedure \"idris2_free\" (void*) void)]) (putprop 'massimult-ffi:free 'proc f) f)) p))"
prim__free : AnyPtr -> PrimIO ()

%foreign "scheme,chez:(lambda (s b n fl) ((or (getprop 'massimult-ffi:recv 'proc #f) (let ([f (foreign-procedure \"idrnet_recv_bytes\" (int u8* int int) int)]) (putprop 'massimult-ffi:recv 'proc f) f)) s b n fl))"
prim__recvBytes : Int -> Buffer -> Int -> Int -> PrimIO Int

%foreign "scheme,chez:(lambda (s b n fl) ((or (getprop 'massimult-ffi:send 'proc #f) (let ([f (foreign-procedure \"idrnet_send_bytes\" (int u8* int unsigned-32) int)]) (putprop 'massimult-ffi:send 'proc f) f)) s b n fl))"
prim__sendBytes : Int -> Buffer -> Int -> Int -> PrimIO Int

||| The next byte of `f` (0-255), or -1 at the end of the stream or on a read error,
||| which `streamError` tells apart. C's own fgetc: it reads the stream's buffer, as
||| `readLine` and `streamEof` do, so the three take turns on one stream.
export
readByte : File -> IO Int
readByte (FHandle p) = primIO (prim__fgetc p)

||| The stream's end-of-file flag (`fEOF`).
export
streamEof : File -> IO Bool
streamEof (FHandle p) = (/= 0) <$> primIO (prim__eof p)

||| The stream's error flag (`fileError`).
export
streamError : File -> IO Bool
streamError (FHandle p) = (/= 0) <$> primIO (prim__error p)

||| Writes `s` (`fPutStr`); `False` when the write failed.
export
writeString : File -> String -> IO Bool
writeString (FHandle p) s = (/= 0) <$> primIO (prim__writeLine p s)

||| `fflush`; a failure shows in the stream's error flag.
export
flushStream : File -> IO ()
flushStream (FHandle p) = ignore (primIO (prim__flush p))

||| The next line of `f` with its '\n' if it has one, "" at the end of the stream, as
||| `fGetLine` reads it (C's getline); `Nothing` on a read error.
export
readLine : File -> IO (Maybe String)
readLine h@(FHandle p) = do
  res <- primIO (prim__readLine p)
  null <- primIO (prim__isNull res)
  if null /= 0
    then do
      err <- streamError h
      pure (if err then Nothing else Just "")
    else do
      s <- primIO (prim__getString res)
      primIO (prim__free res)
      pure (Just s)

||| `recv` on the socket `fd` into `buf` (`Network.FFI.prim__idrnet_recv_bytes`).
export
recvBytes : Int -> Buffer -> Int -> Int -> IO Int
recvBytes fd buf n flags = primIO (prim__recvBytes fd buf n flags)

||| `send` from `buf` on the socket `fd` (`Network.FFI.prim__idrnet_send_bytes`).
export
sendBytes : Int -> Buffer -> Int -> Int -> IO Int
sendBytes fd buf n flags = primIO (prim__sendBytes fd buf n flags)
