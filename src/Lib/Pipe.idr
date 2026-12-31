module Lib.Pipe

import Data.List

%foreign "C:lm_run_with_result,liblmipc"
prim__runWithResult : String -> PrimIO (Ptr String)

%foreign "C:lm_free_str,liblmipc"
prim__freeStr : Ptr String -> PrimIO ()

||| Fork the binary, pass --result-fd to it, drain the pipe concurrently,
||| wait for the child, and return the result string.
||| Returns Left if the C layer failed (pipe/fork/malloc).
export
runWithResult : HasIO io => String -> io (Either String String)
runWithResult cmd = do
  p <- primIO (prim__runWithResult cmd)
  if prim__nullAnyPtr (prim__forgetPtr p) /= 0
    then pure (Left "runWithResult: pipe, fork, or malloc failed")
    else do
      let s = prim__getString p
      primIO (prim__freeStr p)
      pure (Right s)

%foreign "C:lm_run_vector,liblmipc"
prim__runVector : String -> PrimIO Int

||| Run a program with its arguments as they are (no shell reads them), the standard
||| streams inherited, and wait for it: its exit status, 128 + the signal that ended it,
||| 127 when it could not be started, -1 when no child could be made.
export
runProgram : HasIO io => (program : String) -> (arguments : List String) -> io Int
runProgram program arguments =
  primIO (prim__runVector (fastConcat (intersperse "\x1f" (program :: arguments))))

%foreign "C:lm_file_mode,liblmipc"
prim__fileMode : String -> PrimIO Int

||| The permission bits of a file (as a number: 0o600 is 384); -1 when it is not there.
export
fileMode : HasIO io => (path : String) -> io Int
fileMode path = primIO (prim__fileMode path)

%foreign "C:lm_is_terminal,liblmipc"
prim__isTerminal : Int -> PrimIO Int

||| Whether a descriptor (0: the standard input) is a terminal.
export
isTerminal : HasIO io => (descriptor : Int) -> io Bool
isTerminal fd = (/= 0) <$> primIO (prim__isTerminal fd)

%foreign "C:lm_save_input,liblmipc"
prim__saveInput : String -> PrimIO Int

||| The standard input, read to its end, as a new file that only its owner reads: the
||| bytes as they come. False when the file could not be made or written.
export
saveInput : HasIO io => (path : String) -> io Bool
saveInput path = (== 0) <$> primIO (prim__saveInput path)

%foreign "C:lm_show_file,liblmipc"
prim__showFile : String -> PrimIO Int

||| The bytes of a file to the standard output, as they are; how many they were, 0 when
||| the file could not be read.
export
showFile : HasIO io => (path : String) -> io Integer
showFile path = (\n => if n < 0 then 0 else cast n) <$> primIO (prim__showFile path)

%foreign "C:lm_input_ready,liblmipc"
prim__inputReady : Int -> PrimIO Int

||| Whether the standard input has something to read within `ms` milliseconds: bytes, or
||| its end. To be asked before the first read, and then before each: the C stream holds
||| nothing back from the first call on.
export
inputReady : HasIO io => (ms : Int) -> io Bool
inputReady ms = (/= 0) <$> primIO (prim__inputReady ms)
