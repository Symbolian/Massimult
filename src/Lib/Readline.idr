module Lib.Readline

import Data.List
import Data.String

%foreign "C:idrisrl_readline,libidrisreadline"
prim__readline : String -> PrimIO (Ptr String)

%foreign "C:idrisrl_add_history,libidrisreadline"
prim__addHistory : String -> PrimIO ()

%foreign "C:idrisrl_free,libidrisreadline"
prim__freeStr : Ptr String -> PrimIO ()

%foreign "C:idrisrl_set_completer,libidrisreadline"
prim__setCompleter : (String -> String -> PrimIO String) -> PrimIO ()

%foreign "C:idrisrl_stifle_history,libidrisreadline"
prim__stifleHistory : Int -> PrimIO ()

%foreign "C:idrisrl_read_history,libidrisreadline"
prim__readHistory : String -> PrimIO ()

%foreign "C:idrisrl_write_history,libidrisreadline"
prim__writeHistory : String -> PrimIO ()

%foreign "C:isatty,libc"
prim__isatty : Int -> PrimIO Int

||| True when stdin is an interactive terminal.
export
stdinIsTerminal : HasIO io => io Bool
stdinIsTerminal = (/= 0) <$> primIO (prim__isatty 0)

||| Read a line using GNU readline.  Returns Nothing on EOF (Ctrl-D).
export
readline : HasIO io => String -> io (Maybe String)
readline prompt = do
  p <- primIO $ prim__readline prompt
  if prim__nullPtr p /= 0
    then pure Nothing
    else do
      let s = prim__getString p
      primIO $ prim__freeStr p
      pure (Just s)

||| Add a line to the readline history buffer.
export
addHistory : HasIO io => String -> io ()
addHistory s = primIO $ prim__addHistory s

||| Install the Tab-completion callback, once per process (the Chez FFI locks
||| every registered callback): the text before the cursor and the word under
||| it in, the candidates that replace that word out.
export
setCompleter : HasIO io => (String -> String -> IO (List String)) -> io ()
setCompleter f = primIO $ prim__setCompleter (\l, w => toPrim (unlines <$> f l w))

||| Limit the in-memory history list to at most `n` entries.
export
stifleHistory : HasIO io => Int -> io ()
stifleHistory n = primIO $ prim__stifleHistory n

||| Load history from a file (silently ignored if the file does not exist).
export
loadHistory : HasIO io => String -> io ()
loadHistory path = primIO $ prim__readHistory path

||| Persist the current in-memory history to a file.
export
saveHistory : HasIO io => String -> io ()
saveHistory path = primIO $ prim__writeHistory path
