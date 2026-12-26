module StdioStderr

import System.File

-- stderr through `System.File`: `fPutStrLn stderr` writes with `prim__writeLine` on the
-- handle `prim__stderr`, which comes to `prim_putErr`; `stdout` is the same on
-- `prim_putStr`. The pool runs this twice, keeping only stdout and then only stderr, so
-- each line has to reach its own stream, in order.
main : IO Int
main = do
  putStrLn "out 1"
  Right () <- fPutStrLn stderr "err 1"
    | Left e => pure 1
  ignore $ fPutStr stdout "out 2\n"
  fflush stdout
  ignore $ fPutStrLn stderr "err 2"
  fflush stderr
  pure 0
