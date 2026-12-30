module Lib.BuildId

import Data.List
import Data.Maybe
import Data.String
import System
import System.File

%default covering

-- Which build a program is. tools/build-id.sh writes the file `build-id` beside the
-- program's libraries when it is built: the commit and its date. The launcher of a built
-- program names that directory in IDRIS2_INC_SRC. The id is shown, never compared: what
-- two programs can do with each other is a matter of the levels they name.

||| The build's id, "" when the program does not know it.
export
buildId : IO String
buildId = do
  Just dir <- getEnv "IDRIS2_INC_SRC"
    | Nothing => pure ""
  Right text <- readFile (dir ++ "/build-id")
    | Left _ => pure ""
  pure (trim (fromMaybe "" (head' (lines text))))
