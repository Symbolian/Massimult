module LSP.Log

import LSP.Configuration
import LSP.Ref
import LSP.Utils
import Language.LSP.Severity
import System
import System.Directory
import System.File
import System.Path

||| Logs a string with the provided severity level.
export
log : Ref LSPConf LSPConfiguration => Severity -> String -> IO ()
log severity msg = do
  logHandle <- gets LSPConf logHandle
  Right () <- fPutStrLn logHandle "LOG \{show severity}: \{msg}"
    | Left err =>
        die "Error in fPutStrLn while writing to the log file: \{show err}"
  fflush logHandle

export
logD : Ref LSPConf LSPConfiguration => String -> IO ()
logD = log Debug

export
logI : Ref LSPConf LSPConfiguration => String -> IO ()
logI = log Info

export
logW : Ref LSPConf LSPConfiguration => String -> IO ()
logW = log Warning

export
logE : Ref LSPConf LSPConfiguration => String -> IO ()
logE = log Error

export
logC : Ref LSPConf LSPConfiguration => String -> IO ()
logC = log Critical

||| Changes the log file location, if possible.
export covering
changeLogFile : Ref LSPConf LSPConfiguration => String -> IO ()
changeLogFile fname = do
  let True = isAbsolute fname
    | False => logE "Unable to change log file location: \{fname} is not an absolute path"
  whenJust (parent fname) $ \dir => do
    Right _ <- mkdirAll dir
      | Left err => logE "Unable to create directory \{dir}: \{show err}"
    logD "Created new directory \{dir} for log file \{fname}"
  Right handle <- openFile fname Append
    | Left err => logE "Unable to updated log file location \{fname}: \{show err}"
  update LSPConf {logHandle := handle}
  logI "Log file location updated to \{fname}"

