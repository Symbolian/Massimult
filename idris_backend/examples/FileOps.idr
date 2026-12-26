module FileOps

import System.File

-- `System.File` on Massimult's file primitives: a whole file written and read back, an
-- append, a handle read by characters and then line by line to its end, and the errors
-- a program checks for. It writes `scratch_file_ops.txt` in the working directory and
-- removes it again.
linesOf : File -> IO (List String)
linesOf h = do
  False <- fEOF h
    | True => pure []
  Right l <- fGetLine h
    | Left e => pure ["error: " ++ show e]
  (l ::) <$> linesOf h

main : IO Int
main = do
  let path = "scratch_file_ops.txt"
  Right () <- writeFile path "first\nsécond\nlast"
    | Left e => do putStrLn (show e); pure 1
  Right s <- readFile path
    | Left e => do putStrLn (show e); pure 2
  putStrLn (show s)
  Right () <- appendFile path " line\nappended\n"
    | Left e => do putStrLn (show e); pure 3
  Right h <- openFile path Read
    | Left e => do putStrLn (show e); pure 4
  Right c <- fGetChar h
    | Left e => pure 5
  Right cs <- fGetChars h 4
    | Left e => pure 6
  ls <- linesOf h
  closeFile h
  putStrLn (show (ord c) ++ " " ++ show cs ++ " " ++ show ls)
  there <- exists path
  Right () <- removeFile path
    | Left e => do putStrLn (show e); pure 7
  gone <- exists path
  Left e1 <- openFile path Read
    | Right _ => pure 8
  Left e2 <- removeFile path
    | Right _ => pure 9
  putStrLn (show there ++ " " ++ show gone ++ " " ++ show e1 ++ ", " ++ show e2)
  pure 0
