module StdioChars

import System.File

-- `getChar` and `getLine` take turns on one stdin, as on a C stream: three characters,
-- the rest of their line, a line by `fGetLine` (which keeps its '\n'), then characters
-- to the end of the input, which has no '\n' at its end: there `getChar` gives 255 and
-- `fEOF stdin` turns true. The input is ASCII, so native Idris, which reads bytes,
-- prints the same.
chars : Nat -> IO (List Int)
chars 0 = pure []
chars (S k) = do
  c <- getChar
  if ord c == 255 then pure [255] else (ord c ::) <$> chars k

main : IO Int
main = do
  a <- getChar
  b <- getChar
  c <- getChar
  rest <- getLine
  putStrLn (show (map ord [a, b, c]) ++ " then " ++ show rest)
  Right l2 <- fGetLine stdin
    | Left e => pure 1
  putStrLn ("fGetLine: " ++ show l2)
  e1 <- fEOF stdin
  cs <- chars 20
  e2 <- fEOF stdin
  putStrLn (show cs ++ ", end of input " ++ show e1 ++ " then " ++ show e2)
  pure (cast (length cs))
