module StdioEcho

-- `getLine` returns "" at end of input, as on Idris's own backends, so an empty line
-- and the end of input both end the loop. `l` is read twice and must be fired once:
-- a second fire would swallow the next line. The result is the number of lines.
echo : Int -> IO Int
echo n = do
  l <- getLine
  if l == ""
     then pure n
     else do
       putStr (show n ++ "> ")
       putStrLn (l ++ "/" ++ l)
       echo (n + 1)

main : IO Int
main = do
  putStrLn "begin"
  n <- echo 0
  -- the same effect twice, from the same token, must fire twice
  putStr "-"
  putStr "-"
  putChar 'e'
  putStrLn "nd"
  pure n
