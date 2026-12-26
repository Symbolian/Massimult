module StdinNumbers

-- Reads numbers from stdin, one per line, until end of input: `cast` from String, as
-- Idris has it (Chez's `string->number`; a string that is no numeral is 0).

sumLines : Int -> Double -> IO (Int, Double)
sumLines n d = do
  l <- getLine
  if l == ""
    then pure (n, d)
    else do
      let i = the Int (cast l)
          x = the Double (cast l)
      putStrLn ("[" ++ l ++ "] Int " ++ show i ++ ", Double " ++ show x)
      sumLines (n + i) (d + x)

main : IO Int
main = do
  (n, d) <- sumLines 0 0
  putStrLn ("sums: " ++ show n ++ " and " ++ show d)
  pure n
