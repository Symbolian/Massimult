module WordFreq

import Data.List
import Data.SortedMap
import Data.String

-- Reads text to the end of input, then prints the most frequent words.

readAll : List String -> IO (List String)
readAll acc = do
  l <- getLine
  if l == "" then pure (reverse acc) else readAll (l :: acc)

clean : String -> String
clean = pack . filter isAlpha . unpack . toLower

count : List String -> SortedMap String Int
count = foldl (\m, w => insert w (maybe 1 (+ 1) (lookup w m)) m) empty

main : IO Int
main = do
  ls <- readAll []
  let ws = filter (/= "") (map clean (concatMap words ls))
      top = take 5 (sortBy (\(a, x), (b, y) => compare y x <+> compare a b) (SortedMap.toList (count ws)))
  for_ top (\(w, n) => putStrLn (w ++ " " ++ show n))
  putStrLn (show (length ws) ++ " words, " ++ show (length (SortedMap.toList (count ws))) ++ " distinct")
  pure (cast (length ls))
