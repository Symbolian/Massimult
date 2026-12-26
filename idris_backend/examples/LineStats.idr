module LineStats

import Control.Monad.State

-- Counts the lines and characters of stdin in a `StateT` over `IO`: every bind goes
-- through the transformer's dictionaries, and every effect through `lift`.

record Stats where
  constructor MkStats
  lines : Int
  chars : Int

step : String -> StateT Stats IO ()
step l = do
  modify { lines $= (+ 1), chars $= (+ cast (length l)) }
  s <- get
  when (s.lines `mod` 250 == 0) $
    lift (putStrLn (show s.lines ++ " lines, " ++ show s.chars ++ " chars"))

readAll : StateT Stats IO ()
readAll = do
  l <- lift getLine
  if l == "" then pure () else do
    step l
    readAll

main : IO Int
main = do
  (s, _) <- runStateT (MkStats 0 0) readAll
  putStrLn ("total: " ++ show s.lines ++ " lines, " ++ show s.chars ++ " chars")
  pure s.lines
