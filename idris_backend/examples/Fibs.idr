module Fibs

%default total

fibs : Stream Integer
fibs = go 0 1
  where
  go : Integer -> Integer -> Stream Integer
  go a b = a :: go b (a + b)

main : IO (List Integer)
main = pure (take 15 fibs)
