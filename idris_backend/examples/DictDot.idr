-- Issue 317: a dot product over a user interface `Ring`.
module DictDot

import Data.List

%default covering

interface Ring a where
  zero : a
  add : a -> a -> a
  mul : a -> a -> a

Ring Int where
  zero = 0
  add = (+)
  mul = (*)

upTo : Int -> List Int
upTo n = go n []
  where
    go : Int -> List Int -> List Int
    go k acc = if k <= 0 then acc else go (k - 1) (k :: acc)

dot : Ring a => List a -> List a -> a
dot (x :: xs) (y :: ys) = add (mul x y) (dot xs ys)
dot _ _ = zero

main : IO Int
main = pure (dot (upTo 2000) (upTo 2000))
