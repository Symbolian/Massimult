-- Lib.Other : Collection of code which don't belong anywhere else

module Lib.Other

import Data.Bits
import Data.String

import Debug.Trace
%default covering

||| Terminate the program after printing a user-specified error message.
||| @ message The error to print
||| Doesn't make the function not covering, as it shall be used for impossible cases
export
error : (message : String) -> a
error message = assert_total $ idris_crash message

-- | Divides x by y, returning the smallest integer strictly greater than x/y
--   if there is any remainder, otherwise returns the quotient.
export
divUp : Eq a => Integral a => a -> a -> a
divUp x y =
  let q = div x y
      r = mod x y
  in if r /= 0 then q + 1 else q

export
absurdEqSym : Uninhabited (a = b) => Not (b = a)
absurdEqSym prf = uninhabited (sym prf)

||| concatMap for lists in linear time. The Prelude's `foldMap` over a List folds from the left
||| and every step copies the list built so far: a 64 KiB string literal took 5 s to encode.
export
concatMapL : (a -> List b) -> List a -> List b
concatMapL f xs = go [] xs
  where
    push : List b -> List b -> List b
    push acc [] = acc
    push acc (y :: ys) = push (y :: acc) ys

    go : List b -> List a -> List b
    go acc [] = reverse acc
    go acc (x :: rest) = go (push acc (f x)) rest

||| concat for lists in linear time (concatMapL).
export
concatL : List (List a) -> List a
concatL = concatMapL id

||| `show` on a String, in linear time, with the same text. The Prelude's
||| prepends each escaped character to the rest of the string, copying it:
||| quadratic, 13 s for a string of 400000 characters.
export
showStringLit : String -> String
showStringLit s = fastConcat ("\"" :: go (unpack s))
  where
    -- a character as `show` on a String writes it, without the `\&` below
    lit : Char -> String
    lit '"' = "\\\""
    lit '\\' = "\\\\"
    lit c = if c >= ' ' && c < '\DEL' then singleton c
              else let q = show c in substr 1 (length q `minus` 2) q

    -- the Prelude's `\&` after an escape that the next character would extend
    protect : Char -> List Char -> Bool
    protect c (d :: _) = (c > '\DEL' && isDigit d) || (c == '\SO' && d == 'H')
    protect _ [] = False

    go : List Char -> List String
    go [] = ["\""]
    go (c :: cs) = lit c :: (if protect c cs then "\\&" :: go cs else go cs)
