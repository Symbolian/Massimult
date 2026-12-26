module StringCasts

import Data.List

%default total

-- Casts from String to a number and `reverse` on a String (issue 303). The
-- inputs are in lists, so Idris cannot fold the casts away at compile time.
-- `cast` reads like Chez's `string->number`: a string that is no numeral is 0,
-- an inexact numeral is truncated toward zero, a ratio is its exact quotient.

ints : List String
ints = ["42", "-17", "+5", "3.9", "-3.9", "1e3", "7/2", "-7/2", "abc", "", " 7"]

integers : List String
integers = ["123456789012", "-9000000000", "12abc"]

doubles : List String
doubles = ["2.5", "-0.125", "1e-3", "10", "1/4", "x"]

texts : List String
texts = ["", "a", "ab", "héllo, wörld"]

-- 390 code points, longer than the 128 that `reverse` copies one at a time, so
-- the halving runs too and splits between multi-byte code points.
long : String
long = concat (replicate 30 "héllo, wörld ")

main : IO (List Int, List Integer, List Double, List String, (Int, String, Bool))
main = pure ( map cast ints
            , map cast integers
            , map cast doubles
            , map reverse texts
            , let r = reverse long in (cast (length r), substr 0 26 r, reverse r == long)
            )
