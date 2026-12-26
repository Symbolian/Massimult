module StringReverseBench

%default total

-- `reverse` on a String (the translator's `__Idris.strReverse`, issue 303),
-- timed: the decimal numerals of 1 .. 20000 run together (88,894 characters),
-- reversed ten times. The answer is the length and the first 16 characters.

digits : Nat -> String
digits n = concat (map show [1 .. n])

revTimes : Nat -> String -> String
revTimes Z s = s
revTimes (S k) s = revTimes k (reverse s)

main : IO (Int, String)
main = let r = revTimes 10 (digits 20000) in pure (cast (length r), substr 0 16 r)
