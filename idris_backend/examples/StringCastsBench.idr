module StringCastsBench

%default total

-- Casts from String to a number (`strToInt`, `strToDouble`, issue 303), timed:
-- 100000 integer numerals and 100000 decimal ones, each printed and read back.

ints : Nat -> List String
ints n = map (\i => show (cast {to = Int} i * 37 - 1000000)) [1 .. n]

decimals : Nat -> List String
decimals n = map (\i => show i ++ ".25") [1 .. n]

main : IO (Int, Double)
main = pure ( sum (map cast (ints 100000))
            , sum (map cast (decimals 100000))
            )
