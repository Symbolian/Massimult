module IntegerChecked

-- Integer under `--directive integer=checked`: the 64-bit Int, every overflow an
-- error. The first line stays in range, up to its edges. Then stdin names an
-- operation and gives an operand, read at run time so that nothing is folded at
-- compile time, and the operation leaves the range.

%default covering

fact : Integer -> Integer
fact n = if n <= 1 then 1 else n * fact (n - 1)

maxI, minI : Integer
maxI = 9223372036854775807
minI = negate maxI - 1

overflow : String -> Integer -> Integer
overflow "plus" n = n + 1
overflow "sub" n = n - 1
overflow "add" n = n + n
overflow "mul" n = n * n
overflow "neg" n = negate n
overflow "div" n = n `div` (n `div` n - 2)
overflow "fact" n = fact n
overflow _ n = n

main : IO ()
main = do
  putStrLn (show [ fact 20, maxI - 1 + 1, minI + 1 - 1, maxI * 1, minI * 1, minI `div` 1
                 , minI `mod` (-1), negate maxI, maxI `div` (-1), (-7) `div` 2, (-7) `mod` 2 ])
  op <- getLine
  v <- getLine
  putStrLn (show (overflow op (cast v)))
