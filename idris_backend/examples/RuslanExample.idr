module RuslanExample

data MyUnit = MkMyUnit

data MyPair a b = MkMyPair a b

data MyTriple a b c = MkMyTriple a b c

data MyChoise = U | P | T

Ty : MyChoise -> Type
Ty U = MyUnit
Ty P = MyPair MyUnit MyUnit
Ty T = MyTriple MyUnit (MyPair MyUnit MyUnit) MyUnit

-- Problem: impossible to type check in LambdaM
fill : (x : MyChoise) -> Ty x
fill U = MkMyUnit
fill P = MkMyPair MkMyUnit MkMyUnit
fill T = MkMyTriple MkMyUnit (MkMyPair MkMyUnit MkMyUnit) MkMyUnit

example : Ty T
example = fill T

-- Entry point used by the inspection backends.
main : IO (Ty T)
main = pure example
