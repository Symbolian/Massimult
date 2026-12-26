-- Issue 317: insertion sort over `Ord`, `isort = foldr insert []`: the
-- dictionary reaches `insert` through a partial application.
module DictSort

%default covering

downFrom : Int -> List Int
downFrom n = if n <= 0 then [] else n :: downFrom (n - 1)

insert : Ord a => a -> List a -> List a
insert x [] = [x]
insert x (y :: ys) = if x <= y then x :: y :: ys else y :: insert x ys

isort : Ord a => List a -> List a
isort = foldr insert []

main : IO (List Int)
main = pure (isort (downFrom 40))
