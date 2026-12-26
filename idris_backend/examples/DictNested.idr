-- Issue 317: parameterised instances. The dictionary at the call site is built
-- by applying an instance function to another dictionary: `Ord (List Int)`
-- from `Ord Int`, `Eq (Maybe Int)` from `Eq Int`.
module DictNested

%default covering

downFrom : Int -> List Int
downFrom n = if n <= 0 then [] else n :: downFrom (n - 1)

insert : Ord a => a -> List a -> List a
insert x [] = [x]
insert x (y :: ys) = if x <= y then x :: y :: ys else y :: insert x ys

isort : Ord a => List a -> List a
isort = foldr insert []

count : Eq a => a -> List a -> Int
count x [] = 0
count x (y :: ys) = if x == y then 1 + count x ys else count x ys

pairs : List Int -> List (List Int)
pairs = map (\k => [mod k 7, mod k 5])

opts : List Int -> List (Maybe Int)
opts = map (\k => if mod k 3 == 0 then Nothing else Just (mod k 4))

main : IO (Int, Int)
main = pure (count [0, 0] (isort (pairs (downFrom 120))), count (Just 1) (opts (downFrom 3000)))
