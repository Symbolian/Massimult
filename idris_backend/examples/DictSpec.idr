-- DictSort with `%spec` on the dictionary: Idris builds `_PE.PE_insert_<hash>` and
-- `_PE.PE_isort_<hash>` with `Ord Int` in place, and they case on `Bool`, so the
-- translator rebuilds their run-time trees with Idris's specialiser
-- (`IdrisLB.Enums`, docs/Idris2-to-LambdaBase.md 4.10). The `compare` puts an
-- `Ordering` on the way to the value.
module DictSpec

%default covering

%spec a, o
insert : (o : Ord a) => a -> List a -> List a
insert x [] = [x]
insert x (y :: ys) = if x <= y then x :: y :: ys else y :: insert x ys

%spec a, o
isort : (o : Ord a) => List a -> List a
isort = foldr insert []

downFrom : Int -> List Int
downFrom n = if n <= 0 then [] else n :: downFrom (n - 1)

main : IO (List Int)
main = pure (if compare (the Int 3) 4 == LT then isort (downFrom 40) else [])
