-- Issue 317: `sum` over the `Num Int` dictionary (and the Monoid it builds
-- from it). Specialisation should leave no dictionary at run time.
module DictSum

%default covering

upTo : Int -> List Int
upTo n = go n []
  where
    go : Int -> List Int -> List Int
    go k acc = if k <= 0 then acc else go (k - 1) (k :: acc)

main : IO Int
main = pure (sum (upTo 2000))
