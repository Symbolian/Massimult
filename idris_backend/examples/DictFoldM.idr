-- Issue 317: `foldlM` over the `Monad Maybe` dictionary.
module DictFoldM

%default covering

upTo : Int -> List Int
upTo n = go n []
  where
    go : Int -> List Int -> List Int
    go k acc = if k <= 0 then acc else go (k - 1) (k :: acc)

step : Int -> Int -> Maybe Int
step acc x = if x < 0 then Nothing else Just (acc + x)

main : IO (Maybe Int)
main = pure (foldlM step 0 (upTo 2000))
