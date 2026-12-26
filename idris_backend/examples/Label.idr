module Label

%default total

data Tree a = Leaf | Node (Tree a) a (Tree a)

record St s a where
  constructor MkSt
  runSt : s -> (a, s)

Functor (St s) where
  map f (MkSt g) = MkSt (\s => let (x, s') = g s in (f x, s'))

Applicative (St s) where
  pure x = MkSt (\s => (x, s))
  MkSt f <*> MkSt g =
    MkSt (\s => let (h, s1) = f s in
                let (x, s2) = g s1 in (h x, s2))

Monad (St s) where
  MkSt g >>= k = MkSt (\s => let (x, s') = g s in runSt (k x) s')

fresh : St Int Int
fresh = MkSt (\n => (n, n + 1))

label : Tree a -> St Int (Tree (Int, a))
label Leaf = pure Leaf
label (Node l x r) = do
  l' <- label l
  n <- fresh
  r' <- label r
  pure (Node l' (n, x) r')

main : IO (Tree (Int, String))
main = pure (fst (runSt (label (Node (Node Leaf "a" Leaf) "b" (Node Leaf "c" Leaf))) 0))
