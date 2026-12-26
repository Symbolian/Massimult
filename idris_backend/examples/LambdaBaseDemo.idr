module LambdaBaseDemo

import BinPos
import Data.List

%default total

-- Exercises the lambda-base codegen beyond OnePlusOne: recursion over a user
-- data type, mutual recursion, Nat (compiled to Integer by Idris), Int
-- arithmetic and Euclidean div/mod, Prelude lists and interfaces, and strings.

data Tree = Leaf | Node Tree Int Tree

insert : Int -> Tree -> Tree
insert x Leaf = Node Leaf x Leaf
insert x t@(Node l y r) =
  if x < y then Node (insert x l) y r
  else if x > y then Node l y (insert x r)
  else t

inorder : Tree -> List Int
inorder Leaf = []
inorder (Node l x r) = inorder l ++ x :: inorder r

mutual
  isEven : Nat -> Bool
  isEven Z = True
  isEven (S k) = isOdd k

  isOdd : Nat -> Bool
  isOdd Z = False
  isOdd (S k) = isEven k

-- Ten as a positive binary number: O (I (O U)).
ten : BinPos
ten = foldl plus U (replicate 9 U)

main : IO (List Int, Int, (Int, Int), Bool, String, BinPos)
main = pure ( inorder (foldr insert Leaf [5, 3, 8, 1, 4, 7, 9, 2, 6])
            , sum (map (\x => x * x) [1 .. 10])
            , ((-7) `div` 2, (-7) `mod` 2)
            , isEven 10
            , "n=" ++ show (the Int 42) ++ ", " ++ show (String.length "héllo")
            , ten
            )
