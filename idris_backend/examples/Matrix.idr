module Matrix

import Data.Vect

%default total

Matrix : Nat -> Nat -> Type
Matrix n m = Vect n (Vect m Int)

dot : Vect n Int -> Vect n Int -> Int
dot xs ys = sum (zipWith (*) xs ys)

mmul : {p : Nat} -> Matrix n m -> Matrix m p -> Matrix n p
mmul a b = map (\row => map (dot row) (transpose b)) a

main : IO (Matrix 2 2)
main = pure (mmul [[1, 2], [3, 4]] [[5, 6], [7, 8]])
