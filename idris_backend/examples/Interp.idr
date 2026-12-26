module Interp

%default total

data Ty = TInt | TBool

Val : Ty -> Type
Val TInt = Int
Val TBool = Bool

data Expr : Ty -> Type where
  Lit  : Int -> Expr TInt
  BLit : Bool -> Expr TBool
  Add  : Expr TInt -> Expr TInt -> Expr TInt
  Less : Expr TInt -> Expr TInt -> Expr TBool
  If   : Expr TBool -> Expr t -> Expr t -> Expr t

eval : Expr t -> Val t
eval (Lit n) = n
eval (BLit b) = b
eval (Add x y) = eval x + eval y
eval (Less x y) = eval x < eval y
eval (If c a b) = if eval c then eval a else eval b

main : IO (Int, Bool)
main = pure ( eval (If (Less (Lit 2) (Lit 3)) (Add (Lit 40) (Lit 2)) (Lit 0))
            , eval (Less (Lit 5) (Lit 1)) )
