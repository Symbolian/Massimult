module BinPos

%default total

-- Positive binary numbers, least-significant bit outermost:
-- U = 1; O n = 2*n; I n = 2*n + 1.
-- Three constructors avoid Idris's special treatment of Nat-shaped types.
public export
data BinPos = O BinPos | I BinPos | U

public export
%noinline
successor : BinPos -> BinPos
successor U = O U
successor (O n) = I n
successor (I n) = O (successor n)

mutual
  public export
  %noinline
  plusF : BinPos -> BinPos -> BinPos
  plusF U U = O U
  plusF U (O b) = I b
  plusF U (I b) = O (successor b)
  plusF (O a) U = I a
  plusF (O a) (O b) = O (plusF a b)
  plusF (O a) (I b) = I (plusF a b)
  plusF (I a) U = O (successor a)
  plusF (I a) (O b) = I (plusF a b)
  plusF (I a) (I b) = O (plusT a b)

  public export
  %noinline
  plusT : BinPos -> BinPos -> BinPos
  plusT U U = I U
  plusT U (O b) = O (successor b)
  plusT U (I b) = I (successor b)
  plusT (O a) U = O (successor a)
  plusT (O a) (O b) = I (plusF a b)
  plusT (O a) (I b) = O (plusT a b)
  plusT (I a) U = I (successor a)
  plusT (I a) (O b) = O (plusT a b)
  plusT (I a) (I b) = I (plusT a b)

public export
%noinline
plus : BinPos -> BinPos -> BinPos
plus a b = plusF a b
