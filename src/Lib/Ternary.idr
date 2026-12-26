-- Lib.Other : Collection of code which don't belong anywhere else

module Lib.Ternary

%default covering

--import Data.Bool
--import Prelude

-- Balanced Ternary Representation
-- Each digit is recursively defined.
public export
data Ternary
  = N Ternary  -- `N` represents -1 (Negative One) and continues recursively
  | O Ternary  -- `O` represents  0 (Zero) and continues recursively
  | P Ternary  -- `P` represents +1 (Positive One) and continues recursively
  | X          -- `X` represents the termination (End of the number)
               -- `X` alone is not a valid number, O X represents zero

export
normalizeN : Ternary -> Ternary
normalizeN (O X) = N X
normalizeN t = N t

export
normalizeO : Ternary -> Ternary
normalizeO (O X) = O X
normalizeO t = O t

export
normalizeP : Ternary -> Ternary
normalizeP (O X) = P X
normalizeP t = P t

export
normalize : Ternary -> Ternary
normalize X = O X
normalize (N X) = N X
normalize (O X) = O X
normalize (P X) = P X
normalize (N t) = normalizeN (normalize t)
normalize (O t) = normalizeO (normalize t)
normalize (P t) = normalizeP (normalize t)

-- Successor (increment by 1) without producing extra leading zeros.
export
succ : Ternary -> Ternary
succ X = P X
succ (N t) = normalizeO t
succ (O t) = normalizeP t
succ (P t) = normalizeN (succ t)

-- Predecessor (decrement by 1) without producing extra leading zeros.
export
pred : Ternary -> Ternary
pred X = N X
pred (P t) = normalizeO t
pred (O t) = normalizeN t
pred (N t) = normalizeP (pred t)

-- Carry helpers for normalized nonnegative ternaries.
export
succNatCarry : Ternary -> Ternary
succNatCarry (O X) = N X
succNatCarry t = N t

-- Successor for normalized nonnegative ternaries.
export
succNat : Ternary -> Ternary
succNat (N t) = O t
succNat (O t) = P t
succNat (P t) = succNatCarry (succNat t)
succNat X = P X

predNatCarry : Ternary -> Ternary
predNatCarry (O X) = P X
predNatCarry t = P t

-- Saturating predecessor for normalized nonnegative ternaries.
export
predNat : Ternary -> Ternary
predNat (O X) = O X
predNat (P t) = O t
predNat (O t) = N t
predNat (N t) = predNatCarry (predNat t)
predNat X = O X

mutual
  -- Handles cases where the sum requires a negative carry (-1)
  export
  plusN : Ternary -> Ternary -> Ternary
  plusN X X = N X
  plusN a X = pred a
  plusN X b = pred b
  plusN (N a) (N b) = normalizeO (plusN a b)  -- -1 + -1 + -1 = -3 → Carry N left
  plusN (N a) (O b) = normalizeP (plusN a b)  -- -1 +  0 + -1 = -2 → Carry N left
  plusN (N a) (P b) = normalizeN (plusO a b)  -- -1 +  1 + -1 = -1
  plusN (O a) (N b) = normalizeP (plusN a b)  --  0 + -1 + -1 = -2 → Carry N left
  plusN (O a) (O b) = normalizeN (plusO a b)  --  0 +  0 + -1 = -1
  plusN (O a) (P b) = normalizeO (plusO a b)  --  0 +  1 + -1 =  0
  plusN (P a) (N b) = normalizeN (plusO a b)  --  1 + -1 + -1 = -1
  plusN (P a) (O b) = normalizeO (plusO a b)  --  1 +  0 + -1 =  0
  plusN (P a) (P b) = normalizeP (plusO a b)  --  1 +  1 + -1 =  1

  -- Handles cases where no carry is needed (carry = 0)
  export
  plusO : Ternary -> Ternary -> Ternary
  plusO X X = O X
  plusO a X = a
  plusO X b = b
  plusO (N a) (N b) = normalizeP (plusN a b)  -- -1 + -1 + 0 = -2 → Carry N left
  plusO (N a) (O b) = normalizeN (plusO a b)  -- -1 +  0 + 0 = -1
  plusO (N a) (P b) = normalizeO (plusO a b)  -- -1 +  1 + 0 =  0
  plusO (O a) (N b) = normalizeN (plusO a b)  --  0 + -1 + 0 = -1
  plusO (O a) (O b) = normalizeO (plusO a b)  --  0 +  0 + 0 =  0
  plusO (O a) (P b) = normalizeP (plusO a b)  --  0 +  1 + 0 =  1
  plusO (P a) (N b) = normalizeO (plusO a b)  --  1 + -1 + 0 =  0
  plusO (P a) (O b) = normalizeP (plusO a b)  --  1 +  0 + 0 =  1
  plusO (P a) (P b) = normalizeN (plusP a b)  --  1 +  1 + 0 =  2 → Carry P left

  -- Handles cases where the sum requires a positive carry (+1)
  export
  plusP : Ternary -> Ternary -> Ternary
  plusP X X = P X
  plusP a X = succ a
  plusP X b = succ b
  plusP (N a) (N b) = normalizeN (plusO a b)  -- -1 + -1 + 1 = -1
  plusP (N a) (O b) = normalizeO (plusO a b)  -- -1 +  0 + 1 =  0
  plusP (N a) (P b) = normalizeP (plusO a b)  -- -1 +  1 + 1 =  1
  plusP (O a) (N b) = normalizeO (plusO a b)  --  0 + -1 + 1 =  0
  plusP (O a) (O b) = normalizeP (plusO a b)  --  0 +  0 + 1 =  1
  plusP (O a) (P b) = normalizeN (plusP a b)  --  0 +  1 + 1 =  2 → Carry P left
  plusP (P a) (N b) = normalizeP (plusO a b)  --  1 + -1 + 1 =  1
  plusP (P a) (O b) = normalizeN (plusP a b)  --  1 +  0 + 1 =  2 → Carry P left
  plusP (P a) (P b) = normalizeO (plusP a b)  --  1 +  1 + 1 =  3 → Carry P left

-- Negate function (flips N ↔ P, O stays the same)
export
negate : Ternary -> Ternary
negate (O X) = (O X)          -- Zero remains zero
negate (N rest) = P (negate rest)  -- Flip N to P
negate (O rest) = O (negate rest)  -- O remains O
negate (P rest) = N (negate rest)  -- Flip P to N
negate X = X

-- Equality function (checks if two ternary numbers are equal)
export
eqNorm : Ternary -> Ternary -> Bool
eqNorm X X = True
eqNorm (N a) (N b) = eqNorm a b
eqNorm (O a) (O b) = eqNorm a b
eqNorm (P a) (P b) = eqNorm a b
eqNorm _ _ = False

export
eq : Ternary -> Ternary -> Bool
eq a b = eqNorm (normalize a) (normalize b)


||| A simple way to make Ternaries from Integers - not necessarily the 'best'
export
integerToTernary : Integer -> Ternary
integerToTernary x =
  if x < 0 then negate (integerToTernary (negate x))
  else
    if x == 0 then O X
    else succ (integerToTernary (x - 1))

