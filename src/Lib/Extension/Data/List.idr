module Lib.Extension.Data.List

import Data.Maybe

import Lib.Other
import Lib.Serializable
public export
Serializable a => Serializable (List a) where
  write buf list = do
    write buf (cast {to = Bits64} $ length list)
    traverse_ (write buf) list
  read buf = do
    n <- read {a = Bits64} buf
    go (cast n)
   where
    go : Nat -> IO (List a)
    go Z = pure []
    go (S k) = [| read buf :: go k |]


||| Split a list xs into xs₀ ++ [x] ++ xs₁ where x is the first element of xs for which the condition holds.
public export
find : (a -> Bool) -> List a -> Maybe (List a, a, List a)
find cond [] = Nothing
find cond (x :: xs) =
  if cond x
    then
     Just ([], x, xs)
    else do
     (l, m, r) <- find cond xs
     Just (x :: l, m, r)

public export
splitAt : List a -> Nat -> Maybe (List a, a, List a)
splitAt [] _ = Nothing
splitAt (x :: xs) 0 = Just ([], x, xs)
splitAt (x :: xs) (S n) = do
  (l, m, r) <- splitAt xs n
  Just (x :: l, m, r)

public export
lookup' : Eq k => k -> List (k, a) -> Maybe (a, List (k, a))
lookup' key [] = Nothing
lookup' key ((key', value) :: xs) =
  if key == key'
    then
      Just (value, xs)
    else
      map (mapSnd ((key', value) ::)) (lookup' key xs)

public export
unsafeHead : List a -> a
unsafeHead [] = assert_total $ idris_crash "unsafeHead failure"
unsafeHead (a :: as) = a

public export
unsafeIndex : Nat -> List a -> a
unsafeIndex Z (x :: _) = x
unsafeIndex (S k) (_ :: xs) = unsafeIndex k xs
unsafeIndex _ [] = error "unsafeIndex"

public export
inBounds : Nat -> List a -> Bool
inBounds _ [] = False
inBounds Z (_ :: _) = True
inBounds (S k) (_ :: xs) = inBounds k xs

||| Assumes that the list is non-empty
public export
max : Ord a => List a -> a
max (x :: xs) = foldl max x xs
max [] = assert_total $ idris_crash "Lib.List.max"
