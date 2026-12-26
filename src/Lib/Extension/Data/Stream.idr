module Lib.Extension.Data.Stream

||| Takes the first `n` elements from a Stream, returning them as a List
||| and the remaining Stream separately.
export
takeStream : (n : Nat) -> Stream a -> (List a, Stream a)
takeStream Z     xs         = ([], xs)  -- Base case: No elements needed, return whole Stream
takeStream (S k) (x :: xs)  =
  let (taken, rest) = takeStream k xs
  in  (x :: taken, rest)

||| Find the first element of a stream that satisfies a predicate
export
streamFind : (a -> Bool) -> Stream a -> a
streamFind p (x::xs) =
 if p x then
   x
 else
   streamFind p xs
