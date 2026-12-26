-- A fold over a record of functions of our own, not an interface's dictionary, as
-- a record of weight operations: the record is passed along unchanged, so `best` combines
-- its two halves through a parameter. `minOps` and `sumOps` are constants, so the
-- translator copies `weigh` and `best` for each of them
-- (`IdrisLB.Specialise.recordConstants`, docs/Idris2-to-LambdaBase.md 4.11).
module RecordOps

%default covering

data Ops w = MkOps w (w -> w -> w) (w -> w -> w)

data Rose = Node Int (List Rose)

mutual
  weigh : Ops w -> (Int -> w) -> Rose -> w
  weigh (MkOps zero plus choose) f (Node n ts) = plus (f n) (best (MkOps zero plus choose) f ts)

  best : Ops w -> (Int -> w) -> List Rose -> w
  best (MkOps zero _ _) _ [] = zero
  best ops f [t] = weigh ops f t
  best (MkOps zero plus choose) f (t :: ts) =
    choose (weigh (MkOps zero plus choose) f t) (best (MkOps zero plus choose) f ts)

minOps : Ops Int
minOps = MkOps 0 (\a, b => a + b) (\a, b => if a <= b then a else b)

sumOps : Ops Int
sumOps = MkOps 0 (\a, b => a + b) (\a, b => a + b)

grow : Int -> Int -> Rose
grow d n = Node n (if d == 0 then [] else [grow (d - 1) (n + 2), grow (d - 1) (n + 1), grow (d - 1) (n + 3)])

main : IO (List Int)
main = pure [weigh minOps id (grow 5 1), weigh sumOps id (grow 5 1)]
