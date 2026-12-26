module Lib.Control.StReader

import Data.List1
StReader r s a = r -> s -> (s, a)

public export
(>>=) : StReader r s a -> (a -> StReader r s b) -> StReader r s b
(f >>= g) r i =
  let (i, x) = f r i in g x r i

public export
(=<<) : (a -> StReader r s b) -> StReader r s a -> StReader r s b
(=<<) = flip (>>=)

public export
(>>) : StReader r s () -> StReader r s a -> StReader r s a
f >> g = Prelude.do
 f >>= const g

public export
(<$>) : (a -> b) -> StReader r s a -> StReader r s b
(f <$> t) r i = let (i, x) = t r i in (i, f x)

%inline
public export
(<$) : b -> StReader r s a -> StReader r s b
(v <$ t) = const v <$> t

public export
(<&>) : StReader r s a -> (a -> b) -> StReader r s b
(<&>) = flip StReader.(<$>)

public export
(<=<) : (b -> StReader r s c) -> (a -> StReader r s b) -> a -> StReader r s c
(f <=< g) x = g x >>= f

public export
pure : a -> StReader r s a
pure x _ i = (i, x)

public export
void : StReader r s a -> StReader r s ()
void f = () <$ f

public export
(<*>) : StReader r s (a -> b) -> StReader r s a -> StReader r s b
(f <*> x) r i =
  let (i, func) = f r i in
  let (i, val) = x r i in
  (i, func val)

public export
read : StReader r s r
read x i = (i, x)

public export
get : StReader r s s
get _ i = (i, i)

public export
put : s -> StReader r s ()
put i _ _ = (i, ())

public export
update : (s -> s) -> StReader r s ()
update f _ i = (f i, ())

public export
when : Bool -> StReader r s () -> StReader r s ()
when False _ = pure ()
when True x = x

namespace Maybe
  public export
  traverse : (a -> StReader r e b) -> Maybe a -> StReader r e (Maybe b)
  traverse f Nothing = [| Nothing |]
  traverse f (Just x) = [| Just (f x) |]

namespace List
  public export
  sequence : List (StReader r e a) -> StReader r e (List a)
  sequence [] = StReader.pure []
  sequence (f :: fs) = StReader.[| f :: sequence fs |]

  public export
  traverse : (a -> StReader r e b) -> List a -> StReader r e (List b)
  traverse f [] = StReader.pure []
  traverse f (x :: xs) = StReader.[| f x :: traverse f xs |]

  public export
  traverse_ : (a -> StReader r e ()) -> List a -> StReader r e ()
  traverse_ f xs = void $ List.traverse f xs

namespace SnocList
  public export
  sequence : SnocList (StReader r e a) -> StReader r e (SnocList a)
  sequence [<] = StReader.pure [<]
  sequence (fs :< f) = StReader.[| sequence fs :< f |]

  public export
  traverse : (a -> StReader r e b) -> SnocList a -> StReader r e (SnocList b)
  traverse f [<] = StReader.pure [<]
  traverse f (xs :< x) = StReader.[| traverse f xs :< f x |]

  public export
  traverse_ : (a -> StReader r e ()) -> SnocList a -> StReader r e ()
  traverse_ f xs = void $ SnocList.traverse f xs

namespace List1
  public export
  traverse : (a -> StReader r e b) -> List1 a -> StReader r e (List1 b)
  traverse f (x ::: xs) = [| f x ::: traverse f xs |]

public export
eval : StReader r s a -> r -> s -> a
eval f r i = snd $ f r i

public export
run : StReader r s a -> r -> s -> (s, a)
run = id
