module Lib.Control.EitherReaderSt

EitherReaderSt e r s a = r -> s -> Either e (s, a)

public export
pure : a -> EitherReaderSt e r s a
pure x _ i = Right (i, x)

public export
throw : e -> EitherReaderSt e r s a
throw err _ _ = Left err

public export
(>>=) : EitherReaderSt e r s a -> (a -> EitherReaderSt e r s b) -> EitherReaderSt e r s b
(f >>= g) r i =
  case f r i of
    Left err => Left err
    Right (i, ok) => g ok r i

public export
(>>) : EitherReaderSt e r s () -> Lazy (EitherReaderSt e r s b) -> EitherReaderSt e r s b
f >> g = f >>= const g

public export
join : EitherReaderSt e r s (EitherReaderSt e r s a) -> EitherReaderSt e r s a
join m = m >>= id

public export
(<$>) : (a -> b) -> EitherReaderSt e r s a -> EitherReaderSt e r s b
(f <$> t) r i = case t r i of
  Left err => Left err
  Right (i, x) => Right (i, f x)

%inline
public export
(<&>) : EitherReaderSt e r s a -> (a -> b) -> EitherReaderSt e r s b
(<&>) = flip (<$>)

public export
(<*>) : EitherReaderSt e r s (a -> b) -> EitherReaderSt e r s a -> EitherReaderSt e r s b
a <*> b = EitherReaderSt.do
  f <- a
  x <- b
  pure (f x)

public export
read : EitherReaderSt e r s r
read r i = Right (i, r)

public export
get : EitherReaderSt e r s s
get _ i = Right (i, i)

public export
put : s -> EitherReaderSt e r s ()
put _ _ i = Right (i, ())

public export
update : (s -> s) -> EitherReaderSt e r s ()
update f _ i = Right (f i, ())

public export
contramap : (r -> r') -> EitherReaderSt e r' s a -> EitherReaderSt e r s a
contramap f t = t . f

public export
unit : EitherReaderSt e r s  ()
unit = EitherReaderSt.pure ()

public export
when : Bool -> EitherReaderSt e r s () -> EitherReaderSt e r s ()
when True f = f
when False _ = EitherReaderSt.unit

%inline
public export
unless : Bool -> EitherReaderSt e r s () -> EitherReaderSt e r s ()
unless cond f = when (not cond) f

namespace List
  public export
  traverse : (a -> EitherReaderSt e r s b) -> List a -> EitherReaderSt e r s (List b)
  traverse f [] = EitherReaderSt.pure []
  traverse f (v :: vs) = EitherReaderSt.[| f v :: traverse f vs |]

  public export
  for : List a -> (a -> EitherReaderSt e r s b) -> EitherReaderSt e r s (List b)
  for = flip traverse

  public export
  foldM : (acc -> a -> EitherReaderSt e r s acc) -> acc -> List a -> EitherReaderSt e r s acc
  foldM f acc [] = EitherReaderSt.pure acc
  foldM f acc (x :: xs) = EitherReaderSt.do
    foldM f !(f acc x) xs

namespace SnocList
  public export
  traverse : (a -> EitherReaderSt e r s b) -> SnocList a -> EitherReaderSt e r s (SnocList b)
  traverse f [<] = EitherReaderSt.pure [<]
  traverse f (vs :< v) = EitherReaderSt.[| traverse f vs :< f v |]

%inline
public export
run : EitherReaderSt e r s a -> r -> s -> Either e (s, a)
run = ($)

public export
fromEither : Either e a -> EitherReaderSt e r s a
fromEither (Left err) _ _ = Left err
fromEither (Right ok) _ i = Right (i, ok)

public export
ignore : EitherReaderSt e r s a -> EitherReaderSt e r s ()
ignore f = const () <$> f

public export
(<|>) : EitherReaderSt e r s a -> EitherReaderSt e r s a -> EitherReaderSt e r s a
(f <|> g) r i =
  case f r i of
    Left _ => g r i
    Right (i, ok) => Right (i, ok)
