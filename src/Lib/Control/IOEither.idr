module Lib.Control.IOEither

public export
pure : a -> IO (Either e a)
pure = io_pure . Right

public export
throw : e -> IO (Either e a)
throw = io_pure . Left

public export
(>>=) : IO (Either e a) -> (a -> IO (Either e b)) -> IO (Either e b)
(>>=) = Prelude.(>>=) @{Monad.Compose {m = IO, t = Either e}}

public export
(>>) : IO (Either e ()) -> Lazy (IO (Either e b)) -> IO (Either e b)
(>>) = Prelude.(>>) @{Monad.Compose {m = IO, t = Either e}}

public export
(<$>) : (a -> b) -> IO (Either e a) -> IO (Either e b)
(<$>) = Prelude.(<$>) @{Functor.Compose {f = IO, g = Either e}}

public export
(<*>) : IO (Either e (a -> b)) -> IO (Either e a) -> IO (Either e b)
(<*>) = Prelude.(<*>) @{Applicative.Compose {f = IO, g = Either e}}

public export
fromEither : Either e a -> IO (Either e a)
fromEither = io_pure

public export
liftIO : IO a -> IO (Either e a)
liftIO = Prelude.map Right

public export
mapError : (e -> e') -> IO (Either e a) -> IO (Either e' a)
mapError f io = Prelude.do
  case !io of
    Right ok => io_pure (Right ok)
    Left err => io_pure (Left (f err))

namespace List
  public export
  traverse : (a -> IO (Either e b)) -> List a -> IO (Either e (List b))
  traverse f []        = IOEither.pure []
  traverse f (x :: xs) = IOEither.[| f x :: traverse f xs |]
