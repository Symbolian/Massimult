module Lib.Control.StWriter

import Lib.Control.St
StWriter s w a = s -> (s, w, a)

export
(<$>) : (a -> b) -> StWriter s w a -> StWriter s w b
(f <$> run) i = let (i, o, x) = run i in (i, o, f x)

export
pure : Monoid w => a -> StWriter s w a
pure x = \i => (i, neutral, x)

export
(<*>) : Monoid w => StWriter s w (a -> b) -> StWriter s w a -> StWriter s w b
(f <*> x) i =
  let (i, o, f) = f i in
  let (i, o', x) = x i in
  (i, o <+> o', f x)

export
(>>=) : Monoid w => StWriter s w a -> (a -> StWriter s w b) -> StWriter s w b
(t >>= f) i =
  let (i, o, x) = t i in
  let (i, o', x) = f x i in
  (i, o <+> o', x)

export
(>>) : Monoid w => StWriter s w () -> StWriter s w b -> StWriter s w b
a >> b = with StWriter.(>>=)
  a >>= const b

export
liftSt : Monoid w => St s a -> StWriter s w a
liftSt f i = let (i, x) = f i in (i, neutral, x)

export
write : w -> StWriter s w ()
write x i = (i, x, ())

||| Run a StWriter inside St, returning the writer log paired with the result.
export
runWriter : StWriter s w a -> St s (w, a)
runWriter f i = let (i', w, x) = f i in (i', (w, x))

