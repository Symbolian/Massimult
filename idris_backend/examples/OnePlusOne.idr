module OnePlusOne

import BinPos

%default total


-- The custom backend observes the returned value.
main : IO BinPos
main = pure $ plus U U
