-- Lib.Other : Collection of code which don't belong anywhere else

module Lib.Hex

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.List
import Data.String

import Lib.Other
%default covering

-- Convert nibble (0–15) to hex character
nibbleToHex : Bits8 -> Char
nibbleToHex x =
  let n = cast x in
    if n < 10 then chr (ord '0' + cast n)
              else chr (ord 'A' + (cast n - 10))

-- Hexadecimal representation
export
hexDigit : Int -> Char
hexDigit n =
  if 0 <= n && n < 16
     then nibbleToHex (cast n)
     else error "hexDigit: value out of range (0..15)"

||| Convert a Bits64 value into a list of (lower case) hexadecimal characters
export
asHex64String : Bits64 -> String
asHex64String 0 = "0"
asHex64String n = pack $ asHex' n []
  where
    asHex' : Bits64 -> List Char -> List Char
    asHex' 0 hex = hex
    asHex' n hex = asHex' (assert_smaller n (n `shiftR` 4)) (hexDigit (cast (n .&. 0xf)) :: hex)

export
asHex16String : Bits16 -> String
asHex16String 0 = "0"
asHex16String n = pack $ asHex' n []
  where
    asHex' : Bits16 -> List Char -> List Char
    asHex' 0 hex = hex
    asHex' n hex = asHex' (assert_smaller n (n `shiftR` 4)) (hexDigit (cast (n .&. 0xf)) :: hex)


