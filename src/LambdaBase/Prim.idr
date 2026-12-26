-- = Primitives

module LambdaBase.Prim

import Data.Bits
import Data.Bool
import Data.Buffer
import Data.IORef
import Data.List
import Data.So
import Data.SortedMap
import Data.String

import System
import System.Clock

import Network.Socket
import Network.Socket.Raw

import System.File
import System.File.Buffer

import Decidable.Equality

import Lib.CStdio
import Lib.Id
import Lib.Utf8Input
import Lib.Other

||| Raw IEEE-754 bits of a Double, and back. Pure Chez FFI (base sets the
||| pure-%foreign precedent): the bits are those of the machine's own format.
export
%foreign "scheme,chez:(lambda (d) (let ([bv (make-bytevector 8)]) (bytevector-ieee-double-native-set! bv 0 d) (bytevector-u64-native-ref bv 0)))"
doubleToBits : Double -> Bits64

export
%foreign "scheme,chez:(lambda (b) (let ([bv (make-bytevector 8)]) (bytevector-u64-native-set! bv 0 b) (bytevector-ieee-double-native-ref bv 0)))"
bitsToDouble : Bits64 -> Double

-- Chez flround is ties-to-even (R7RS round); no Idris primop exists for it.
%foreign "scheme,chez:flround"
roundD : Double -> Double

%foreign "scheme,chez:fltruncate"
truncD : Double -> Double

||| Surface names the lexer turns into `Token.Prim`; must agree with `getPrimOp`.
export
prims : List String
prims = ["plusInt", "subInt", "mulInt",
         "eqInt", "neInt", "ltInt", "leInt", "gtInt", "geInt",
         "quotInt", "remInt", "modInt",
         "andInt", "orInt", "xorInt", "shiftLInt", "shiftRInt", "ushiftRInt",
         "plusDouble", "subDouble", "mulDouble", "divDouble",
         "eqDouble", "neDouble", "ltDouble", "leDouble", "gtDouble", "geDouble",
         "intToDouble", "doubleToInt",
         "strLength", "codePointAt", "strFromCodePoint", "strTake", "strDrop",
         "strAppend", "eqStr", "neStr", "ltStr", "leStr", "gtStr", "geStr",
         "intToStr", "strToInt",
         "sqrtDouble", "floorDouble", "ceilDouble", "roundDouble", "truncDouble",
         "doubleToStr", "strToDouble",
         "error",
         "prim_openFileIn", "prim_openFileOut", "prim_closeFile",
         "prim_readLine", "prim_readAll", "prim_writeString",
         "prim_fileExists", "prim_deleteFile",
         "prim_putStr", "prim_getLine", "prim_putErr",
         "prim_sockListen", "prim_sockAccept", "prim_sockConnect",
         "prim_sockSend", "prim_sockRecvLine", "prim_sockRecvAll",
         "prim_sockClose",
         "tupleLength", "tupleGet", "tupleSlice", "tupleSet", "tupleSetRange", "tupleNew",
         "prim_ioArrayNew", "prim_ioArrayRead", "prim_ioArrayWrite", "prim_ioArrayFreeze",
         "prim_ioArrayThaw", "prim_ioArrayCopy", "ioArrayLength", "prim_ioArrayFree", "ioArraySame",
         "prim_stWorld", "prim_stArrayNew", "prim_stArrayRead", "prim_stArrayWrite", "prim_stArrayFreeze",
         "prim_stArrayThaw", "prim_stArrayCopy", "stArrayLength", "prim_stArrayFree", "prim_stClose",
         "prim_spawn", "prim_chanNew", "prim_chanSend", "prim_chanRecv",
         "prim_chanTryRecv", "prim_clock", "prim_sleep",
         "prim_ioArrayExchange", "prim_ioArrayFreezeRange", "prim_ioArrayThawRange", "prim_stArrayExchange",
         "prim_getChar", "prim_stdinEof", "prim_readChar", "prim_fileEof",
         "prim_stArrayFreezeRange", "prim_stArrayThawRange", "stArraySame"]

public export
data Prim : Type where
  MkPrimY : (arity : Int) -> Prim
  MkPrimSelect : (nth : Int) -> Prim
  MkPrimUnit : Prim
  MkPrimHole : Id -> Prim
  ||| Machine 64-bit integer (Num.Int.Int). A closed value of arity 0.
  ||| INVARIANT: the payload is always in [-2^63, 2^63) -- construct via
  ||| `mkPrimInt` so the two's-complement wrap is applied. These are *machine*
  ||| ints, deliberately wrapping (the unbounded-exact story is Num.BinInt).
  MkPrimInt : Integer -> Prim
  ||| Strict arity-2 machine-int operations: both arguments are forced to
  ||| MkPrimInt, left to right, before the op fires (see `applyPrimOp2`).
  MkPrimPlusInt : Prim
  MkPrimSubInt : Prim
  MkPrimMulInt : Prim
  ||| Strict arity-2 comparisons Int -> Int -> Data.Bool.Bool. Engines build
  ||| the result Inj with Data.Bool's alphabetical constructor indexes
  ||| (False = 0, True = 1 -- constructorsInCanonicalOrder sorts by Id).
  MkPrimEqInt : Prim
  MkPrimNeInt : Prim
  MkPrimLtInt : Prim
  MkPrimLeInt : Prim
  MkPrimGtInt : Prim
  MkPrimGeInt : Prim
  ||| Strict arity-2 division family (R7RS): quotInt truncates toward zero,
  ||| remInt takes the dividend's sign, modInt the divisor's (floored).
  ||| Division by zero is an evaluation error, never a value.
  MkPrimQuotInt : Prim
  MkPrimRemInt : Prim
  MkPrimModInt : Prim
  ||| Strict arity-2 bit operations on the 64-bit two's-complement pattern. The
  ||| shift count is clamped into [0, 64]: shiftLInt wraps, shiftRInt is
  ||| arithmetic (the sign fills in), ushiftRInt logical (zeros fill in).
  MkPrimAndInt : Prim
  MkPrimOrInt : Prim
  MkPrimXorInt : Prim
  MkPrimShiftLInt : Prim
  MkPrimShiftRInt : Prim
  MkPrimUShiftRInt : Prim
  ||| Machine IEEE-754 binary64 (Num.Double.Double). A closed value of arity 0.
  ||| Identity (Eq/Ord/hash-consing) is the BIT image, not IEEE == -- NaN /= NaN
  ||| and -0.0 == 0.0 would otherwise corrupt sharing and the Prim total order.
  MkPrimDouble : Double -> Prim
  ||| Strict Double ops (IEEE native: divDouble 1.0 0.0 = +inf.0, comparisons
  ||| with NaN are False). Conversions are arity 1; doubleToInt truncates toward
  ||| zero and errors on NaN/infinite/out-of-range (R7RS `exact` behaviour).
  MkPrimPlusDouble : Prim
  MkPrimSubDouble : Prim
  MkPrimMulDouble : Prim
  MkPrimDivDouble : Prim
  MkPrimEqDouble : Prim
  MkPrimNeDouble : Prim
  MkPrimLtDouble : Prim
  MkPrimLeDouble : Prim
  MkPrimGtDouble : Prim
  MkPrimGeDouble : Prim
  MkPrimIntToDouble : Prim
  MkPrimDoubleToInt : Prim
  ||| Immutable Unicode string (Data.String.String). A closed value of arity 0.
  ||| Identity is the exact codepoint sequence; Ord is codepoint-lexicographic,
  ||| which equals bytewise order of the UTF-8 encoding.
  MkPrimStr : String -> Prim
  ||| Strict string ops. Indices/counts are CODEPOINTS, never bytes.
  ||| codePointAt n s errors unless 0 <= n < strLength s;
  ||| strFromCodePoint errors on non-scalar values;
  ||| strTake n s / strDrop n s clamp n into [0, strLength s].
  MkPrimStrLength : Prim
  MkPrimCodePointAt : Prim
  MkPrimStrFromCodePoint : Prim
  MkPrimStrTake : Prim
  MkPrimStrDrop : Prim
  MkPrimStrAppend : Prim
  MkPrimEqStr : Prim
  MkPrimNeStr : Prim
  MkPrimLtStr : Prim
  MkPrimLeStr : Prim
  MkPrimGtStr : Prim
  MkPrimGeStr : Prim
  ||| Decimal string conversions. strToInt is Idris's cast from String to Int
  ||| (`parseIntPrim`, primitive-semantics-spec §5): an exact numeral wraps to
  ||| 64 bits, an inexact one or a ratio is truncated toward zero, a string that
  ||| is no numeral is 0; only an infinity or NaN errors.
  MkPrimIntToStr : Prim
  MkPrimStrToInt : Prim
  ||| Exact Double math (IEEE): sqrt is correctly rounded on every
  ||| engine; roundDouble is ties-to-even.
  MkPrimSqrtDouble : Prim
  MkPrimFloorDouble : Prim
  MkPrimCeilDouble : Prim
  MkPrimRoundDouble : Prim
  MkPrimTruncDouble : Prim
  ||| Chez-format double printing (shortest roundtrip, the same digits on every
  ||| engine) and correctly-rounded parsing: strToDouble is
  ||| Idris's cast from String to Double (`parseDoublePrim`, the numerals of
  ||| primitive-semantics-spec §6); a string that is no numeral is 0.0, never
  ||| an error.
  MkPrimDoubleToStr : Prim
  MkPrimStrToDouble : Prim
  ||| User error (error : String -> a): forcing the message and firing
  ||| terminates evaluation: the run ends with the message.
  MkPrimError : Prim
  ||| The World token (Control.PrimIO.World): an inert closed value, written
  ||| *FakeWorld. Threading it through the file primops sequences the effects.
  MkPrimWorld : Prim
  ||| An open file port (Control.PrimIO.Port): a handle datum minted by the
  ||| open primops (monotone from 1, never reused). Never written in source.
  MkPrimPort : Int -> Prim
  ||| Strict file-IO primops (wrapped by Control.PrimIO): World is always the
  ||| LAST argument and every fire returns the new world, so the world data
  ||| dependency is the effect order. A failure ends the run with its message.
  MkPrimOpenFileIn : Prim
  MkPrimOpenFileOut : Prim
  MkPrimCloseFile : Prim
  ||| readLine returns {eof, line, world}: eof 1 iff zero bytes were read at
  ||| end of file (line then ""); else 0 and the line without its '\n'.
  MkPrimReadLine : Prim
  ||| readAll returns the rest of the stream; files over 524272 UTF-8 bytes
  ||| are a file error on ALL engines (one ceiling for every engine).
  MkPrimReadAll : Prim
  MkPrimWriteString : Prim
  MkPrimFileExists : Prim
  MkPrimDeleteFile : Prim
  ||| stdio: the streams of the CLIENT process, on every engine. getLine follows
  ||| readLine's EOF discipline.
  MkPrimPutStr : Prim
  MkPrimGetLine : Prim
  MkPrimPutErr : Prim
  ||| An open TCP socket (Control.Socket.Socket): a handle datum minted by
  ||| listen/accept/connect (monotone from 1, never reused; a separate handle
  ||| space from ports). Never written in source.
  MkPrimSocket : Int -> Prim
  ||| Strict TCP primops (wrapped by Control.Socket), World-threaded like the
  ||| file ops. A failure ends the run with its message. listen accepts port 0 (ephemeral)
  ||| and returns {socket, boundPort, world}; accept/recv block the reduction.
  MkPrimSockListen : Prim
  MkPrimSockAccept : Prim
  MkPrimSockConnect : Prim
  MkPrimSockSend : Prim
  ||| recvLine/recvAll follow readLine/readAll: eof 1 iff zero bytes before
  ||| orderly peer close; payloads are UTF-8 text under the 524272-byte ceiling.
  MkPrimSockRecvLine : Prim
  MkPrimSockRecvAll : Prim
  MkPrimSockClose : Prim
  ||| The tuple operations (0-based Int indices, an error out of range):
  ||| length t / get t i / slice t start len / set t i v / setRange dst ds src ss len / new n v.
  ||| The tuple operands and indices are strict, the value of set and new is not.
  MkPrimTupleLength : Prim
  MkPrimTupleGet : Prim
  MkPrimTupleSlice : Prim
  MkPrimTupleSet : Prim
  MkPrimTupleSetRange : Prim
  MkPrimTupleNew : Prim
  ||| The IOArray store (Data.IOArray): the handle datum
  ||| (store index, length), minted by new/thaw and never written in source; the
  ||| effectful operations, World last, have rules on engine Matrima only.
  MkPrimIOArray : (idx : Int) -> (len : Int) -> Prim
  MkPrimIOArrayNew : Prim
  MkPrimIOArrayRead : Prim
  MkPrimIOArrayWrite : Prim
  MkPrimIOArrayFreeze : Prim
  MkPrimIOArrayThaw : Prim
  MkPrimIOArrayCopy : Prim
  ||| The pure length, read out of the handle (an OP, applyPrimOp1).
  MkPrimIOArrayLength : Prim
  MkPrimIOArrayFree : Prim
  ||| The identity of two stores (Data.IORef): pure, by the handles' indices.
  MkPrimIOArraySame : Prim
  ||| The ST region (Control.ST): the region's token datum, the store operations over an
  ||| STArray (the IOArray rules with the region check), the pure length and the close.
  MkPrimSTWorld : (payload : Int) -> Prim
  MkPrimSTArrayNew : Prim
  MkPrimSTArrayRead : Prim
  MkPrimSTArrayWrite : Prim
  MkPrimSTArrayFreeze : Prim
  MkPrimSTArrayThaw : Prim
  MkPrimSTArrayCopy : Prim
  MkPrimSTArrayLength : Prim
  MkPrimSTArrayFree : Prim
  MkPrimSTClose : Prim
  ||| Processes and typed channels (Control.Process): the channel handle
  ||| datum (its index), spawn over a `World -> World` closure, and the channel operations;
  ||| effects, with rules on engine Matrima only.
  MkPrimChan : (idx : Int) -> Prim
  MkPrimSpawn : Prim
  MkPrimChanNew : Prim
  MkPrimChanSend : Prim
  MkPrimChanRecv : Prim
  MkPrimChanTryRecv : Prim
  MkPrimClock : Prim
  MkPrimSleep : Prim
  MkPrimIOArrayExchange : Prim
  MkPrimIOArrayFreezeRange : Prim
  MkPrimIOArrayThawRange : Prim
  MkPrimSTArrayExchange : Prim
  ||| One code point at a time, and the end-of-file flag (`feof`), of stdin (routed to the
  ||| client like getLine) and of a port: {code point, world}, -1 at the end of the
  ||| stream; {1 iff a read has hit the end, world}. Decoded from UTF-8 a byte at a time
  ||| on the stream's own buffer (Lib.Utf8Input), so they interleave with getLine and
  ||| readLine as on a C stream.
  MkPrimGetChar : Prim
  MkPrimStdinEof : Prim
  MkPrimReadChar : Prim
  MkPrimFileEof : Prim
  ||| The ST twins of the ranged freeze and thaw and of the store identity.
  MkPrimSTArrayFreezeRange : Prim
  MkPrimSTArrayThawRange : Prim
  MkPrimSTArraySame : Prim


export
Show Prim where
  show (MkPrimY arity) = "Y" ++ show arity
  show (MkPrimSelect i) = "'" ++ show i
  show MkPrimUnit = "{}"
  -- what a value holds in the place of a function, when it comes from an endpoint
  show (MkPrimHole (MkId "<function>")) = "<function>"
  show (MkPrimHole (MkId s)) = show ("_" ++ s)
  show (MkPrimInt i) = show i
  show MkPrimPlusInt = "plusInt"
  show MkPrimSubInt = "subInt"
  show MkPrimMulInt = "mulInt"
  show MkPrimEqInt = "eqInt"
  show MkPrimNeInt = "neInt"
  show MkPrimLtInt = "ltInt"
  show MkPrimLeInt = "leInt"
  show MkPrimGtInt = "gtInt"
  show MkPrimGeInt = "geInt"
  show MkPrimQuotInt = "quotInt"
  show MkPrimRemInt = "remInt"
  show MkPrimModInt = "modInt"
  show MkPrimAndInt = "andInt"
  show MkPrimOrInt = "orInt"
  show MkPrimXorInt = "xorInt"
  show MkPrimShiftLInt = "shiftLInt"
  show MkPrimShiftRInt = "shiftRInt"
  show MkPrimUShiftRInt = "ushiftRInt"
  show (MkPrimDouble d) = show d
  show MkPrimPlusDouble = "plusDouble"
  show MkPrimSubDouble = "subDouble"
  show MkPrimMulDouble = "mulDouble"
  show MkPrimDivDouble = "divDouble"
  show MkPrimEqDouble = "eqDouble"
  show MkPrimNeDouble = "neDouble"
  show MkPrimLtDouble = "ltDouble"
  show MkPrimLeDouble = "leDouble"
  show MkPrimGtDouble = "gtDouble"
  show MkPrimGeDouble = "geDouble"
  show MkPrimIntToDouble = "intToDouble"
  show MkPrimDoubleToInt = "doubleToInt"
  show (MkPrimStr s) = showStringLit s
  show MkPrimStrLength = "strLength"
  show MkPrimCodePointAt = "codePointAt"
  show MkPrimStrFromCodePoint = "strFromCodePoint"
  show MkPrimStrTake = "strTake"
  show MkPrimStrDrop = "strDrop"
  show MkPrimStrAppend = "strAppend"
  show MkPrimEqStr = "eqStr"
  show MkPrimNeStr = "neStr"
  show MkPrimLtStr = "ltStr"
  show MkPrimLeStr = "leStr"
  show MkPrimGtStr = "gtStr"
  show MkPrimGeStr = "geStr"
  show MkPrimIntToStr = "intToStr"
  show MkPrimStrToInt = "strToInt"
  show MkPrimSqrtDouble = "sqrtDouble"
  show MkPrimFloorDouble = "floorDouble"
  show MkPrimCeilDouble = "ceilDouble"
  show MkPrimRoundDouble = "roundDouble"
  show MkPrimTruncDouble = "truncDouble"
  show MkPrimDoubleToStr = "doubleToStr"
  show MkPrimStrToDouble = "strToDouble"
  show MkPrimError = "error"
  show MkPrimWorld = "*FakeWorld"
  show (MkPrimPort h) = "<port " ++ show h ++ ">"
  show MkPrimOpenFileIn = "prim_openFileIn"
  show MkPrimOpenFileOut = "prim_openFileOut"
  show MkPrimCloseFile = "prim_closeFile"
  show MkPrimReadLine = "prim_readLine"
  show MkPrimReadAll = "prim_readAll"
  show MkPrimWriteString = "prim_writeString"
  show MkPrimFileExists = "prim_fileExists"
  show MkPrimDeleteFile = "prim_deleteFile"
  show MkPrimPutStr = "prim_putStr"
  show MkPrimGetLine = "prim_getLine"
  show MkPrimPutErr = "prim_putErr"
  show (MkPrimSocket h) = "<socket " ++ show h ++ ">"
  show MkPrimSockListen = "prim_sockListen"
  show MkPrimSockAccept = "prim_sockAccept"
  show MkPrimSockConnect = "prim_sockConnect"
  show MkPrimSockSend = "prim_sockSend"
  show MkPrimSockRecvLine = "prim_sockRecvLine"
  show MkPrimSockRecvAll = "prim_sockRecvAll"
  show MkPrimSockClose = "prim_sockClose"
  show MkPrimTupleLength = "tupleLength"
  show MkPrimTupleGet = "tupleGet"
  show MkPrimTupleSlice = "tupleSlice"
  show MkPrimTupleSet = "tupleSet"
  show MkPrimTupleSetRange = "tupleSetRange"
  show MkPrimTupleNew = "tupleNew"
  show (MkPrimIOArray i n) = "<ioarray " ++ show i ++ " " ++ show n ++ ">"
  show MkPrimIOArrayNew = "prim_ioArrayNew"
  show MkPrimIOArrayRead = "prim_ioArrayRead"
  show MkPrimIOArrayWrite = "prim_ioArrayWrite"
  show MkPrimIOArrayFreeze = "prim_ioArrayFreeze"
  show MkPrimIOArrayThaw = "prim_ioArrayThaw"
  show MkPrimIOArrayCopy = "prim_ioArrayCopy"
  show MkPrimIOArrayLength = "ioArrayLength"
  show MkPrimIOArrayFree = "prim_ioArrayFree"
  show MkPrimIOArraySame = "ioArraySame"
  show (MkPrimSTWorld 0) = "prim_stWorld"
  show (MkPrimSTWorld p) = "<stworld " ++ show (p `div` 4294967296) ++ " " ++ show (p `mod` 4294967296) ++ ">"
  show MkPrimSTArrayNew = "prim_stArrayNew"
  show MkPrimSTArrayRead = "prim_stArrayRead"
  show MkPrimSTArrayWrite = "prim_stArrayWrite"
  show MkPrimSTArrayFreeze = "prim_stArrayFreeze"
  show MkPrimSTArrayThaw = "prim_stArrayThaw"
  show MkPrimSTArrayCopy = "prim_stArrayCopy"
  show MkPrimSTArrayLength = "stArrayLength"
  show MkPrimSTArrayFree = "prim_stArrayFree"
  show MkPrimSTClose = "prim_stClose"
  show (MkPrimChan i) = "<chan " ++ show i ++ ">"
  show MkPrimSpawn = "prim_spawn"
  show MkPrimChanNew = "prim_chanNew"
  show MkPrimChanSend = "prim_chanSend"
  show MkPrimChanRecv = "prim_chanRecv"
  show MkPrimChanTryRecv = "prim_chanTryRecv"
  show MkPrimClock = "prim_clock"
  show MkPrimSleep = "prim_sleep"
  show MkPrimIOArrayExchange = "prim_ioArrayExchange"
  show MkPrimIOArrayFreezeRange = "prim_ioArrayFreezeRange"
  show MkPrimIOArrayThawRange = "prim_ioArrayThawRange"
  show MkPrimSTArrayExchange = "prim_stArrayExchange"
  show MkPrimGetChar = "prim_getChar"
  show MkPrimStdinEof = "prim_stdinEof"
  show MkPrimReadChar = "prim_readChar"
  show MkPrimFileEof = "prim_fileEof"
  show MkPrimSTArrayFreezeRange = "prim_stArrayFreezeRange"
  show MkPrimSTArrayThawRange = "prim_stArrayThawRange"
  show MkPrimSTArraySame = "stArraySame"


public export
Eq Prim where
  (MkPrimY a)       == (MkPrimY b)       = a == b
  (MkPrimSelect a)  == (MkPrimSelect b)  = a == b
  MkPrimUnit        == MkPrimUnit        = True
  (MkPrimHole a)    == (MkPrimHole b)    = a == b
  (MkPrimInt a)     == (MkPrimInt b)     = a == b
  MkPrimPlusInt     == MkPrimPlusInt     = True
  MkPrimSubInt      == MkPrimSubInt      = True
  MkPrimMulInt      == MkPrimMulInt      = True
  MkPrimEqInt       == MkPrimEqInt       = True
  MkPrimNeInt       == MkPrimNeInt       = True
  MkPrimLtInt       == MkPrimLtInt       = True
  MkPrimLeInt       == MkPrimLeInt       = True
  MkPrimGtInt       == MkPrimGtInt       = True
  MkPrimGeInt       == MkPrimGeInt       = True
  MkPrimQuotInt     == MkPrimQuotInt     = True
  MkPrimRemInt      == MkPrimRemInt      = True
  MkPrimModInt      == MkPrimModInt      = True
  MkPrimAndInt      == MkPrimAndInt      = True
  MkPrimOrInt       == MkPrimOrInt       = True
  MkPrimXorInt      == MkPrimXorInt      = True
  MkPrimShiftLInt   == MkPrimShiftLInt   = True
  MkPrimShiftRInt   == MkPrimShiftRInt   = True
  MkPrimUShiftRInt  == MkPrimUShiftRInt  = True
  -- Bit identity, not IEEE ==: keeps NaN reflexive and -0.0 /= 0.0.
  (MkPrimDouble a)  == (MkPrimDouble b)  = doubleToBits a == doubleToBits b
  MkPrimPlusDouble    == MkPrimPlusDouble    = True
  MkPrimSubDouble     == MkPrimSubDouble     = True
  MkPrimMulDouble     == MkPrimMulDouble     = True
  MkPrimDivDouble     == MkPrimDivDouble     = True
  MkPrimEqDouble      == MkPrimEqDouble      = True
  MkPrimNeDouble      == MkPrimNeDouble      = True
  MkPrimLtDouble      == MkPrimLtDouble      = True
  MkPrimLeDouble      == MkPrimLeDouble      = True
  MkPrimGtDouble      == MkPrimGtDouble      = True
  MkPrimGeDouble      == MkPrimGeDouble      = True
  MkPrimIntToDouble   == MkPrimIntToDouble   = True
  MkPrimDoubleToInt   == MkPrimDoubleToInt   = True
  (MkPrimStr a)       == (MkPrimStr b)       = a == b
  MkPrimStrLength     == MkPrimStrLength     = True
  MkPrimCodePointAt   == MkPrimCodePointAt   = True
  MkPrimStrFromCodePoint == MkPrimStrFromCodePoint = True
  MkPrimStrTake       == MkPrimStrTake       = True
  MkPrimStrDrop       == MkPrimStrDrop       = True
  MkPrimStrAppend     == MkPrimStrAppend     = True
  MkPrimEqStr         == MkPrimEqStr         = True
  MkPrimNeStr         == MkPrimNeStr         = True
  MkPrimLtStr         == MkPrimLtStr         = True
  MkPrimLeStr         == MkPrimLeStr         = True
  MkPrimGtStr         == MkPrimGtStr         = True
  MkPrimGeStr         == MkPrimGeStr         = True
  MkPrimIntToStr      == MkPrimIntToStr      = True
  MkPrimStrToInt      == MkPrimStrToInt      = True
  MkPrimSqrtDouble    == MkPrimSqrtDouble    = True
  MkPrimFloorDouble   == MkPrimFloorDouble   = True
  MkPrimCeilDouble    == MkPrimCeilDouble    = True
  MkPrimRoundDouble   == MkPrimRoundDouble   = True
  MkPrimTruncDouble   == MkPrimTruncDouble   = True
  MkPrimDoubleToStr   == MkPrimDoubleToStr   = True
  MkPrimStrToDouble   == MkPrimStrToDouble   = True
  MkPrimError         == MkPrimError         = True
  MkPrimWorld         == MkPrimWorld         = True
  (MkPrimPort a)      == (MkPrimPort b)      = a == b
  MkPrimOpenFileIn    == MkPrimOpenFileIn    = True
  MkPrimOpenFileOut   == MkPrimOpenFileOut   = True
  MkPrimCloseFile     == MkPrimCloseFile     = True
  MkPrimReadLine      == MkPrimReadLine      = True
  MkPrimReadAll       == MkPrimReadAll       = True
  MkPrimWriteString   == MkPrimWriteString   = True
  MkPrimFileExists    == MkPrimFileExists    = True
  MkPrimDeleteFile    == MkPrimDeleteFile    = True
  MkPrimPutStr        == MkPrimPutStr        = True
  MkPrimGetLine       == MkPrimGetLine       = True
  MkPrimPutErr        == MkPrimPutErr        = True
  (MkPrimSocket a)    == (MkPrimSocket b)    = a == b
  MkPrimSockListen    == MkPrimSockListen    = True
  MkPrimSockAccept    == MkPrimSockAccept    = True
  MkPrimSockConnect   == MkPrimSockConnect   = True
  MkPrimSockSend      == MkPrimSockSend      = True
  MkPrimSockRecvLine  == MkPrimSockRecvLine  = True
  MkPrimSockRecvAll   == MkPrimSockRecvAll   = True
  MkPrimSockClose     == MkPrimSockClose     = True
  MkPrimTupleLength   == MkPrimTupleLength   = True
  MkPrimTupleGet      == MkPrimTupleGet      = True
  MkPrimTupleSlice    == MkPrimTupleSlice    = True
  MkPrimTupleSet      == MkPrimTupleSet      = True
  MkPrimTupleSetRange == MkPrimTupleSetRange = True
  MkPrimTupleNew      == MkPrimTupleNew      = True
  (MkPrimIOArray a n) == (MkPrimIOArray b m) = a == b && n == m
  MkPrimIOArrayNew    == MkPrimIOArrayNew    = True
  MkPrimIOArrayRead   == MkPrimIOArrayRead   = True
  MkPrimIOArrayWrite  == MkPrimIOArrayWrite  = True
  MkPrimIOArrayFreeze == MkPrimIOArrayFreeze = True
  MkPrimIOArrayThaw   == MkPrimIOArrayThaw   = True
  MkPrimIOArrayCopy   == MkPrimIOArrayCopy   = True
  MkPrimIOArrayLength == MkPrimIOArrayLength = True
  MkPrimIOArrayFree   == MkPrimIOArrayFree   = True
  MkPrimIOArraySame   == MkPrimIOArraySame   = True
  (MkPrimSTWorld a)   == (MkPrimSTWorld b)   = a == b
  MkPrimSTArrayNew    == MkPrimSTArrayNew    = True
  MkPrimSTArrayRead   == MkPrimSTArrayRead   = True
  MkPrimSTArrayWrite  == MkPrimSTArrayWrite  = True
  MkPrimSTArrayFreeze == MkPrimSTArrayFreeze = True
  MkPrimSTArrayThaw   == MkPrimSTArrayThaw   = True
  MkPrimSTArrayCopy   == MkPrimSTArrayCopy   = True
  MkPrimSTArrayLength == MkPrimSTArrayLength = True
  MkPrimSTArrayFree   == MkPrimSTArrayFree   = True
  MkPrimSTClose       == MkPrimSTClose       = True
  (MkPrimChan a)      == (MkPrimChan b)      = a == b
  MkPrimSpawn         == MkPrimSpawn         = True
  MkPrimChanNew       == MkPrimChanNew       = True
  MkPrimChanSend      == MkPrimChanSend      = True
  MkPrimChanRecv      == MkPrimChanRecv      = True
  MkPrimChanTryRecv   == MkPrimChanTryRecv   = True
  MkPrimClock         == MkPrimClock         = True
  MkPrimSleep         == MkPrimSleep         = True
  MkPrimIOArrayExchange == MkPrimIOArrayExchange = True
  MkPrimIOArrayFreezeRange == MkPrimIOArrayFreezeRange = True
  MkPrimIOArrayThawRange == MkPrimIOArrayThawRange = True
  MkPrimSTArrayExchange == MkPrimSTArrayExchange = True
  MkPrimGetChar == MkPrimGetChar = True
  MkPrimStdinEof == MkPrimStdinEof = True
  MkPrimReadChar == MkPrimReadChar = True
  MkPrimFileEof == MkPrimFileEof = True
  MkPrimSTArrayFreezeRange == MkPrimSTArrayFreezeRange = True
  MkPrimSTArrayThawRange == MkPrimSTArrayThawRange = True
  MkPrimSTArraySame == MkPrimSTArraySame = True
  _                 == _                 = False

-- Helper: constructor rank
tag : Prim -> Int
tag (MkPrimY      _) = 0
tag (MkPrimSelect _) = 1
tag MkPrimUnit       = 2
tag (MkPrimHole   _) = 3
tag (MkPrimInt    _) = 4
tag MkPrimPlusInt    = 5
tag MkPrimSubInt     = 6
tag MkPrimMulInt     = 7
tag MkPrimEqInt      = 8
tag MkPrimNeInt      = 9
tag MkPrimLtInt      = 10
tag MkPrimLeInt      = 11
tag MkPrimGtInt      = 12
tag MkPrimGeInt      = 13
tag MkPrimQuotInt    = 14
tag MkPrimRemInt     = 15
tag MkPrimModInt     = 16
tag (MkPrimDouble _) = 17
tag MkPrimPlusDouble     = 18
tag MkPrimSubDouble      = 19
tag MkPrimMulDouble      = 20
tag MkPrimDivDouble      = 21
tag MkPrimEqDouble       = 22
tag MkPrimNeDouble       = 23
tag MkPrimLtDouble       = 24
tag MkPrimLeDouble       = 25
tag MkPrimGtDouble       = 26
tag MkPrimGeDouble       = 27
tag MkPrimIntToDouble    = 28
tag MkPrimDoubleToInt    = 29
tag (MkPrimStr _)        = 30
tag MkPrimStrLength      = 31
tag MkPrimCodePointAt    = 32
tag MkPrimStrFromCodePoint = 33
tag MkPrimStrTake        = 34
tag MkPrimStrDrop        = 35
tag MkPrimStrAppend      = 36
tag MkPrimEqStr          = 37
tag MkPrimNeStr          = 38
tag MkPrimLtStr          = 39
tag MkPrimLeStr          = 40
tag MkPrimGtStr          = 41
tag MkPrimGeStr          = 42
tag MkPrimIntToStr       = 43
tag MkPrimStrToInt       = 44
tag MkPrimSqrtDouble     = 45
tag MkPrimFloorDouble    = 46
tag MkPrimCeilDouble     = 47
tag MkPrimRoundDouble    = 48
tag MkPrimTruncDouble    = 49
tag MkPrimError          = 50
tag MkPrimDoubleToStr    = 51
tag MkPrimStrToDouble    = 52
tag MkPrimWorld          = 53
tag (MkPrimPort _)       = 54
tag MkPrimOpenFileIn     = 55
tag MkPrimOpenFileOut    = 56
tag MkPrimCloseFile      = 57
tag MkPrimReadLine       = 58
tag MkPrimReadAll        = 59
tag MkPrimWriteString    = 60
tag MkPrimFileExists     = 61
tag MkPrimDeleteFile     = 62
tag MkPrimPutStr         = 63
tag MkPrimGetLine        = 64
tag MkPrimPutErr         = 65
tag (MkPrimSocket _)     = 66
tag MkPrimSockListen     = 67
tag MkPrimSockAccept     = 68
tag MkPrimSockConnect    = 69
tag MkPrimSockSend       = 70
tag MkPrimSockRecvLine   = 71
tag MkPrimSockRecvAll    = 72
tag MkPrimSockClose      = 73
tag MkPrimTupleLength    = 74
tag MkPrimTupleGet       = 75
tag MkPrimTupleSlice     = 76
tag MkPrimTupleSet       = 77
tag MkPrimTupleSetRange  = 78
tag MkPrimTupleNew       = 79
tag MkPrimAndInt         = 80
tag MkPrimOrInt          = 81
tag MkPrimXorInt         = 82
tag MkPrimShiftLInt      = 83
tag MkPrimShiftRInt      = 84
tag MkPrimUShiftRInt     = 85
tag (MkPrimIOArray _ _)  = 86
tag MkPrimIOArrayNew     = 87
tag MkPrimIOArrayRead    = 88
tag MkPrimIOArrayWrite   = 89
tag MkPrimIOArrayFreeze  = 90
tag MkPrimIOArrayThaw    = 91
tag MkPrimIOArrayCopy    = 92
tag MkPrimIOArrayLength  = 93
tag MkPrimIOArrayFree    = 94
tag MkPrimIOArraySame    = 95
tag (MkPrimSTWorld _)    = 96
tag MkPrimSTArrayNew     = 97
tag MkPrimSTArrayRead    = 98
tag MkPrimSTArrayWrite   = 99
tag MkPrimSTArrayFreeze  = 100
tag MkPrimSTArrayThaw    = 101
tag MkPrimSTArrayCopy    = 102
tag MkPrimSTArrayLength  = 103
tag MkPrimSTArrayFree    = 104
tag MkPrimSTClose        = 105
tag (MkPrimChan _)       = 106
tag MkPrimSpawn          = 107
tag MkPrimChanNew        = 108
tag MkPrimChanSend       = 109
tag MkPrimChanRecv       = 110
tag MkPrimChanTryRecv    = 111
tag MkPrimClock          = 112
tag MkPrimSleep          = 113
tag MkPrimIOArrayExchange = 114
tag MkPrimIOArrayFreezeRange = 115
tag MkPrimIOArrayThawRange = 116
tag MkPrimSTArrayExchange = 117
tag MkPrimGetChar = 118
tag MkPrimStdinEof = 119
tag MkPrimReadChar = 120
tag MkPrimFileEof = 121
tag MkPrimSTArrayFreezeRange = 122
tag MkPrimSTArrayThawRange = 123
tag MkPrimSTArraySame = 124

compareWithin : Prim -> Prim -> Ordering
compareWithin (MkPrimY a)       (MkPrimY b)       = compare a b
compareWithin (MkPrimSelect a)  (MkPrimSelect b)  = compare a b
compareWithin MkPrimUnit        MkPrimUnit        = EQ
compareWithin (MkPrimHole a)    (MkPrimHole b)    = compare a b
compareWithin (MkPrimInt a)     (MkPrimInt b)     = compare a b
compareWithin MkPrimPlusInt     MkPrimPlusInt     = EQ
compareWithin MkPrimSubInt      MkPrimSubInt      = EQ
compareWithin MkPrimMulInt      MkPrimMulInt      = EQ
compareWithin MkPrimEqInt       MkPrimEqInt       = EQ
compareWithin MkPrimNeInt       MkPrimNeInt       = EQ
compareWithin MkPrimLtInt       MkPrimLtInt       = EQ
compareWithin MkPrimLeInt       MkPrimLeInt       = EQ
compareWithin MkPrimGtInt       MkPrimGtInt       = EQ
compareWithin MkPrimGeInt       MkPrimGeInt       = EQ
compareWithin MkPrimQuotInt     MkPrimQuotInt     = EQ
compareWithin MkPrimRemInt      MkPrimRemInt      = EQ
compareWithin MkPrimModInt      MkPrimModInt      = EQ
compareWithin MkPrimAndInt      MkPrimAndInt      = EQ
compareWithin MkPrimOrInt       MkPrimOrInt       = EQ
compareWithin MkPrimXorInt      MkPrimXorInt      = EQ
compareWithin MkPrimShiftLInt   MkPrimShiftLInt   = EQ
compareWithin MkPrimShiftRInt   MkPrimShiftRInt   = EQ
compareWithin MkPrimUShiftRInt  MkPrimUShiftRInt  = EQ
compareWithin (MkPrimDouble a)  (MkPrimDouble b)  = compare (doubleToBits a) (doubleToBits b)
compareWithin MkPrimPlusDouble  MkPrimPlusDouble  = EQ
compareWithin MkPrimSubDouble   MkPrimSubDouble   = EQ
compareWithin MkPrimMulDouble   MkPrimMulDouble   = EQ
compareWithin MkPrimDivDouble   MkPrimDivDouble   = EQ
compareWithin MkPrimEqDouble    MkPrimEqDouble    = EQ
compareWithin MkPrimNeDouble    MkPrimNeDouble    = EQ
compareWithin MkPrimLtDouble    MkPrimLtDouble    = EQ
compareWithin MkPrimLeDouble    MkPrimLeDouble    = EQ
compareWithin MkPrimGtDouble    MkPrimGtDouble    = EQ
compareWithin MkPrimGeDouble    MkPrimGeDouble    = EQ
compareWithin MkPrimIntToDouble MkPrimIntToDouble = EQ
compareWithin MkPrimDoubleToInt MkPrimDoubleToInt = EQ
compareWithin (MkPrimStr a)     (MkPrimStr b)     = compare a b
compareWithin MkPrimStrLength   MkPrimStrLength   = EQ
compareWithin MkPrimCodePointAt MkPrimCodePointAt = EQ
compareWithin MkPrimStrFromCodePoint MkPrimStrFromCodePoint = EQ
compareWithin MkPrimStrTake     MkPrimStrTake     = EQ
compareWithin MkPrimStrDrop     MkPrimStrDrop     = EQ
compareWithin MkPrimStrAppend   MkPrimStrAppend   = EQ
compareWithin MkPrimEqStr       MkPrimEqStr       = EQ
compareWithin MkPrimNeStr       MkPrimNeStr       = EQ
compareWithin MkPrimLtStr       MkPrimLtStr       = EQ
compareWithin MkPrimLeStr       MkPrimLeStr       = EQ
compareWithin MkPrimGtStr       MkPrimGtStr       = EQ
compareWithin MkPrimGeStr       MkPrimGeStr       = EQ
compareWithin MkPrimIntToStr    MkPrimIntToStr    = EQ
compareWithin MkPrimStrToInt    MkPrimStrToInt    = EQ
compareWithin MkPrimSqrtDouble  MkPrimSqrtDouble  = EQ
compareWithin MkPrimFloorDouble MkPrimFloorDouble = EQ
compareWithin MkPrimCeilDouble  MkPrimCeilDouble  = EQ
compareWithin MkPrimRoundDouble MkPrimRoundDouble = EQ
compareWithin MkPrimTruncDouble MkPrimTruncDouble = EQ
compareWithin MkPrimError      MkPrimError       = EQ
compareWithin MkPrimDoubleToStr MkPrimDoubleToStr = EQ
compareWithin MkPrimStrToDouble MkPrimStrToDouble = EQ
compareWithin MkPrimWorld       MkPrimWorld       = EQ
compareWithin (MkPrimPort a)    (MkPrimPort b)    = compare a b
compareWithin MkPrimOpenFileIn  MkPrimOpenFileIn  = EQ
compareWithin MkPrimOpenFileOut MkPrimOpenFileOut = EQ
compareWithin MkPrimCloseFile   MkPrimCloseFile   = EQ
compareWithin MkPrimReadLine    MkPrimReadLine    = EQ
compareWithin MkPrimReadAll     MkPrimReadAll     = EQ
compareWithin MkPrimWriteString MkPrimWriteString = EQ
compareWithin MkPrimFileExists  MkPrimFileExists  = EQ
compareWithin MkPrimDeleteFile  MkPrimDeleteFile  = EQ
compareWithin MkPrimPutStr      MkPrimPutStr      = EQ
compareWithin MkPrimGetLine     MkPrimGetLine     = EQ
compareWithin MkPrimPutErr      MkPrimPutErr      = EQ
compareWithin (MkPrimSocket a)  (MkPrimSocket b)  = compare a b
compareWithin MkPrimSockListen  MkPrimSockListen  = EQ
compareWithin MkPrimSockAccept  MkPrimSockAccept  = EQ
compareWithin MkPrimSockConnect MkPrimSockConnect = EQ
compareWithin MkPrimSockSend    MkPrimSockSend    = EQ
compareWithin MkPrimSockRecvLine MkPrimSockRecvLine = EQ
compareWithin MkPrimSockRecvAll MkPrimSockRecvAll = EQ
compareWithin MkPrimSockClose   MkPrimSockClose   = EQ
compareWithin MkPrimTupleLength MkPrimTupleLength = EQ
compareWithin MkPrimTupleGet    MkPrimTupleGet    = EQ
compareWithin MkPrimTupleSlice  MkPrimTupleSlice  = EQ
compareWithin MkPrimTupleSet    MkPrimTupleSet    = EQ
compareWithin MkPrimTupleSetRange MkPrimTupleSetRange = EQ
compareWithin MkPrimTupleNew    MkPrimTupleNew    = EQ
compareWithin (MkPrimIOArray a n) (MkPrimIOArray b m) = compare (a, n) (b, m)
compareWithin MkPrimIOArrayNew  MkPrimIOArrayNew  = EQ
compareWithin MkPrimIOArrayRead MkPrimIOArrayRead = EQ
compareWithin MkPrimIOArrayWrite MkPrimIOArrayWrite = EQ
compareWithin MkPrimIOArrayFreeze MkPrimIOArrayFreeze = EQ
compareWithin MkPrimIOArrayThaw MkPrimIOArrayThaw = EQ
compareWithin MkPrimIOArrayCopy MkPrimIOArrayCopy = EQ
compareWithin MkPrimIOArrayLength MkPrimIOArrayLength = EQ
compareWithin MkPrimIOArrayFree MkPrimIOArrayFree = EQ
compareWithin MkPrimIOArraySame MkPrimIOArraySame = EQ
compareWithin (MkPrimSTWorld a) (MkPrimSTWorld b) = compare a b
compareWithin MkPrimSTArrayNew MkPrimSTArrayNew = EQ
compareWithin MkPrimSTArrayRead MkPrimSTArrayRead = EQ
compareWithin MkPrimSTArrayWrite MkPrimSTArrayWrite = EQ
compareWithin MkPrimSTArrayFreeze MkPrimSTArrayFreeze = EQ
compareWithin MkPrimSTArrayThaw MkPrimSTArrayThaw = EQ
compareWithin MkPrimSTArrayCopy MkPrimSTArrayCopy = EQ
compareWithin MkPrimSTArrayLength MkPrimSTArrayLength = EQ
compareWithin MkPrimSTArrayFree MkPrimSTArrayFree = EQ
compareWithin MkPrimSTClose MkPrimSTClose = EQ
compareWithin (MkPrimChan a) (MkPrimChan b) = compare a b
compareWithin MkPrimSpawn MkPrimSpawn = EQ
compareWithin MkPrimChanNew MkPrimChanNew = EQ
compareWithin MkPrimChanSend MkPrimChanSend = EQ
compareWithin MkPrimChanRecv MkPrimChanRecv = EQ
compareWithin MkPrimChanTryRecv MkPrimChanTryRecv = EQ
compareWithin MkPrimClock MkPrimClock = EQ
compareWithin MkPrimSleep MkPrimSleep = EQ
compareWithin MkPrimIOArrayExchange MkPrimIOArrayExchange = EQ
compareWithin MkPrimIOArrayFreezeRange MkPrimIOArrayFreezeRange = EQ
compareWithin MkPrimIOArrayThawRange MkPrimIOArrayThawRange = EQ
compareWithin MkPrimSTArrayExchange MkPrimSTArrayExchange = EQ
compareWithin MkPrimGetChar MkPrimGetChar = EQ
compareWithin MkPrimStdinEof MkPrimStdinEof = EQ
compareWithin MkPrimReadChar MkPrimReadChar = EQ
compareWithin MkPrimFileEof MkPrimFileEof = EQ
compareWithin MkPrimSTArrayFreezeRange MkPrimSTArrayFreezeRange = EQ
compareWithin MkPrimSTArrayThawRange MkPrimSTArrayThawRange = EQ
compareWithin MkPrimSTArraySame MkPrimSTArraySame = EQ
-- `compareWithin` is only called when tags match, so no other cases occur.
compareWithin _ _ = error "compareWithin: Invalid Prim comparison"

-- Total order
public export
Ord Prim where
  compare x y =
    case compare (tag x) (tag y) of
      EQ => compareWithin x y
      ord => ord


export
arityPrimitive : Prim -> Int
arityPrimitive (MkPrimY a) = a
arityPrimitive (MkPrimSelect i) = 1
arityPrimitive MkPrimUnit = 0
arityPrimitive (MkPrimHole _) = 0
arityPrimitive (MkPrimInt _) = 0
arityPrimitive MkPrimPlusInt = 2
arityPrimitive MkPrimSubInt = 2
arityPrimitive MkPrimMulInt = 2
arityPrimitive MkPrimEqInt = 2
arityPrimitive MkPrimNeInt = 2
arityPrimitive MkPrimLtInt = 2
arityPrimitive MkPrimLeInt = 2
arityPrimitive MkPrimGtInt = 2
arityPrimitive MkPrimGeInt = 2
arityPrimitive MkPrimQuotInt = 2
arityPrimitive MkPrimRemInt = 2
arityPrimitive MkPrimModInt = 2
arityPrimitive MkPrimAndInt = 2
arityPrimitive MkPrimOrInt = 2
arityPrimitive MkPrimXorInt = 2
arityPrimitive MkPrimShiftLInt = 2
arityPrimitive MkPrimShiftRInt = 2
arityPrimitive MkPrimUShiftRInt = 2
arityPrimitive (MkPrimDouble _) = 0
arityPrimitive MkPrimPlusDouble = 2
arityPrimitive MkPrimSubDouble = 2
arityPrimitive MkPrimMulDouble = 2
arityPrimitive MkPrimDivDouble = 2
arityPrimitive MkPrimEqDouble = 2
arityPrimitive MkPrimNeDouble = 2
arityPrimitive MkPrimLtDouble = 2
arityPrimitive MkPrimLeDouble = 2
arityPrimitive MkPrimGtDouble = 2
arityPrimitive MkPrimGeDouble = 2
arityPrimitive MkPrimIntToDouble = 1
arityPrimitive MkPrimDoubleToInt = 1
arityPrimitive (MkPrimStr _) = 0
arityPrimitive MkPrimStrLength = 1
arityPrimitive MkPrimCodePointAt = 2
arityPrimitive MkPrimStrFromCodePoint = 1
arityPrimitive MkPrimStrTake = 2
arityPrimitive MkPrimStrDrop = 2
arityPrimitive MkPrimStrAppend = 2
arityPrimitive MkPrimEqStr = 2
arityPrimitive MkPrimNeStr = 2
arityPrimitive MkPrimLtStr = 2
arityPrimitive MkPrimLeStr = 2
arityPrimitive MkPrimGtStr = 2
arityPrimitive MkPrimGeStr = 2
arityPrimitive MkPrimIntToStr = 1
arityPrimitive MkPrimStrToInt = 1
arityPrimitive MkPrimSqrtDouble = 1
arityPrimitive MkPrimFloorDouble = 1
arityPrimitive MkPrimCeilDouble = 1
arityPrimitive MkPrimRoundDouble = 1
arityPrimitive MkPrimTruncDouble = 1
arityPrimitive MkPrimError = 1
arityPrimitive MkPrimDoubleToStr = 1
arityPrimitive MkPrimStrToDouble = 1
arityPrimitive MkPrimWorld = 0
arityPrimitive (MkPrimPort _) = 0
arityPrimitive MkPrimOpenFileIn = 2
arityPrimitive MkPrimOpenFileOut = 2
arityPrimitive MkPrimCloseFile = 2
arityPrimitive MkPrimReadLine = 2
arityPrimitive MkPrimReadAll = 2
arityPrimitive MkPrimWriteString = 3
arityPrimitive MkPrimFileExists = 2
arityPrimitive MkPrimDeleteFile = 2
arityPrimitive MkPrimPutStr = 2
arityPrimitive MkPrimGetLine = 1
arityPrimitive MkPrimPutErr = 2
arityPrimitive (MkPrimSocket _) = 0
arityPrimitive MkPrimSockListen = 2
arityPrimitive MkPrimSockAccept = 2
arityPrimitive MkPrimSockConnect = 3
arityPrimitive MkPrimSockSend = 3
arityPrimitive MkPrimSockRecvLine = 2
arityPrimitive MkPrimSockRecvAll = 2
arityPrimitive MkPrimSockClose = 2
arityPrimitive MkPrimTupleLength = 1
arityPrimitive MkPrimTupleGet = 2
arityPrimitive MkPrimTupleSlice = 3
arityPrimitive MkPrimTupleSet = 3
arityPrimitive MkPrimTupleSetRange = 5
arityPrimitive MkPrimTupleNew = 2
arityPrimitive (MkPrimIOArray _ _) = 0
arityPrimitive MkPrimIOArrayNew = 3
arityPrimitive MkPrimIOArrayRead = 3
arityPrimitive MkPrimIOArrayWrite = 4
arityPrimitive MkPrimIOArrayFreeze = 2
arityPrimitive MkPrimIOArrayThaw = 2
arityPrimitive MkPrimIOArrayCopy = 6
arityPrimitive MkPrimIOArrayLength = 1
arityPrimitive MkPrimIOArrayFree = 2
arityPrimitive MkPrimIOArraySame = 2
arityPrimitive (MkPrimSTWorld _) = 0
arityPrimitive MkPrimSTArrayNew = 3
arityPrimitive MkPrimSTArrayRead = 3
arityPrimitive MkPrimSTArrayWrite = 4
arityPrimitive MkPrimSTArrayFreeze = 2
arityPrimitive MkPrimSTArrayThaw = 2
arityPrimitive MkPrimSTArrayCopy = 6
arityPrimitive MkPrimSTArrayLength = 1
arityPrimitive MkPrimSTArrayFree = 2
arityPrimitive MkPrimSTClose = 2
arityPrimitive (MkPrimChan _) = 0
arityPrimitive MkPrimSpawn = 2
arityPrimitive MkPrimChanNew = 1
arityPrimitive MkPrimChanSend = 3
arityPrimitive MkPrimChanRecv = 2
arityPrimitive MkPrimChanTryRecv = 2
arityPrimitive MkPrimClock = 1
arityPrimitive MkPrimSleep = 2
arityPrimitive MkPrimIOArrayExchange = 4
arityPrimitive MkPrimIOArrayFreezeRange = 4
arityPrimitive MkPrimIOArrayThawRange = 4
arityPrimitive MkPrimSTArrayExchange = 4
arityPrimitive MkPrimGetChar = 1
arityPrimitive MkPrimStdinEof = 1
arityPrimitive MkPrimReadChar = 2
arityPrimitive MkPrimFileEof = 2
arityPrimitive MkPrimSTArrayFreezeRange = 4
arityPrimitive MkPrimSTArrayThawRange = 4
arityPrimitive MkPrimSTArraySame = 2

||| Nat view of `arityPrimitive`.
export
arityPrimitiveNat : Prim -> Nat
arityPrimitiveNat p = integerToNat (cast (arityPrimitive p))

||| Two's-complement wrap to 64 bits. Idris Integer is unbounded, a machine
||| integer has 64 bits -- every MkPrimInt construction wraps so all
||| engines agree bit-for-bit.
export
wrapInt64 : Integer -> Integer
wrapInt64 i =
  let two64 : Integer = 18446744073709551616
      m = ((i `mod` two64) + two64) `mod` two64
  in if m >= 9223372036854775808 then m - two64 else m

export
mkPrimInt : Integer -> Prim
mkPrimInt i = MkPrimInt (wrapInt64 i)

||| Lexeme -> Prim for the parser's primitive rule; the lexer only emits a
||| `Prim` token for lexemes in `prims`, so `Nothing` is unreachable in practice.
export
getPrimOp : String -> Maybe Prim
getPrimOp "plusInt" = Just MkPrimPlusInt
getPrimOp "subInt" = Just MkPrimSubInt
getPrimOp "mulInt" = Just MkPrimMulInt
getPrimOp "eqInt" = Just MkPrimEqInt
getPrimOp "neInt" = Just MkPrimNeInt
getPrimOp "ltInt" = Just MkPrimLtInt
getPrimOp "leInt" = Just MkPrimLeInt
getPrimOp "gtInt" = Just MkPrimGtInt
getPrimOp "geInt" = Just MkPrimGeInt
getPrimOp "quotInt" = Just MkPrimQuotInt
getPrimOp "remInt" = Just MkPrimRemInt
getPrimOp "modInt" = Just MkPrimModInt
getPrimOp "andInt" = Just MkPrimAndInt
getPrimOp "orInt" = Just MkPrimOrInt
getPrimOp "xorInt" = Just MkPrimXorInt
getPrimOp "shiftLInt" = Just MkPrimShiftLInt
getPrimOp "shiftRInt" = Just MkPrimShiftRInt
getPrimOp "ushiftRInt" = Just MkPrimUShiftRInt
getPrimOp "plusDouble" = Just MkPrimPlusDouble
getPrimOp "subDouble" = Just MkPrimSubDouble
getPrimOp "mulDouble" = Just MkPrimMulDouble
getPrimOp "divDouble" = Just MkPrimDivDouble
getPrimOp "eqDouble" = Just MkPrimEqDouble
getPrimOp "neDouble" = Just MkPrimNeDouble
getPrimOp "ltDouble" = Just MkPrimLtDouble
getPrimOp "leDouble" = Just MkPrimLeDouble
getPrimOp "gtDouble" = Just MkPrimGtDouble
getPrimOp "geDouble" = Just MkPrimGeDouble
getPrimOp "intToDouble" = Just MkPrimIntToDouble
getPrimOp "doubleToInt" = Just MkPrimDoubleToInt
getPrimOp "strLength" = Just MkPrimStrLength
getPrimOp "codePointAt" = Just MkPrimCodePointAt
getPrimOp "strFromCodePoint" = Just MkPrimStrFromCodePoint
getPrimOp "strTake" = Just MkPrimStrTake
getPrimOp "strDrop" = Just MkPrimStrDrop
getPrimOp "strAppend" = Just MkPrimStrAppend
getPrimOp "eqStr" = Just MkPrimEqStr
getPrimOp "neStr" = Just MkPrimNeStr
getPrimOp "ltStr" = Just MkPrimLtStr
getPrimOp "leStr" = Just MkPrimLeStr
getPrimOp "gtStr" = Just MkPrimGtStr
getPrimOp "geStr" = Just MkPrimGeStr
getPrimOp "intToStr" = Just MkPrimIntToStr
getPrimOp "strToInt" = Just MkPrimStrToInt
getPrimOp "sqrtDouble" = Just MkPrimSqrtDouble
getPrimOp "floorDouble" = Just MkPrimFloorDouble
getPrimOp "ceilDouble" = Just MkPrimCeilDouble
getPrimOp "roundDouble" = Just MkPrimRoundDouble
getPrimOp "truncDouble" = Just MkPrimTruncDouble
getPrimOp "doubleToStr" = Just MkPrimDoubleToStr
getPrimOp "strToDouble" = Just MkPrimStrToDouble
getPrimOp "error" = Just MkPrimError
getPrimOp "prim_openFileIn" = Just MkPrimOpenFileIn
getPrimOp "prim_openFileOut" = Just MkPrimOpenFileOut
getPrimOp "prim_closeFile" = Just MkPrimCloseFile
getPrimOp "prim_readLine" = Just MkPrimReadLine
getPrimOp "prim_readAll" = Just MkPrimReadAll
getPrimOp "prim_writeString" = Just MkPrimWriteString
getPrimOp "prim_fileExists" = Just MkPrimFileExists
getPrimOp "prim_deleteFile" = Just MkPrimDeleteFile
getPrimOp "prim_putStr" = Just MkPrimPutStr
getPrimOp "prim_getLine" = Just MkPrimGetLine
getPrimOp "prim_putErr" = Just MkPrimPutErr
getPrimOp "prim_sockListen" = Just MkPrimSockListen
getPrimOp "prim_sockAccept" = Just MkPrimSockAccept
getPrimOp "prim_sockConnect" = Just MkPrimSockConnect
getPrimOp "prim_sockSend" = Just MkPrimSockSend
getPrimOp "prim_sockRecvLine" = Just MkPrimSockRecvLine
getPrimOp "prim_sockRecvAll" = Just MkPrimSockRecvAll
getPrimOp "prim_sockClose" = Just MkPrimSockClose
getPrimOp "tupleLength" = Just MkPrimTupleLength
getPrimOp "tupleGet" = Just MkPrimTupleGet
getPrimOp "tupleSlice" = Just MkPrimTupleSlice
getPrimOp "tupleSet" = Just MkPrimTupleSet
getPrimOp "tupleSetRange" = Just MkPrimTupleSetRange
getPrimOp "tupleNew" = Just MkPrimTupleNew
getPrimOp "prim_ioArrayNew" = Just MkPrimIOArrayNew
getPrimOp "prim_ioArrayRead" = Just MkPrimIOArrayRead
getPrimOp "prim_ioArrayWrite" = Just MkPrimIOArrayWrite
getPrimOp "prim_ioArrayFreeze" = Just MkPrimIOArrayFreeze
getPrimOp "prim_ioArrayThaw" = Just MkPrimIOArrayThaw
getPrimOp "prim_ioArrayCopy" = Just MkPrimIOArrayCopy
getPrimOp "ioArrayLength" = Just MkPrimIOArrayLength
getPrimOp "prim_ioArrayFree" = Just MkPrimIOArrayFree
getPrimOp "ioArraySame" = Just MkPrimIOArraySame
getPrimOp "prim_stWorld" = Just (MkPrimSTWorld 0)
getPrimOp "prim_stArrayNew" = Just MkPrimSTArrayNew
getPrimOp "prim_stArrayRead" = Just MkPrimSTArrayRead
getPrimOp "prim_stArrayWrite" = Just MkPrimSTArrayWrite
getPrimOp "prim_stArrayFreeze" = Just MkPrimSTArrayFreeze
getPrimOp "prim_stArrayThaw" = Just MkPrimSTArrayThaw
getPrimOp "prim_stArrayCopy" = Just MkPrimSTArrayCopy
getPrimOp "stArrayLength" = Just MkPrimSTArrayLength
getPrimOp "prim_stArrayFree" = Just MkPrimSTArrayFree
getPrimOp "prim_stClose" = Just MkPrimSTClose
getPrimOp "prim_spawn" = Just MkPrimSpawn
getPrimOp "prim_chanNew" = Just MkPrimChanNew
getPrimOp "prim_chanSend" = Just MkPrimChanSend
getPrimOp "prim_chanRecv" = Just MkPrimChanRecv
getPrimOp "prim_chanTryRecv" = Just MkPrimChanTryRecv
getPrimOp "prim_clock" = Just MkPrimClock
getPrimOp "prim_sleep" = Just MkPrimSleep
getPrimOp "prim_ioArrayExchange" = Just MkPrimIOArrayExchange
getPrimOp "prim_ioArrayFreezeRange" = Just MkPrimIOArrayFreezeRange
getPrimOp "prim_ioArrayThawRange" = Just MkPrimIOArrayThawRange
getPrimOp "prim_stArrayExchange" = Just MkPrimSTArrayExchange
getPrimOp "prim_getChar" = Just MkPrimGetChar
getPrimOp "prim_stdinEof" = Just MkPrimStdinEof
getPrimOp "prim_readChar" = Just MkPrimReadChar
getPrimOp "prim_fileEof" = Just MkPrimFileEof
getPrimOp "prim_stArrayFreezeRange" = Just MkPrimSTArrayFreezeRange
getPrimOp "prim_stArrayThawRange" = Just MkPrimSTArrayThawRange
getPrimOp "stArraySame" = Just MkPrimSTArraySame
getPrimOp _ = Nothing

||| Everything applyPrimOp2 can fire: the strict arity-2 machine-int ops.
||| Deliberately NOT arity-based -- MkPrimY 2 also has arity 2.
export
isPrimOp2 : Prim -> Bool
isPrimOp2 MkPrimPlusInt = True
isPrimOp2 MkPrimSubInt = True
isPrimOp2 MkPrimMulInt = True
isPrimOp2 MkPrimEqInt = True
isPrimOp2 MkPrimIOArraySame = True
isPrimOp2 MkPrimSTArraySame = True
isPrimOp2 MkPrimNeInt = True
isPrimOp2 MkPrimLtInt = True
isPrimOp2 MkPrimLeInt = True
isPrimOp2 MkPrimGtInt = True
isPrimOp2 MkPrimGeInt = True
isPrimOp2 MkPrimQuotInt = True
isPrimOp2 MkPrimRemInt = True
isPrimOp2 MkPrimModInt = True
isPrimOp2 MkPrimAndInt = True
isPrimOp2 MkPrimOrInt = True
isPrimOp2 MkPrimXorInt = True
isPrimOp2 MkPrimShiftLInt = True
isPrimOp2 MkPrimShiftRInt = True
isPrimOp2 MkPrimUShiftRInt = True
isPrimOp2 MkPrimPlusDouble = True
isPrimOp2 MkPrimSubDouble = True
isPrimOp2 MkPrimMulDouble = True
isPrimOp2 MkPrimDivDouble = True
isPrimOp2 MkPrimEqDouble = True
isPrimOp2 MkPrimNeDouble = True
isPrimOp2 MkPrimLtDouble = True
isPrimOp2 MkPrimLeDouble = True
isPrimOp2 MkPrimGtDouble = True
isPrimOp2 MkPrimGeDouble = True
isPrimOp2 MkPrimCodePointAt = True
isPrimOp2 MkPrimStrTake = True
isPrimOp2 MkPrimStrDrop = True
isPrimOp2 MkPrimStrAppend = True
isPrimOp2 MkPrimEqStr = True
isPrimOp2 MkPrimNeStr = True
isPrimOp2 MkPrimLtStr = True
isPrimOp2 MkPrimLeStr = True
isPrimOp2 MkPrimGtStr = True
isPrimOp2 MkPrimGeStr = True
isPrimOp2 MkPrimOpenFileIn = True
isPrimOp2 MkPrimOpenFileOut = True
isPrimOp2 MkPrimCloseFile = True
isPrimOp2 MkPrimReadLine = True
isPrimOp2 MkPrimSleep = True
isPrimOp2 MkPrimReadAll = True
isPrimOp2 MkPrimReadChar = True
isPrimOp2 MkPrimFileEof = True
isPrimOp2 MkPrimFileExists = True
isPrimOp2 MkPrimDeleteFile = True
isPrimOp2 MkPrimPutStr = True
isPrimOp2 MkPrimPutErr = True
isPrimOp2 MkPrimSockListen = True
isPrimOp2 MkPrimSockAccept = True
isPrimOp2 MkPrimSockRecvLine = True
isPrimOp2 MkPrimSockRecvAll = True
isPrimOp2 MkPrimSockClose = True
isPrimOp2 _ = False

||| The strict arity-1 ops (conversions).
export
isPrimOp1 : Prim -> Bool
isPrimOp1 MkPrimIntToDouble = True
isPrimOp1 MkPrimDoubleToInt = True
isPrimOp1 MkPrimStrLength = True
isPrimOp1 MkPrimStrFromCodePoint = True
isPrimOp1 MkPrimIntToStr = True
isPrimOp1 MkPrimStrToInt = True
isPrimOp1 MkPrimSqrtDouble = True
isPrimOp1 MkPrimFloorDouble = True
isPrimOp1 MkPrimCeilDouble = True
isPrimOp1 MkPrimRoundDouble = True
isPrimOp1 MkPrimTruncDouble = True
isPrimOp1 MkPrimError = True
isPrimOp1 MkPrimDoubleToStr = True
isPrimOp1 MkPrimStrToDouble = True
isPrimOp1 MkPrimGetLine = True
isPrimOp1 MkPrimClock = True
isPrimOp1 MkPrimGetChar = True
isPrimOp1 MkPrimStdinEof = True
isPrimOp1 MkPrimIOArrayLength = True
isPrimOp1 MkPrimSTArrayLength = True
isPrimOp1 _ = False

||| The strict arity-3 ops (file/socket writes and connect).
export
isPrimOp3 : Prim -> Bool
isPrimOp3 MkPrimWriteString = True
isPrimOp3 MkPrimSockConnect = True
isPrimOp3 MkPrimSockSend = True
isPrimOp3 _ = False

||| The tuple operations: they take a tuple, not datums, so the engines fire
||| them by rules of their own rather than through applyPrimOp1/2/3.
export
isTupleOp : Prim -> Bool
isTupleOp MkPrimTupleLength = True
isTupleOp MkPrimTupleGet = True
isTupleOp MkPrimTupleSlice = True
isTupleOp MkPrimTupleSet = True
isTupleOp MkPrimTupleSetRange = True
isTupleOp MkPrimTupleNew = True
isTupleOp _ = False

||| The effectful IOArray operations (Data.IOArray): they have rules on engine
||| Matrima and nowhere else.
export
isIOArrayOp : Prim -> Bool
isIOArrayOp MkPrimIOArrayNew = True
isIOArrayOp MkPrimIOArrayRead = True
isIOArrayOp MkPrimIOArrayWrite = True
isIOArrayOp MkPrimIOArrayFreeze = True
isIOArrayOp MkPrimIOArrayThaw = True
isIOArrayOp MkPrimIOArrayCopy = True
isIOArrayOp MkPrimIOArrayFree = True
isIOArrayOp MkPrimIOArrayExchange = True
isIOArrayOp MkPrimIOArrayFreezeRange = True
isIOArrayOp MkPrimIOArrayThawRange = True
isIOArrayOp _ = False

||| The ST operations with an effect: the store operations over an
||| STArray and the close. Pure to their callers: none counts as an IO primitive.
export
isSTOp : Prim -> Bool
isSTOp MkPrimSTArrayNew = True
isSTOp MkPrimSTArrayRead = True
isSTOp MkPrimSTArrayWrite = True
isSTOp MkPrimSTArrayFreeze = True
isSTOp MkPrimSTArrayThaw = True
isSTOp MkPrimSTArrayCopy = True
isSTOp MkPrimSTArrayFree = True
isSTOp MkPrimSTClose = True
isSTOp MkPrimSTArrayExchange = True
isSTOp MkPrimSTArrayFreezeRange = True
isSTOp MkPrimSTArrayThawRange = True
isSTOp _ = False

||| Every ST primitive: the token, the operations and the pure length.
export
isSTPrim : Prim -> Bool
isSTPrim (MkPrimSTWorld _) = True
isSTPrim MkPrimSTArrayLength = True
isSTPrim MkPrimSTArraySame = True
isSTPrim p = isSTOp p

||| The process operations (Control.Process): effects.
export
isProcessOp : Prim -> Bool
isProcessOp MkPrimSpawn = True
isProcessOp MkPrimChanNew = True
isProcessOp MkPrimChanSend = True
isProcessOp MkPrimChanRecv = True
isProcessOp MkPrimChanTryRecv = True
isProcessOp _ = False

||| Every process primitive: the channel handle and the operations.
export
isProcessPrim : Prim -> Bool
isProcessPrim (MkPrimChan _) = True
isProcessPrim p = isProcessOp p

||| Every store primitive: the handle, the effectful operations, the pure length and the
||| identity; the ST and the process primitives with them: the primitives only engine Matrima
||| has rules for (a program with one is refused elsewhere).
export
isStorePrim : Prim -> Bool
isStorePrim (MkPrimIOArray _ _) = True
isStorePrim MkPrimIOArrayLength = True
isStorePrim MkPrimIOArraySame = True
isStorePrim p = isIOArrayOp p || isSTPrim p || isProcessPrim p

||| Any applicable strict primop.
export
isPrimOp : Prim -> Bool
isPrimOp p = isPrimOp2 p || isPrimOp1 p || isPrimOp3 p || isTupleOp p || isIOArrayOp p || isSTOp p || isProcessOp p

||| R7RS truncating quotient. Idris div/mod on Integer are EUCLIDEAN
||| (div (-7) 2 = -4, mod always >= 0) -- never use them here directly;
||| on non-negative operands Euclidean div == truncating div, so build from abs.
quotI : Integer -> Integer -> Integer
quotI a b = let q = abs a `div` abs b in if (a < 0) /= (b < 0) then negate q else q

||| Remainder, sign of the dividend: a - b * quot a b (unbounded; wrap late).
remI : Integer -> Integer -> Integer
remI a b = a - b * quotI a b

||| Modulus, sign of the divisor (floored): rem shifted by b when signs differ.
modI : Integer -> Integer -> Integer
modI a b = let r = remI a b in if r /= 0 && ((r < 0) /= (b < 0)) then r + b else r

||| A shift count clamped into [0, 64]: 64 shifts every bit out, a negative count none.
shiftCount : Integer -> Nat
shiftCount n = if n < 0 then 0 else if n > 64 then 64 else fromInteger n

||| What a strict primop fire produces; each engine translates this into its
||| own value shape (Prim leaf, Data.Bool Inj, or its error convention).
public export
data PrimOpResult : Type where
  ||| Machine-int result, already wrapped via mkPrimInt.
  PrimOpPrim : Prim -> PrimOpResult
  ||| Data.Bool.Bool result; engines build the Inj (False = 0, True = 1).
  PrimOpBool : Bool -> PrimOpResult
  ||| Division by zero: the run ends with an error.
  PrimOpDivByZero : PrimOpResult
  ||| doubleToInt of NaN/infinite/out-of-range: the run ends with an error.
  PrimOpInvalidConversion : PrimOpResult
  ||| codePointAt with index < 0 or >= strLength: the run ends with an error.
  PrimOpIndexRange : PrimOpResult
  ||| User error with the forced message: the run ends with it.
  PrimOpError : String -> PrimOpResult
  ||| Tuple result (file-IO primops): engines fold the Prims into their native
  ||| unit-terminated tuple value, element order preserved.
  PrimOpTuple : List Prim -> PrimOpResult
  ||| File-IO failure with the message: the run ends with it.
  PrimOpFileError : String -> PrimOpResult
  ||| Socket failure with the message: the run ends with it.
  PrimOpSocketError : String -> PrimOpResult

||| A numeral as Chez's string->number reads a real in radix 10 -- what Idris's `cast`
||| from String calls. The grammar is that of the specification
||| (primitive-semantics-spec §5); anything else, or a leading '#', is no numeral.
data Numeral
  = NoNumeral
  | ExactNum Bool (List Char)              -- the sign, the digits
  | RatioNum Bool (List Char) (List Char)  -- the sign, numerator and denominator digits
  | InexactNum String                      -- the reader's text: marker 'e', no '|N' suffix
  | InfiniteNum Bool
  | NaNNum

digitsValue : List Char -> Integer
digitsValue = foldl (\acc, c => acc * 10 + cast (ord c - 48)) 0

-- `[eEsSfFdDlL][+-]?D+` as the reader's `e..`, and the rest; Nothing for a marker
-- without digits
exponentPart : List Char -> Maybe (List Char, List Char)
exponentPart [] = Just ([], [])
exponentPart (m :: r) =
  if elem m (unpack "eEsSfFdDlL")
     then let (sgn, r') = the (List Char, List Char) $ case r of
                            ('+' :: x) => (['+'], x)
                            ('-' :: x) => (['-'], x)
                            x => ([], x)
              (ds, rest) = span isDigit r'
          in if isNil ds then Nothing else Just ('e' :: sgn ++ ds, rest)
     else Just ([], m :: r)

-- the R6RS precision suffix `|D+`: present, absent, or malformed (Nothing)
suffixPart : List Char -> Maybe Bool
suffixPart [] = Just False
suffixPart ('|' :: ds) = if not (isNil ds) && all isDigit ds then Just True else Nothing
suffixPart _ = Nothing

scanNumeral : String -> Numeral
scanNumeral s = case unpack s of
  [] => NoNumeral
  ('#' :: _) => NoNumeral
  cs =>
    let (neg, sgn, rest) = the (Bool, List Char, List Char) $ case cs of
                             ('+' :: r) => (False, ['+'], r)
                             ('-' :: r) => (True, ['-'], r)
                             r => (False, [], r)
    in if not (isNil sgn) && rest == unpack "inf.0" then InfiniteNum neg
       else if not (isNil sgn) && rest == unpack "nan.0" then NaNNum
       else body neg sgn rest
  where
    decimal : Bool -> List Char -> List Char -> List Char -> Numeral
    decimal neg sgn ds r1 =
      let (dot, frac, r2) = the (Bool, List Char, List Char) $ case r1 of
                              ('.' :: r) => let (f, r') = span isDigit r in (True, f, r')
                              r => (False, [], r)
      in if isNil ds && isNil frac then NoNumeral else
         case exponentPart r2 of
           Nothing => NoNumeral
           Just (ex, r3) => case suffixPart r3 of
             Nothing => NoNumeral
             Just suffix =>
               if not dot && isNil ex && not suffix then ExactNum neg ds
               else InexactNum (pack (sgn ++ ds ++ (if dot then '.' :: frac else []) ++ ex))

    body : Bool -> List Char -> List Char -> Numeral
    body neg sgn rest =
      let (ds, r1) = span isDigit rest in
      case r1 of
        ('/' :: r2) =>
          let (den, r3) = span isDigit r2 in
          if isNil ds || isNil den || not (isNil r3) then NoNumeral else RatioNum neg ds den
        _ => decimal neg sgn ds r1

-- Chez's reader on a validated numeral: correctly rounded.
readDouble : String -> Double
readDouble = cast

-- a ratio as a double: each part correctly rounded, then divided (an exact zero is +0.0)
ratioDouble : Bool -> List Char -> List Char -> Double
ratioDouble neg n d =
  let nv = digitsValue n in
  if nv == 0 then 0.0 else
  let q = cast {to = Double} nv / cast {to = Double} (digitsValue d) in
  if neg then negate q else q

||| strToInt, as Idris's cast: the numeral truncated toward zero, its low 64 bits; no
||| numeral is 0, an infinity or NaN an invalid conversion (Idris's cast fails there too).
parseIntPrim : String -> PrimOpResult
parseIntPrim s = case scanNumeral s of
  NoNumeral => PrimOpPrim (mkPrimInt 0)
  ExactNum neg ds => let v = digitsValue ds in PrimOpPrim (mkPrimInt (if neg then negate v else v))
  RatioNum neg n d =>
    let nv = digitsValue n
        dv = digitsValue d in
    if dv == 0 then PrimOpPrim (mkPrimInt 0)
    else if dv < 18446744073709551616
      then let q = nv `div` dv in PrimOpPrim (mkPrimInt (if neg then negate q else q))
      else intOfDouble (ratioDouble neg n d)  -- a denominator past 2^64: via the double
  InexactNum txt => intOfDouble (readDouble txt)
  _ => PrimOpInvalidConversion
  where
    -- finite iff d - d is 0 (an infinity or NaN gives NaN)
    intOfDouble : Double -> PrimOpResult
    intOfDouble d = if d - d == 0.0 then PrimOpPrim (mkPrimInt (cast {to = Integer} d))
                    else PrimOpInvalidConversion

||| strToDouble, as Idris's cast: the numeral's correctly rounded value; no numeral is
||| 0.0, never an error.
parseDoublePrim : String -> PrimOpResult
parseDoublePrim s = PrimOpPrim (MkPrimDouble value)
  where
    value : Double
    value = case scanNumeral s of
      NoNumeral => 0.0
      ExactNum neg ds => let d = cast {to = Double} (digitsValue ds) in
                         if d == 0.0 then 0.0 else if neg then negate d else d
      RatioNum neg n d => if digitsValue d == 0 then 0.0 else ratioDouble neg n d
      InexactNum txt => readDouble txt
      InfiniteNum neg => if neg then -1.0 / 0.0 else 1.0 / 0.0
      NaNNum => 0.0 / 0.0

-- ===  File-IO fires (the documented purity lie)  =============================
-- Effects execute here via unsafePerformIO around System.File, keeping the
-- applyPrimOp signatures (and every engine's St evaluator) pure. Safety rests
-- on linear World threading (see docs/specs/primitive-semantics-spec).

||| The open-handle tables: handle -> File for ports, handle -> Socket for
||| sockets, each with its own next handle (monotone from 1, never reused, the
||| two spaces separate), so that handle values are the same on every engine.
|||
||| ONE ref, deliberately. Two top-level `unsafePerformIO (newIORef ...)`
||| definitions whose bodies erase to the same closed term compile to the SAME
||| IORef -- `%noinline` stops inlining at use sites, not the sharing of the
||| nullary thunks themselves. When ports and sockets had a ref each, both
||| initialised `(empty, 1)`, a socket registered itself into the port table and
||| teardown applied `closeFile` to a `Socket`, segfaulting any program that
||| left a socket open. One record makes that unrepresentable.
public export
record IOHandles where
  constructor MkIOHandles
  ports : SortedMap Int File
  nextPort : Int
  socks : SortedMap Int Socket
  nextSock : Int

%noinline
ioHandles : IORef IOHandles
ioHandles = unsafePerformIO (newIORef (MkIOHandles empty 1 empty 1))

||| UTF-8 byte length of a String (Idris strings are codepoint sequences).
utf8ByteLength : String -> Int
utf8ByteLength s = foldl (\acc, c => acc + bytes (ord c)) 0 (unpack s)
  where
    bytes : Int -> Int
    bytes cp = if cp < 0x80 then 1 else if cp < 0x800 then 2
               else if cp < 0x10000 then 3 else 4

||| The ceiling of a string that a read returns ((65535 - 1) * 8 bytes); enforced on ALL
||| engines so readAll behaves identically everywhere.
readAllMaxBytes : Int
readAllMaxBytes = 524272

||| Well-formed UTF-8 (RFC 3629): rejects overlongs, the surrogate range
||| D800-DFFF, anything above U+10FFFF, and every truncated or stray
||| continuation byte.
|||
||| Bytes that come from outside the process are not trusted. Without this,
||| Chez decodes a stray byte as a codepoint, and `strLength` could disagree across
||| engines on the same input. It accepts exactly well-formed UTF-8.
utf8Valid : List Bits8 -> Bool
utf8Valid [] = True
utf8Valid (b :: rest) =
  if b <= 0x7F then utf8Valid rest
  else if b >= 0xC2 && b <= 0xDF then seq 1 0x80 0xBF
  else if b == 0xE0 then seq 2 0xA0 0xBF          -- no overlong three-byte form
  else if b >= 0xE1 && b <= 0xEC then seq 2 0x80 0xBF
  else if b == 0xED then seq 2 0x80 0x9F          -- no UTF-16 surrogates
  else if b <= 0xEF then seq 2 0x80 0xBF
  else if b == 0xF0 then seq 3 0x90 0xBF          -- no overlong four-byte form
  else if b >= 0xF1 && b <= 0xF3 then seq 3 0x80 0xBF
  else if b == 0xF4 then seq 3 0x80 0x8F          -- nothing above U+10FFFF
  else False                                      -- 0x80-0xC1 lead, or 0xF5-0xFF
  where
    contOk : Bits8 -> Bool
    contOk c = c >= 0x80 && c <= 0xBF
    seq : Nat -> Bits8 -> Bits8 -> Bool
    seq need lo hi =
      let (cs, tl) = splitAt need rest in
      case cs of
        (c1 :: cont) => length cs == need && c1 >= lo && c1 <= hi
                          && all contOk cont && utf8Valid tl
        [] => False


||| The first `n` bytes of a buffer, without materialising an index list.
bufferBytes : Buffer -> Int -> IO (List Bits8)
bufferBytes buf n = go (n - 1) []
  where
    go : Int -> List Bits8 -> IO (List Bits8)
    go i acc = if i < 0 then pure acc else do
      b <- getBits8 buf i
      go (i - 1) (b :: acc)

||| One UTF-8 decode over the whole accumulated byte run -- never decode
||| per chunk: a chunk boundary can split a codepoint.
bytesToString : List Bits8 -> IO String
bytesToString [] = pure ""
bytesToString bytes = do
  let n = cast (length bytes)
  Just buf <- newBuffer n
    | Nothing => pure ""
  fill buf 0 bytes
  getString buf 0 n
  where
    fill : Buffer -> Int -> List Bits8 -> IO ()
    fill _ _ [] = pure ()
    fill buf i (b :: bs) = do setBits8 buf i b; fill buf (i + 1) bs


ioOpenFile : String -> Mode -> String -> PrimOpResult
ioOpenFile name mode path = unsafePerformIO $ do
  Right f <- openFile path mode
    | Left _ => pure (PrimOpFileError (name ++ ": cannot open '" ++ path ++ "'"))
  hs <- readIORef ioHandles
  let next = hs.nextPort
  writeIORef ioHandles ({ ports := insert next f hs.ports, nextPort := next + 1 } hs)
  pure (PrimOpTuple [MkPrimPort next, MkPrimWorld])

ioPort : String -> Int -> (File -> IO PrimOpResult) -> PrimOpResult
ioPort name h act = unsafePerformIO $ do
  hs <- readIORef ioHandles
  case lookup h hs.ports of
    Nothing => pure (PrimOpFileError (name ++ ": invalid or closed port"))
    Just f => act f

ioCloseFile : Int -> PrimOpResult
ioCloseFile h = ioPort "prim_closeFile" h $ \f => do
  closeFile f
  modifyIORef ioHandles ({ ports $= delete h })
  pure (PrimOpPrim MkPrimWorld)

||| Reads BYTES, not a decoded String: Chez's decoder turns a malformed byte
||| into a codepoint, so a String here cannot be validated -- re-encoding it
||| yields well-formed UTF-8 and the damage is invisible. Byte-at-a-time
||| against the buffered stream with fgetc (`readByte`).
||| The stream calls are `Lib.CStdio`'s, which look their C
||| functions up once rather than on every call.
ioReadLine : Int -> PrimOpResult
ioReadLine h = ioPort "prim_readLine" h $ \f => go f [] 0
  where
    finish : File -> List Bits8 -> Bool -> IO PrimOpResult
    finish f acc sawEof = do
      let bytes = reverse acc
      -- A read error (reading a directory is the reproducible case) ends the
      -- byte loop the same way EOF does, so the stream's error flag is what
      -- separates them. Without this an unreadable port looks like a non-EOF
      -- empty line and spins a readLine loop forever.
      err <- streamError f
      if err then pure (PrimOpFileError "prim_readLine: read error")
        else if not (utf8Valid bytes)
          then pure (PrimOpFileError "prim_readLine: invalid UTF-8 in file")
          else do
            line <- bytesToString bytes
            eof <- streamEof f
            let eofFlag = if isNil bytes && sawEof && eof then 1 else 0
            pure (PrimOpTuple [mkPrimInt eofFlag, MkPrimStr line, MkPrimWorld])
    go : File -> List Bits8 -> Int -> IO PrimOpResult
    go f acc n =
      if n > readAllMaxBytes
        then pure (PrimOpFileError ("prim_readLine: line exceeds "
                                    ++ show readAllMaxBytes ++ " bytes"))
        else do
          b <- readByte f
          if b < 0
            then finish f acc True
            else if b == 10 then finish f acc False else go f (cast b :: acc) (n + 1)

||| Reads BYTES for the same reason as `ioReadLine`. One buffer of the ceiling
||| plus one byte: the extra byte is what detects an oversize file without
||| materialising it.
ioReadAll : Int -> PrimOpResult
ioReadAll h = ioPort "prim_readAll" h $ \f => do
  Just buf <- newBuffer (readAllMaxBytes + 1)
    | Nothing => pure (PrimOpFileError "prim_readAll: read error")
  res <- fill f buf 0
  -- A short read means EOF or error; reading a directory is the reproducible
  -- error case (the open succeeds, the read returns 0 and sets the flag).
  -- Without this the result is a successful empty string.
  err <- streamError f
  case (if err then Nothing else res) of
    Nothing => pure (PrimOpFileError "prim_readAll: read error")
    Just n =>
      if n > readAllMaxBytes
        then pure (PrimOpFileError ("prim_readAll: file exceeds "
                                    ++ show readAllMaxBytes ++ " bytes"))
        else do
          bytes <- bufferBytes buf n
          if not (utf8Valid bytes)
            then pure (PrimOpFileError "prim_readAll: invalid UTF-8 in file")
            else do
              s <- getString buf 0 n
              pure (PrimOpTuple [MkPrimStr s, MkPrimWorld])
  where
    fill : File -> Buffer -> Int -> IO (Maybe Int)
    fill f buf off =
      if off > readAllMaxBytes
        then pure (Just off)          -- over the ceiling; the caller reports it
        else do
          Right got <- readBufferData f buf off (readAllMaxBytes + 1 - off)
            | Left _ => pure Nothing
          if got <= 0 then pure (Just off) else fill f buf (off + got)

||| Writes flush before returning their world: a subsequent read of the same
||| path (any engine, any process) must observe the bytes.
ioWriteString : Int -> String -> PrimOpResult
ioWriteString h str = ioPort "prim_writeString" h $ \f => do
  True <- writeString f str
    | False => pure (PrimOpFileError "prim_writeString: write error")
  -- A buffered write can still fail at the flush (a full filesystem is the
  -- usual case). The flush's result is not looked at, but a failed flush sets
  -- the stream's error flag, and that is tested.
  flushStream f
  err <- streamError f
  if err
    then pure (PrimOpFileError "prim_writeString: write error")
    else pure (PrimOpPrim MkPrimWorld)

||| Close every port left open by an evaluation, emptying the table (handles
||| stay monotone). Half of `closeAllHandles` -- see there for why this is safe.
closeAllPorts : IO ()
closeAllPorts = do
  hs <- readIORef ioHandles
  traverse_ closeFile (values hs.ports)
  writeIORef ioHandles ({ ports := empty } hs)

-- The clock and the sleep: the monotonic clock in nanoseconds; the sleep
-- blocks the one world of an engine that runs in this process.
-- a function of the World, as ioGetLine: a constant would be one clock reading for the run
ioClock : Prim -> PrimOpResult
ioClock _ = unsafePerformIO $ do
  t <- clockTime Monotonic
  pure (PrimOpTuple [mkPrimInt (seconds t * 1000000000 + nanoseconds t), MkPrimWorld])

ioSleep : Integer -> PrimOpResult
ioSleep ns = unsafePerformIO $ do
  let us : Int = cast (div ns 1000)
  case choose (us >= 0) of
    Left prf => usleep us
    Right _ => pure ()
  pure (PrimOpPrim MkPrimWorld)

ioFileExists : String -> PrimOpResult
ioFileExists path = unsafePerformIO $ do
  ex <- exists path
  pure (PrimOpTuple [mkPrimInt (if ex then 1 else 0), MkPrimWorld])

-- stdio fires: an engine of this process runs inside the client, so these hit
-- the process's own stdin/stdout/stderr directly.
ioPutStr : File -> String -> String -> PrimOpResult
ioPutStr h name str = unsafePerformIO $ do
  True <- writeString h str
    | False => pure (PrimOpFileError (name ++ ": write error"))
  flushStream h
  pure (PrimOpPrim MkPrimWorld)

-- Takes the world Prim as a runtime argument: a NULLARY definition would be
-- lifted to a CAF and the read would execute exactly once, its result cached.
%noinline
ioGetLine : Prim -> PrimOpResult
ioGetLine _ = unsafePerformIO $ do
  Just line <- readLine stdin
    | Nothing => pure (PrimOpFileError "prim_getLine: read error")
  let stripped = if isSuffixOf "\n" line
                   then substr 0 (minus (length line) 1) line
                   else line
  -- Same ceiling as readLine: a larger reply is refused on every engine,
  -- so accepting it here would make the engines disagree.
  if utf8ByteLength stripped > readAllMaxBytes
    then pure (PrimOpFileError ("prim_getLine: line exceeds "
                                ++ show readAllMaxBytes ++ " bytes"))
    else if line == ""
      then do eof <- streamEof stdin
              pure (PrimOpTuple [mkPrimInt (if eof then 1 else 0), MkPrimStr "", MkPrimWorld])
      else pure (PrimOpTuple [mkPrimInt 0, MkPrimStr stripped, MkPrimWorld])

||| A code point read (`readCodePoint`) as the fire's result: {code point, world}, -1 at
||| the end of the stream. The messages are the same on every engine.
charFired : String -> String -> CharRead -> PrimOpResult
charFired _ _ (CodePoint c) = PrimOpTuple [mkPrimInt (cast c), MkPrimWorld]
charFired _ _ EndOfInput = PrimOpTuple [mkPrimInt (-1), MkPrimWorld]
charFired name _ ReadError = PrimOpFileError (name ++ ": read error")
charFired name what BadUtf8 = PrimOpFileError (name ++ ": invalid UTF-8 " ++ what)

-- A World argument, as ioGetLine's: a nullary fire would be a CAF, read once.
%noinline
ioGetChar : Prim -> PrimOpResult
ioGetChar _ = unsafePerformIO $ charFired "prim_getChar" "on stdin" <$> readCodePoint stdin

%noinline
ioStdinEof : Prim -> PrimOpResult
ioStdinEof _ = unsafePerformIO $ do
  eof <- streamEof stdin
  pure (PrimOpTuple [mkPrimInt (if eof then 1 else 0), MkPrimWorld])

ioReadChar : Int -> PrimOpResult
ioReadChar h = ioPort "prim_readChar" h $ \f => charFired "prim_readChar" "in file" <$> readCodePoint f

ioFileEof : Int -> PrimOpResult
ioFileEof h = ioPort "prim_fileEof" h $ \f => do
  eof <- streamEof f
  pure (PrimOpTuple [mkPrimInt (if eof then 1 else 0), MkPrimWorld])

ioDeleteFile : String -> PrimOpResult
ioDeleteFile path = unsafePerformIO $ do
  Right () <- removeFile path
    | Left _ => pure (PrimOpFileError ("prim_deleteFile: cannot delete '" ++ path ++ "'"))
  pure (PrimOpPrim MkPrimWorld)

-- ===  Socket fires  ==========================================================
-- Same purity lie, TCP flavour. The engines of this process fire through the
-- stock network package.
-- Error message strings are the same on every engine.

||| Register an accepted/connected/listening socket, returning its handle.
||| The socket handle space is separate from the port one; both live in
||| `ioHandles` and both are monotone from 1 (see there).
ioSockRegister : Socket -> IO Prim
ioSockRegister sock = do
  hs <- readIORef ioHandles
  let next = hs.nextSock
  writeIORef ioHandles ({ socks := insert next sock hs.socks, nextSock := next + 1 } hs)
  pure (MkPrimSocket next)

ioSock : String -> Int -> (Socket -> IO PrimOpResult) -> PrimOpResult
ioSock name h act = unsafePerformIO $ do
  hs <- readIORef ioHandles
  case lookup h hs.socks of
    Nothing => pure (PrimOpSocketError (name ++ ": invalid or closed socket"))
    Just s => act s

||| Close every port and socket an evaluation left open, emptying both tables
||| (handles stay monotone). Neither handle can outlive its evaluation -- one
||| escaping into the result is a LiteralReconstructionError -- so nothing can
||| legitimately hold one afterwards; this gives the in-process engines the
||| per-run handle lifetime.
||| Call it at the end of an evaluation, or a REPL
||| session accumulates a descriptor per unclosed handle -- and an unclosed
||| listening socket keeps its TCP port bound as well.
export
closeAllHandles : IO ()
closeAllHandles = do
  closeAllPorts
  hs <- readIORef ioHandles
  traverse_ close (values hs.socks)
  writeIORef ioHandles ({ socks := empty } hs)

||| UTF-8 bytes of a String (setString writes UTF-8 into the buffer).
stringToBytes : String -> IO (List Bits8)
stringToBytes "" = pure []
stringToBytes s = do
  let n = stringByteLength s
  Just buf <- newBuffer n
    | Nothing => pure []
  setString buf 0 s
  traverse (getBits8 buf) [0..(n - 1)]

||| Send every byte; resumes at a BYTE offset on a partial send (a String
||| resume would land mid-codepoint on multibyte text).
sendAllBytes : Socket -> List Bits8 -> IO Bool
sendAllBytes sock [] = pure True
sendAllBytes sock bytes = do
  Right n <- sendBytes sock bytes
    | Left _ => pure False
  if n <= 0
    then pure False
    else sendAllBytes sock (drop (integerToNat (cast n)) bytes)

ioSockListen : Integer -> PrimOpResult
ioSockListen port =
  if port < 0 || port > 65535
    then PrimOpSocketError ("prim_sockListen: port out of range: " ++ show port)
    else unsafePerformIO $ do
      -- One unified failure message for the
      -- socket/bind/listen stages (the same on every engine).
      let failMsg = PrimOpSocketError ("prim_sockListen: cannot listen on port " ++ show port)
      Right sock <- socket AF_INET Stream 0
        | Left _ => pure failMsg
      0 <- bind sock Nothing (cast port)
        | _ => do close sock
                  pure failMsg
      0 <- listen sock
        | _ => do close sock
                  pure failMsg
      actual <- getSockPort sock
      h <- ioSockRegister sock
      pure (PrimOpTuple [h, mkPrimInt (cast actual), MkPrimWorld])

ioSockAccept : Int -> PrimOpResult
ioSockAccept h = ioSock "prim_sockAccept" h $ \sock => do
  Right (conn, _) <- accept sock
    | Left _ => pure (PrimOpSocketError "prim_sockAccept: accept failed")
  hc <- ioSockRegister conn
  pure (PrimOpTuple [hc, MkPrimWorld])

ioSockConnect : String -> Integer -> PrimOpResult
ioSockConnect host port =
  if port < 0 || port > 65535
    then PrimOpSocketError ("prim_sockConnect: port out of range: " ++ show port)
    else unsafePerformIO $ do
      let failMsg = PrimOpSocketError ("prim_sockConnect: cannot connect to '"
                                       ++ host ++ ":" ++ show port ++ "'")
      Right sock <- socket AF_INET Stream 0
        | Left _ => pure failMsg
      0 <- connect sock (Hostname host) (cast port)
        | _ => do close sock
                  pure failMsg
      hc <- ioSockRegister sock
      pure (PrimOpTuple [hc, MkPrimWorld])

||| The empty send is a local no-op on ALL engines
||| (the putStr precedent).
ioSockSend : Int -> String -> PrimOpResult
ioSockSend h str = ioSock "prim_sockSend" h $ \sock =>
  if str == ""
    then pure (PrimOpPrim MkPrimWorld)
    else do
      bytes <- stringToBytes str
      True <- sendAllBytes sock bytes
        | False => pure (PrimOpSocketError "prim_sockSend: send failed")
      pure (PrimOpPrim MkPrimWorld)

||| readLine's EOF discipline over a socket: eof 1 iff zero bytes arrived
||| before an orderly peer close; else 0 and the line without its '\n'.
ioSockRecvLine : Int -> PrimOpResult
ioSockRecvLine h = ioSock "prim_sockRecvLine" h $ \sock => go sock [] 0
  where
    finish : List Bits8 -> IO PrimOpResult
    finish acc =
      let bytes = reverse acc in
      if not (utf8Valid bytes)
        then pure (PrimOpSocketError "prim_sockRecvLine: invalid UTF-8 in received data")
        else do
          line <- bytesToString bytes
          pure (PrimOpTuple [mkPrimInt 0, MkPrimStr line, MkPrimWorld])
    go : Socket -> List Bits8 -> Int -> IO PrimOpResult
    go sock acc n =
      if n > readAllMaxBytes
        then pure (PrimOpSocketError ("prim_sockRecvLine: line exceeds "
                                      ++ show readAllMaxBytes ++ " bytes"))
        else do
          Right [b] <- recvBytes sock 1
            | Left 0 => if n == 0
                          then pure (PrimOpTuple [mkPrimInt 1, MkPrimStr "", MkPrimWorld])
                          else finish acc
            | _ => pure (PrimOpSocketError "prim_sockRecvLine: receive failed")
          if b == 10
            then finish acc
            else go sock (b :: acc) (n + 1)

||| Everything until the peer closes; the 524272-byte string ceiling applies.
ioSockRecvAll : Int -> PrimOpResult
ioSockRecvAll h = ioSock "prim_sockRecvAll" h $ \sock => go sock [] 0
  where
    go : Socket -> List (List Bits8) -> Int -> IO PrimOpResult
    go sock chunks n = do
      res <- recvBytes sock 65536
      case res of
        Left 0 =>
          let bytes = concat (reverse chunks) in
          if not (utf8Valid bytes)
            then pure (PrimOpSocketError "prim_sockRecvAll: invalid UTF-8 in received data")
            else do
              str <- bytesToString bytes
              pure (PrimOpTuple [MkPrimStr str, MkPrimWorld])
        Left _ => pure (PrimOpSocketError "prim_sockRecvAll: receive failed")
        Right bytes =>
          let n' = n + cast (length bytes) in
          if n' > readAllMaxBytes
            then pure (PrimOpSocketError ("prim_sockRecvAll: stream exceeds "
                                          ++ show readAllMaxBytes ++ " bytes"))
            else go sock (bytes :: chunks) n'

ioSockClose : Int -> PrimOpResult
ioSockClose h = ioSock "prim_sockClose" h $ \sock => do
  close sock
  modifyIORef ioHandles ({ socks $= delete h })
  pure (PrimOpPrim MkPrimWorld)

||| Fire a saturated arity-2 primitive. `Nothing` means "not an arity-2 op,
||| or a non-integer argument" -- callers turn that into an engine error.
||| Payloads are wrap-invariant ([-2^63, 2^63)), so Integer comparison agrees
||| bit-for-bit with a comparison of 64-bit integers.
export
applyPrimOp2 : Prim -> Prim -> Prim -> Maybe PrimOpResult
applyPrimOp2 MkPrimPlusInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (a + b)))
applyPrimOp2 MkPrimSubInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (a - b)))
applyPrimOp2 MkPrimMulInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (a * b)))
applyPrimOp2 MkPrimEqInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a == b))
applyPrimOp2 MkPrimIOArraySame (MkPrimIOArray i _) (MkPrimIOArray j _) = Just (PrimOpBool (i == j))
applyPrimOp2 MkPrimSTArraySame (MkPrimIOArray i _) (MkPrimIOArray j _) = Just (PrimOpBool (i == j))
applyPrimOp2 MkPrimNeInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a /= b))
applyPrimOp2 MkPrimLtInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a < b))
applyPrimOp2 MkPrimLeInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a <= b))
applyPrimOp2 MkPrimGtInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a > b))
applyPrimOp2 MkPrimGeInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpBool (a >= b))
applyPrimOp2 MkPrimQuotInt (MkPrimInt a) (MkPrimInt 0) = Just PrimOpDivByZero
applyPrimOp2 MkPrimQuotInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (quotI a b)))
applyPrimOp2 MkPrimRemInt (MkPrimInt a) (MkPrimInt 0) = Just PrimOpDivByZero
applyPrimOp2 MkPrimRemInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (remI a b)))
applyPrimOp2 MkPrimModInt (MkPrimInt a) (MkPrimInt 0) = Just PrimOpDivByZero
applyPrimOp2 MkPrimModInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (modI a b)))
-- Chez's logand/ash are infinite two's complement: on 64-bit values they agree with a machine's.
applyPrimOp2 MkPrimAndInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (a .&. b)))
applyPrimOp2 MkPrimOrInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (a .|. b)))
applyPrimOp2 MkPrimXorInt (MkPrimInt a) (MkPrimInt b) = Just (PrimOpPrim (mkPrimInt (xor a b)))
applyPrimOp2 MkPrimShiftLInt (MkPrimInt a) (MkPrimInt n) = Just (PrimOpPrim (mkPrimInt (shiftL a (shiftCount n))))
applyPrimOp2 MkPrimShiftRInt (MkPrimInt a) (MkPrimInt n) = Just (PrimOpPrim (mkPrimInt (shiftR a (shiftCount n))))
applyPrimOp2 MkPrimUShiftRInt (MkPrimInt a) (MkPrimInt n) =
  Just (PrimOpPrim (mkPrimInt (shiftR (if a < 0 then a + 18446744073709551616 else a) (shiftCount n))))
-- IEEE native: divDouble 1.0 0.0 is +inf.0, not an error; NaN comparisons are False.
applyPrimOp2 MkPrimPlusDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpPrim (MkPrimDouble (a + b)))
applyPrimOp2 MkPrimSubDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpPrim (MkPrimDouble (a - b)))
applyPrimOp2 MkPrimMulDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpPrim (MkPrimDouble (a * b)))
applyPrimOp2 MkPrimDivDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpPrim (MkPrimDouble (a / b)))
applyPrimOp2 MkPrimEqDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a == b))
applyPrimOp2 MkPrimNeDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a /= b))
applyPrimOp2 MkPrimLtDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a < b))
applyPrimOp2 MkPrimLeDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a <= b))
applyPrimOp2 MkPrimGtDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a > b))
applyPrimOp2 MkPrimGeDouble (MkPrimDouble a) (MkPrimDouble b) = Just (PrimOpBool (a >= b))
-- String indices/counts are codepoints (Idris length/strIndex are codepoint-
-- based on Chez); comparisons are codepoint-lexicographic, which is the
-- bytewise order of the UTF-8 encoding.
applyPrimOp2 MkPrimCodePointAt (MkPrimInt n) (MkPrimStr s) =
  if n < 0 || n >= natToInteger (length s)
    then Just PrimOpIndexRange
    else Just (PrimOpPrim (mkPrimInt (cast (ord (assert_total (strIndex s (cast n)))))))
-- take/drop clamp: integerToNat floors negatives to 0; Chez string-substr
-- clamps the high end -- total by construction, the same on every engine.
applyPrimOp2 MkPrimStrTake (MkPrimInt n) (MkPrimStr s) =
  Just (PrimOpPrim (MkPrimStr (substr 0 (integerToNat n) s)))
applyPrimOp2 MkPrimStrDrop (MkPrimInt n) (MkPrimStr s) =
  Just (PrimOpPrim (MkPrimStr (substr (integerToNat n) (length s) s)))
applyPrimOp2 MkPrimStrAppend (MkPrimStr a) (MkPrimStr b) = Just (PrimOpPrim (MkPrimStr (a ++ b)))
applyPrimOp2 MkPrimEqStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a == b))
applyPrimOp2 MkPrimNeStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a /= b))
applyPrimOp2 MkPrimLtStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a < b))
applyPrimOp2 MkPrimLeStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a <= b))
applyPrimOp2 MkPrimGtStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a > b))
applyPrimOp2 MkPrimGeStr (MkPrimStr a) (MkPrimStr b) = Just (PrimOpBool (a >= b))
-- File IO (strict; World last, effects in the fires above).
applyPrimOp2 MkPrimOpenFileIn (MkPrimStr s) MkPrimWorld = Just (ioOpenFile "prim_openFileIn" Read s)
applyPrimOp2 MkPrimOpenFileOut (MkPrimStr s) MkPrimWorld = Just (ioOpenFile "prim_openFileOut" WriteTruncate s)
applyPrimOp2 MkPrimCloseFile (MkPrimPort h) MkPrimWorld = Just (ioCloseFile h)
applyPrimOp2 MkPrimReadLine (MkPrimPort h) MkPrimWorld = Just (ioReadLine h)
applyPrimOp2 MkPrimReadAll (MkPrimPort h) MkPrimWorld = Just (ioReadAll h)
applyPrimOp2 MkPrimReadChar (MkPrimPort h) MkPrimWorld = Just (ioReadChar h)
applyPrimOp2 MkPrimFileEof (MkPrimPort h) MkPrimWorld = Just (ioFileEof h)
applyPrimOp2 MkPrimFileExists (MkPrimStr s) MkPrimWorld = Just (ioFileExists s)
applyPrimOp2 MkPrimSleep (MkPrimInt ns) MkPrimWorld = Just (ioSleep ns)
applyPrimOp2 MkPrimDeleteFile (MkPrimStr s) MkPrimWorld = Just (ioDeleteFile s)
applyPrimOp2 MkPrimPutStr (MkPrimStr s) MkPrimWorld = Just (ioPutStr stdout "prim_putStr" s)
applyPrimOp2 MkPrimPutErr (MkPrimStr s) MkPrimWorld = Just (ioPutStr stderr "prim_putErr" s)
-- Sockets (strict; World last, effects in the fires above).
applyPrimOp2 MkPrimSockListen (MkPrimInt p) MkPrimWorld = Just (ioSockListen p)
applyPrimOp2 MkPrimSockAccept (MkPrimSocket h) MkPrimWorld = Just (ioSockAccept h)
applyPrimOp2 MkPrimSockRecvLine (MkPrimSocket h) MkPrimWorld = Just (ioSockRecvLine h)
applyPrimOp2 MkPrimSockRecvAll (MkPrimSocket h) MkPrimWorld = Just (ioSockRecvAll h)
applyPrimOp2 MkPrimSockClose (MkPrimSocket h) MkPrimWorld = Just (ioSockClose h)
applyPrimOp2 _ _ _ = Nothing

||| Fire a saturated arity-1 primitive (conversions).
export
applyPrimOp1 : Prim -> Prim -> Maybe PrimOpResult
applyPrimOp1 MkPrimIntToDouble (MkPrimInt i) = Just (PrimOpPrim (MkPrimDouble (cast i)))
applyPrimOp1 MkPrimDoubleToInt (MkPrimDouble d) =
  -- cast Double -> Integer truncates toward zero but KILLS the process on
  -- NaN/inf (Chez exact). NaN fails both comparisons; -2^63 is exactly
  -- representable and allowed. The same predicate on every engine.
  if not (d >= -9223372036854775808.0 && d < 9223372036854775808.0)
    then Just PrimOpInvalidConversion
    else Just (PrimOpPrim (mkPrimInt (cast d)))
applyPrimOp1 MkPrimStrLength (MkPrimStr s) =
  Just (PrimOpPrim (mkPrimInt (natToInteger (length s))))
applyPrimOp1 MkPrimStrFromCodePoint (MkPrimInt i) =
  -- Unicode scalar values only: chr on a surrogate raises an uncatchable
  -- Chez exception. The same predicate on every engine.
  if i < 0 || i > 0x10FFFF || (i >= 0xD800 && i <= 0xDFFF)
    then Just PrimOpInvalidConversion
    else Just (PrimOpPrim (MkPrimStr (strCons (chr (cast i)) "")))
applyPrimOp1 MkPrimIntToStr (MkPrimInt i) = Just (PrimOpPrim (MkPrimStr (show i)))
applyPrimOp1 MkPrimStrToInt (MkPrimStr s) = Just (parseIntPrim s)
applyPrimOp1 MkPrimSqrtDouble (MkPrimDouble d) = Just (PrimOpPrim (MkPrimDouble (sqrt d)))
applyPrimOp1 MkPrimFloorDouble (MkPrimDouble d) = Just (PrimOpPrim (MkPrimDouble (floor d)))
applyPrimOp1 MkPrimCeilDouble (MkPrimDouble d) = Just (PrimOpPrim (MkPrimDouble (ceiling d)))
applyPrimOp1 MkPrimRoundDouble (MkPrimDouble d) = Just (PrimOpPrim (MkPrimDouble (roundD d)))
applyPrimOp1 MkPrimTruncDouble (MkPrimDouble d) = Just (PrimOpPrim (MkPrimDouble (truncD d)))
applyPrimOp1 MkPrimError (MkPrimStr s) = Just (PrimOpError s)
applyPrimOp1 MkPrimDoubleToStr (MkPrimDouble d) = Just (PrimOpPrim (MkPrimStr (show d)))
applyPrimOp1 MkPrimStrToDouble (MkPrimStr s) = Just (parseDoublePrim s)
applyPrimOp1 MkPrimGetLine w@MkPrimWorld = Just (ioGetLine w)
applyPrimOp1 MkPrimClock w@MkPrimWorld = Just (ioClock w)
applyPrimOp1 MkPrimGetChar w@MkPrimWorld = Just (ioGetChar w)
applyPrimOp1 MkPrimStdinEof w@MkPrimWorld = Just (ioStdinEof w)
applyPrimOp1 MkPrimIOArrayLength (MkPrimIOArray _ n) = Just (PrimOpPrim (mkPrimInt (cast n)))
applyPrimOp1 MkPrimSTArrayLength (MkPrimIOArray _ n) = Just (PrimOpPrim (mkPrimInt (cast n)))
applyPrimOp1 _ _ = Nothing

||| Fire a saturated arity-3 primitive (file/socket writes and connect).
export
applyPrimOp3 : Prim -> Prim -> Prim -> Prim -> Maybe PrimOpResult
applyPrimOp3 MkPrimWriteString (MkPrimPort h) (MkPrimStr s) MkPrimWorld = Just (ioWriteString h s)
applyPrimOp3 MkPrimSockConnect (MkPrimStr host) (MkPrimInt p) MkPrimWorld = Just (ioSockConnect host p)
applyPrimOp3 MkPrimSockSend (MkPrimSocket h) (MkPrimStr s) MkPrimWorld = Just (ioSockSend h s)
applyPrimOp3 _ _ _ _ = Nothing
