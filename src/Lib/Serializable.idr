module Lib.Serializable

import Data.Buffer
import Data.IORef

import System
private
InitialSizeInBytes : Int -- 4 KB
InitialSizeInBytes = 4 * 1024

private
GrowthFactor : Int
GrowthFactor = 2

public export
data Mode = R | W

||| A safe wrapper around native dynamic byte array
export
record ArrayBuffer (0 m : Mode) where
  constructor MkArrayBuffer
  ||| Pointer to the byte array
  ptr : IORef Buffer
  ||| The allocated size of the buffer
  size : IORef Int
  ||| Index of the next byte to write (W)
  ||| Index of the next byte to read  (R)
  offset : IORef Int

private
resize : ArrayBuffer W -> Int -> IO ()
resize buf newsize = Prelude.do
  ptr <- readIORef buf.ptr
  size <- readIORef buf.size
  offset <- readIORef buf.offset
  let True = newsize >= offset
    | False => die "Can't resize buffer: new size is too small"
  Just ptr <- resizeBuffer ptr newsize
    | _ => die "Can't resize buffer: OOM"
  writeIORef buf.ptr ptr
  writeIORef buf.size newsize

private
ensureSize : ArrayBuffer W -> Int -> IO ()
ensureSize buf wanted = Prelude.do
  size <- readIORef buf.size
  when (size < wanted) $ Prelude.do
    resize buf (max (GrowthFactor * size) wanted)

private
writeBits8 : ArrayBuffer W -> Bits8 -> IO ()
writeBits8 buf v = do
  offset <- readIORef buf.offset
  ensureSize buf (1 + offset)
  ptr <- readIORef buf.ptr
  setBits8 ptr offset v
  writeIORef buf.offset (1 + offset)

private
writeBits16 : ArrayBuffer W -> Bits16 -> IO ()
writeBits16 buf v = do
  offset <- readIORef buf.offset
  ensureSize buf (2 + offset)
  ptr <- readIORef buf.ptr
  setBits16 ptr offset v
  writeIORef buf.offset (2 + offset)

private
writeBits32 : ArrayBuffer W -> Bits32 -> IO ()
writeBits32 buf v = do
  offset <- readIORef buf.offset
  ensureSize buf (4 + offset)
  ptr <- readIORef buf.ptr
  setBits32 ptr offset v
  writeIORef buf.offset (4 + offset)

private
writeBits64 : ArrayBuffer W -> Bits64 -> IO ()
writeBits64 buf v = do
  offset <- readIORef buf.offset
  ensureSize buf (8 + offset)
  ptr <- readIORef buf.ptr
  setBits64 ptr offset v
  writeIORef buf.offset (8 + offset)

private
readBits8 : ArrayBuffer R -> IO Bits8
readBits8 buf = Prelude.do
  size <- readIORef buf.size
  offset <- readIORef buf.offset
  when (offset + 1 > size) $
    die "Can't read Bits8: EOB"
  ptr <- readIORef buf.ptr
  v <- getBits8 ptr offset
  writeIORef buf.offset (offset + 1)
  pure v

private
readBits16 : ArrayBuffer R -> IO Bits16
readBits16 buf = Prelude.do
  size <- readIORef buf.size
  offset <- readIORef buf.offset
  when (offset + 2 > size) $
    die "Can't read Bits16: EOB"
  ptr <- readIORef buf.ptr
  v <- getBits16 ptr offset
  writeIORef buf.offset (offset + 2)
  pure v

private
readBits32 : ArrayBuffer R -> IO Bits32
readBits32 buf = Prelude.do
  size <- readIORef buf.size
  offset <- readIORef buf.offset
  when (offset + 4 > size) $
    die "Can't read Bits32: EOB"
  ptr <- readIORef buf.ptr
  v <- getBits32 ptr offset
  writeIORef buf.offset (offset + 4)
  pure v

private
readBits64 : ArrayBuffer R -> IO Bits64
readBits64 buf = Prelude.do
  size <- readIORef buf.size
  offset <- readIORef buf.offset
  when (offset + 8 > size) $
    die "Can't read Bits64: EOB"
  ptr <- readIORef buf.ptr
  v <- getBits64 ptr offset
  writeIORef buf.offset (offset + 8)
  pure v

export
new : IO (ArrayBuffer W)
new = do
  Just ptr <- newBuffer InitialSizeInBytes
    | _ => die "Can't allocated buffer: OOM"
  pure (MkArrayBuffer !(newIORef ptr) !(newIORef InitialSizeInBytes) !(newIORef 0))

||| Contents length
export
len : ArrayBuffer W -> IO Int
len buf = readIORef buf.offset

export
underlying : ArrayBuffer W -> IO Buffer
underlying buf = readIORef buf.ptr

export
from : Buffer -> Int -> Int -> IO (ArrayBuffer R)
from buf size offset = pure $ MkArrayBuffer !(newIORef buf) !(newIORef size) !(newIORef offset)

public export
interface Serializable a where
  read : ArrayBuffer R -> IO a
  write : ArrayBuffer W -> a -> IO ()

export
Serializable Bits8 where
  read = readBits8
  write = writeBits8

export
Serializable Bits16 where
  read = readBits16
  write = writeBits16

export
Serializable Bits32 where
  read = readBits32
  write = writeBits32

export
Serializable Bits64 where
  read = readBits64
  write = writeBits64

export
Serializable a => Serializable b => Serializable (a, b) where
  read buf = pure (!(read buf), !(read buf))
  write buf (x, y) = do
    write buf x
    write buf y
