-- One-shot loopback peer for the socket pools; it publishes its ephemeral port in
-- scratch_port.txt (in the current directory). Usage: peer bad|trunc|silent|long|clients N
--   bad, trunc: send bytes no LambdaM program can send (every String primop refuses bad UTF-8)
--   silent: accept, read nothing for a second, hang up (a send to it blocks, then fails)
--   clients N: the reverse direction: poll for the port a LambdaM
--     server published in scratch_port.txt, open N connections and one more that stays
--     silent, send one line on each of the N, read each reply, write the verdict to
--     scratch_verdict.txt, then close the silent one after a second and the others
module Peer

import Data.String
import Network.Socket
import Network.Socket.Raw
import System
import System.File

%default covering

%foreign "C:rename,libc 6"
prim__rename : String -> String -> PrimIO Int

payload : String -> Maybe (List Bits8)
payload "bad" = Just [0x61, 0x80, 0x62]   -- lone continuation byte: no lead
payload "trunc" = Just [0x61, 0xC3]       -- two-byte lead with its continuation missing
payload "silent" = Just []
payload "long" = Just (replicate 524273 0x61 ++ [0x0A]) -- one byte over the line limit, newline in the same send
payload _ = Nothing

fail : String -> IO a
fail msg = do
  _ <- fPutStrLn stderr ("peer: " ++ msg)
  exitWith (ExitFailure 1)

-- The port the LambdaM server wrote: a whole line, polled for (the file appears before its
-- content does).
portFromFile : Nat -> IO Int
portFromFile 0 = fail "scratch_port.txt never got a port"
portFromFile (S k) = do
  Right s <- readFile "scratch_port.txt"
    | Left _ => do usleep 20000; portFromFile k
  case isSuffixOf "\n" s of
    False => do usleep 20000; portFromFile k
    True => case parseInteger {a = Int} (trim s) of
      Just p => pure p
      Nothing => fail ("scratch_port.txt holds no port: " ++ show s)

connectTo : Int -> IO Socket
connectTo port = do
  Right c <- socket AF_INET Stream 0
    | Left e => fail ("socket: " ++ show e)
  0 <- connect c (IPv4Addr 127 0 0 1) port
    | e => fail ("connect: " ++ show e)
  pure c

clients : Nat -> IO ()
clients n = do
  port <- portFromFile 500
  conns <- traverse (\_ => connectTo port) [1 .. n]
  silent <- connectTo port
  for_ (zip [1 .. n] conns) $ \(k, c) => do
    Right _ <- send c ("client " ++ show k ++ "\n")
      | Left e => fail ("send: " ++ show e)
    pure ()
  replies <- for conns $ \c => do
    Right (r, _) <- recv c 4096
      | Left e => fail ("recv: " ++ show e)
    pure r
  let ok = all (\(k, r) => r == "echo: client " ++ show k ++ "\n") (zip [1 .. n] replies)
  Right () <- writeFile "scratch_verdict.txt"
                (if ok then "others served before silent close\n" else "a reply was wrong: " ++ show replies ++ "\n")
    | Left e => fail ("scratch_verdict.txt: " ++ show e)
  usleep 1000000
  close silent
  traverse_ close conns

main : IO ()
main = do
  args <- getArgs
  case args of
    [_, "clients", k] => case parsePositive {a = Nat} k of
      Just n => clients n
      Nothing => fail "usage: peer clients N"
    [_, which] => do
      let Just bytes = payload which
        | Nothing => fail ("no payload " ++ which)
      Right srv <- socket AF_INET Stream 0
        | Left e => fail ("socket: " ++ show e)
      0 <- bind srv (Just (IPv4Addr 127 0 0 1)) 0
        | e => fail ("bind: " ++ show e)
      0 <- listen srv
        | e => fail ("listen: " ++ show e)
      port <- getSockPort srv
      -- publish atomically: the client polls for the file and must never see half a number
      Right () <- writeFile "scratch_port.tmp" (show port ++ "\n")
        | Left e => fail ("scratch_port.tmp: " ++ show e)
      0 <- primIO (prim__rename "scratch_port.tmp" "scratch_port.txt")
        | _ => fail "rename scratch_port.tmp"
      Right (conn, _) <- accept srv
        | Left e => fail ("accept: " ++ show e)
      if which == "silent"
        then usleep 1000000   -- unread data at the close resets the connection
        else ignore (sendBytes conn bytes)
      close conn
      close srv
    _ => fail "usage: peer bad|trunc|silent|long|clients N"
