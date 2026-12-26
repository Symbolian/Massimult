module StdioOrder

-- Effects in order, the last one included: nothing after it demands its World.
main : IO ()
main = putStr "a" >> putStr "b"
