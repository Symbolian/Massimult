module LambdaMachine.ReplCommands

%default total

||| One REPL command: both spellings and the purpose line of `:h`.
public export
record ReplCmd where
  constructor MkReplCmd
  short : String
  long : String
  purpose : String

||| Every command the REPL parser accepts, in the order `:h` lists them.
export
commands : List ReplCmd
commands =
  [ MkReplCmd "l" "load" "Load a file"
  , MkReplCmd "r" "reload" "Reload current file"
  , MkReplCmd "e" "eval" "Evaluate file or expression"
  , MkReplCmd "ty" "type" "Show the type of an expression"
  , MkReplCmd "n" "engine" "Show or set evaluation engine       (:h n :h engine)"
  , MkReplCmd "c" "compile" "Compile without evaluating"
  , MkReplCmd "d" "display" "Inspect internal representations    (:h d :h display)"
  , MkReplCmd "p" "setup" "Set evaluation parameters           (:h p :h setup)"
  , MkReplCmd "u" "debug" "Debug and reconstruction            (:h u :h debug)"
  , MkReplCmd "h" "help" "Show this summary"
  , MkReplCmd "q" "quit" "Exit the Repl"
  ]

||| `:l`, `:load`, ..: what the first word of a line completes to.
export
commandSpellings : List String
commandSpellings = concatMap (\c => [":" ++ c.short, ":" ++ c.long]) commands

||| `:u` stages of the way to LambdaBase, in their order (the `Debug` clauses of the REPL).
export
debugStages : List (String, String)
debugStages =
  [ ("unliterate", "Strip literate syntax")
  , ("removepatterns", "Remove pattern matches")
  , ("removeunused", "Remove unused definitions")
  , ("setconstructorindexes", "Assign constructor indices")
  , ("removerecursion", "Remove recursion")
  , ("removeletexprs", "Remove let expressions")
  , ("tolambdabase", "Lower to LambdaBase")
  ]

||| `:u` stages of an evaluation and of the way back to a typed value.
export
debugStagesBack : List (String, String)
debugStagesBack =
  [ ("eval", "!! Actual reduction")
  , ("normalizelambda", "Normalize lambda terms")
  , ("tolambdamachine", "Lower to LambdaMachine IR")
  , ("recoverliterals", "Recover literals")
  ]

export
debugStageNames : List String
debugStageNames = map fst (debugStages ++ debugStagesBack)

||| `:d` items (the `Display` clauses of the REPL).
export
displayItems : List (String, String)
displayItems =
  [ ("t", "Show current type environment")
  , ("o", "Show original lambda base program")
  , ("p", "Show transformed program")
  , ("b", "Show lambda base program")
  , ("br", "Show output lambda base term")
  , ("r", "Show current evaluation result")
  ]

||| The engines `:n` accepts (the `Engine` clauses of the REPL).
export
engineNames : List String
engineNames = ["Lambda", "Matrima"]

||| `:p` items (the setup parser); each takes an optional `=value`.
export
setupItems : List (String, String)
setupItems =
  [ ("debug", "Debug level, a sum: 1 report reduction counts, 4 trace (default 3)")
  , ("threads", "Workers at the endpoint (0 leaves the number to it)")
  , ("cells", "Maximum number of cells of a run at the endpoint")
  , ("profile", "One of the endpoint's profiles, by name")
  , ("endpoint", "The endpoint: a program or the https address of a service (:p endpoint=NAME)")
  ]

||| The topics `:h` knows (both spellings of the commands that have a page).
export
helpTopics : List String
helpTopics = ["display", "d", "setup", "p", "debug", "u", "engine", "n"]
