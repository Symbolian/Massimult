module LambdaMachine.Help

import Data.String
import LambdaMachine.ReplCommands

export
versionString : String
versionString = "0.4.0"

engineDescriptions : List (String, String)
engineDescriptions =
  [ ("Lambda", "The reference evaluator of LambdaBase, inside this client (no store, no processes)")
  , ("Matrima", "The parallel machine, at an endpoint: a program or a service, found by --endpoint, $MATRIMA_ENDPOINT, $MATRIMA_HOME or the search path")
  ]

||| One help line: the item padded to `width`, then its description.
row : Nat -> String -> String -> String
row width name desc = "   " ++ padRight width ' ' name ++ " " ++ desc ++ "\n"

rows : Nat -> String -> List (String, String) -> String
rows width pfx = concatMap (\(name, desc) => row width (pfx ++ name) desc)

engineDescriptionString : String
engineDescriptionString =
  rows 15 "" (filter (\(name, _) => elem name engineNames) engineDescriptions)

export
helpText : String
helpText =
  "LambdaMachine " ++ versionString ++ "\n" ++ """
---------------------------------
   Command         Purpose

""" ++ "\n" ++ concatMap (\c => row 15 (padRight 4 ' ' (":" ++ c.short) ++ ":" ++ c.long) c.purpose) commands ++ """

   Tab completes the commands, their arguments and the file names after :l.
"""

displayHelp : String
displayHelp =
  """
:display — View internal program state
---------------------------------------
""" ++ "\n" ++ rows 18 ":d " displayItems

debugHelp : String
debugHelp =
  """
:debug — Fine-grained debug and reconstruction
-----------------------------------------------
  The way to LambdaBase:
""" ++ "\n" ++ rows 24 ":u " debugStages ++ """
  Evaluation and the way back:
""" ++ "\n" ++ rows 24 ":u " debugStagesBack

setupHelp : String
setupHelp =
  """
:setup — Configure runtime parameters
---------------------------------------
   :p <item>=n sets an item, :p <item> shows it.

""" ++ "\n" ++ rows 18 ":p " setupItems

engineHelp : String
engineHelp =
  """
:engine — Choose or inspect the evaluation engine
---------------------------------------------------
   :n             Show the currently active engine
   :n <engine>    Switch to one of the available engines

Available engines:

""" ++ unlines (map (\e => "   - " ++ e) engineNames) ++ """

Descriptions:
""" ++ "\n" ++ engineDescriptionString

export
showHelp : String -> String
showHelp "display"   = displayHelp
showHelp "d"         = displayHelp
showHelp "setup"     = setupHelp
showHelp "p"         = setupHelp
showHelp "debug"     = debugHelp
showHelp "u"         = debugHelp
showHelp "engine"    = engineHelp
showHelp "n"         = engineHelp
showHelp _           = helpText
