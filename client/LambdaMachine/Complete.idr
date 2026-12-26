module LambdaMachine.Complete

import Data.List
import Data.Maybe
import Data.SortedSet
import Data.String
import System.Directory
import System.Path

import LambdaMachine.Lang
import LambdaMachine.ReplCommands
import LambdaMachine.ReplState
import Lib.Directory
import Lib.Id
import Massimult.Pipeline

%default covering

||| What the word under the cursor is, judged from the words before it.
public export
data Context
  = Commands | LoadPath | DebugStage | DisplayItem
  | EngineName | SetupName | HelpTopic | TopLevelName | NoCompletion

||| The context of a word after the given words of the line.
export
contextOf : (priorWords : List String) -> (word : String) -> Context
contextOf [] w = if null w || isPrefixOf ":" w then Commands else TopLevelName
contextOf [c] w =
  if elem c [":l", ":load"] then LoadPath
  else if elem c [":u", ":debug"] then DebugStage
  else if elem c [":d", ":display"] then DisplayItem
  else if elem c [":n", ":engine"] then EngineName
  else if elem c [":p", ":setup"] then SetupName
  else if elem c [":h", ":help"] then HelpTopic
  else if elem c [":e", ":eval", ":ty", ":type"] || not (isPrefixOf ":" c) then TopLevelName
  else NoCompletion
contextOf (c :: rest) w =
  if elem c [":e", ":eval", ":ty", ":type"] || not (isPrefixOf ":" c) then TopLevelName
  else NoCompletion

||| Unqualified top-level names of the loaded program's main module, sorted.
export
topLevelFunctionNames : ReplState -> List String
topLevelFunctionNames st =
  case condFront st of
    Just es =>
      case origProg es of
        Just prog => case getModule prog prog.mainModuleName of
                       Just m => nub (sort (map getUnqualified (Prelude.toList (topLevelNames m.decls))))
                       Nothing => []
        Nothing => []
    Nothing => []

||| The candidates of a context, unfiltered.
export
wordCandidates : ReplState -> Context -> List String
wordCandidates st Commands = commandSpellings
wordCandidates st DebugStage = debugStageNames
wordCandidates st DisplayItem = map fst displayItems
wordCandidates st EngineName = engineNames
wordCandidates st SetupName = map fst setupItems
wordCandidates st HelpTopic = helpTopics
wordCandidates st TopLevelName = topLevelFunctionNames st
wordCandidates st _ = []

-- === Paths

||| Split at the last separator: "a/b/c" -> ("a/b/", "c"), "c" -> ("", "c").
splitAtSep : String -> (String, String)
splitAtSep w = case break (== sep) (reverse (unpack w)) of
                (_, []) => ("", w)
                (b, rest) => (pack (reverse rest), pack (reverse b))

||| "a/b/c.lm" -> "a/b/", "c.lm" -> "" (a leading slash is kept).
export
dirOfFile : FileName -> String
dirOfFile = fst . splitAtSep

||| The `:l` rule: a name with a separator is used as typed, a bare name lives
||| beside the loaded file (or in the cwd), and `.lm` is implied.
export
resolveLoadPath : Maybe FileName -> String -> FileName
resolveLoadPath condFile name =
  let path = if elem sep (unpack name) then name else maybe "" dirOfFile condFile ++ name
  in if isJust (extension path) then path else path ++ ".lm"

||| Entries of `typedDir` (the listing given) that start with `base`: directories
||| end in `/`, files need `.lm`/`.lbs`, dot-entries show only for a dot prefix.
export
fileCandidates : List (String, Bool) -> (typedDir : String) -> (base : String) -> List String
fileCandidates entries typedDir base =
  sort [ typedDir ++ n ++ (if d then "/" else "")
       | (n, d) <- entries, isPrefixOf base n
       , isPrefixOf "." base || not (isPrefixOf "." n)
       , d || isSuffixOf ".lm" n || isSuffixOf ".lbs" n ]

isDirectory : String -> IO Bool
isDirectory p = do
  Right d <- openDir p | Left _ => pure False
  closeDir d
  pure True

||| The entries of a directory as (name, isDir); empty when it cannot be read.
listEntries : String -> IO (List (String, Bool))
listEntries dir = do
  Right names <- listDir dir | Left _ => pure []
  let pfx = if isSuffixOf dirSep dir then dir else dir ++ dirSep
  traverse (\n => map (n,) (isDirectory (pfx ++ n))) names

loadCandidates : ReplState -> String -> IO (List String)
loadCandidates st word =
  let (typedDir, base) = splitAtSep word
      dir = if null typedDir then maybe "" dirOfFile (condFile st) else typedDir
  in do entries <- listEntries (if null dir then "." else dir)
        -- every candidate carries the directory that was listed, so an offered
        -- sibling directory stays valid as typed (the `:l` rule)
        pure (fileCandidates entries dir base)

-- === The callback

matching : String -> List String -> List String
matching w = sort . nub . filter (isPrefixOf w)

||| The candidates for `word`, the text after the last blank of `lineBefore`
||| (readline's word with " " as the break character).
export
complete : ReplState -> (lineBefore : String) -> (word : String) -> IO (List String)
complete st lineBefore word =
  let before = substr 0 (minus (length lineBefore) (length word)) lineBefore
      ctx = contextOf (words before) word
  in case ctx of
       LoadPath => loadCandidates st word
       _ => pure (matching word (wordCandidates st ctx))

||| `:complete <text>`: the candidates for the text's last word.
export
completeLine : ReplState -> String -> IO (List String)
completeLine st text = complete st text (pack (reverse (takeWhile (/= ' ') (reverse (unpack text)))))
