-- LambdaBase.LoadFile: a .lbs program with its imports (docs/lambdabase-toolchain-concept §4).
-- The LambdaBase twin of LambdaMachine.LoadFile: the same search order and errors, but
-- no types, no qualifier pass and one function table for all modules.

module LambdaBase.LoadFile

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.String
import System.File

import Massimult.Hints
import LambdaBase.Lang
import LambdaBase.SExp
import LambdaMachine.Annotation
import LambdaMachine.LoaderError
import Lib.Directory
import Lib.Id

%default covering

||| A loaded program: the entry module's namespace, the merged function table of
||| every module reached by imports, and the files read (the entry first).
public export
record LBLoaded where
  constructor MkLBLoaded
  mainModule : Namespace
  program : LBProgram
  files : List FileName
  ||| the `; %autopar` hint lines: the entry file's first, its imports' after
  pragmas : List String

-- The reader's messages start with "line N: " when they have a line.
lineAnn : FileName -> String -> Ann
lineAnn file msg =
  let l = if isPrefixOf "line " msg then cast (pack (takeWhile isDigit (unpack (substr 5 (length msg) msg)))) else 0
  in MkAnn file (l, 0) (l, 0)

atLine : FileName -> Nat -> Ann
atLine file l = MkAnn file (cast l, 0) (cast l, 0)

||| Search order, first existing wins: beside the entry file, in its `StdLib/`,
||| then `<root>/LambdaB/` and `<root>/LambdaB/StdLib/` of each root of the root path,
||| in its order (`rootsOf`).
export
importCandidates : (baseDir : String) -> Maybe FileName -> Namespace -> List FileName
importCandidates baseDir condRootPath (MkNamespace nsl) =
  let rel = concat (intersperse dirSep (forget nsl)) ++ ".lbs"
      dirs = [baseDir] :: [baseDir, stdLibDir] ::
               concatMap (\r => [[r, lbLibDir], [r, lbLibDir, stdLibDir]]) (rootsOf condRootPath)
  in map (\dir => concat (intersperse dirSep (filter (/= "") dir ++ [rel]))) dirs

firstExisting : List FileName -> IO (Maybe FileName)
firstExisting [] = pure Nothing
firstExisting (p :: ps) = do
  Right f <- openFile p Read
    | Left _ => firstExisting ps
  closeFile f
  pure (Just p)

readModule : FileName -> IO (Either LoaderError LBModule)
readModule file = do
  Right src <- readFile file
    | Left e => pure (Left (LoadError Nothing (show e ++ " " ++ file)))
  pure (case parseLBModule src of
          Left msg => Left (ParseError (lineAnn file msg) (file ++ ": " ++ msg))
          Right m => Right ({ pragmas := pragmaLines src } m))

-- Imports breadth-first; a module is read once. Each entry: the file, the module.
loadImports : String -> Maybe FileName -> List (Ann, Namespace) -> List Namespace
           -> List (FileName, LBModule) -> IO (Either LoaderError (List (FileName, LBModule)))
loadImports baseDir root [] _ acc = pure (Right (reverse acc))
loadImports baseDir root ((ann, ns) :: rest) done acc =
  if elem ns done then loadImports baseDir root rest done acc else do
    let cands = importCandidates baseDir root ns
    Just file <- firstExisting cands
      | Nothing => pure (Left (MissingModule ann ("Module " ++ show ns ++ " not found; searched: "
                                                  ++ concat (intersperse ", " cands))))
    Right m <- readModule file
      | Left err => pure (Left err)
    if m.name /= ns
      then pure (Left (LoadError (Just ann) (file ++ " declares module " ++ show m.name ++ ", imported as " ++ show ns)))
      else case m.main of
        Just (l, _) => pure (Left (LoadError (Just (atLine file l)) ("imported module " ++ show ns ++ " declares a main (" ++ file ++ ")")))
        Nothing => loadImports baseDir root (rest ++ map (\(l, i) => (atLine file l, i)) m.imports) (ns :: done) ((file, m) :: acc)

-- Depth-first over the import graph; a module met again on the path is a cycle.
cycleCheck : List (Namespace, List Namespace) -> Namespace -> Either LoaderError ()
cycleCheck graph start = ignore (go [] [] start)
  where
    go : List Namespace -> List Namespace -> Namespace -> Either LoaderError (List Namespace)
    go path visited ns =
      if elem ns path then Left (CyclicDependency (show ns))
      else if elem ns visited then Right visited
      else do
        visited' <- foldlM (go (ns :: path)) visited (fromMaybe [] (lookup ns graph))
        Right (ns :: visited')

||| Load the entry file and every module it imports, directly or not, into one
||| program; check that main is defined, that no function is defined twice and
||| that every call names a function.
export
loadLBFile : FileName -> Maybe FileName -> IO (Either LoaderError LBLoaded)
loadLBFile filename condRootPath = do
  Right entry <- readModule filename
    | Left err => pure (Left err)
  let Just (_, mainId) = entry.main
    | Nothing => pure (Left (LoadError Nothing (filename ++ ": no (main NAME): the main function "
                                                 ++ show (withQualifiers entry.name (MkId "main")) ++ " is not declared")))
  -- beside the entry file: its directory (a leading / is kept)
  let dirComps = reverse (drop 1 (reverse (fullPath filename)))
      baseDir = (if isPrefixOf dirSep filename then dirSep else "") ++ concat (intersperse dirSep dirComps)
  Right imported <- loadImports baseDir condRootPath (map (\(l, ns) => (atLine filename l, ns)) entry.imports) [entry.name] []
    | Left err => pure (Left err)
  let modules = (filename, entry) :: imported
      graph = map (\(_, m) => (m.name, map snd m.imports)) modules
      prog = concatMap (\(_, m) => m.functions) modules
  pure $ do
    cycleCheck graph entry.name
    let dups = duplicateFunctions prog
    when (not (null dups)) (Left (LoadError Nothing (filename ++ ": functions defined twice: " ++ show dups)))
    when (isNothing (lookup mainId (lbFuncTable prog)))
         (Left (LoadError Nothing (filename ++ ": the main function " ++ show mainId ++ " is not defined")))
    for_ modules $ \(file, m) =>
      case undefinedCall prog m.calls of
        Just (l, f) => Left (ParseError (atLine file l) (file ++ ": line " ++ show l ++ ": call to undefined function " ++ f))
        Nothing => Right ()
    Right (MkLBLoaded entry.name prog (map fst modules) (concatMap (\(_, m) => m.pragmas) modules))
