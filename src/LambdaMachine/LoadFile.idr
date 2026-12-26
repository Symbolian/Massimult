module LambdaMachine.LoadFile

import Lib.Names
import Massimult.Hints
import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables
import Data.Either
import Data.List
import Data.List1
import Data.Maybe
import Data.SnocList
import Data.SortedMap
import Data.SortedSet
import Data.Stream
import Data.String
import LambdaBase.LoadFile
import LambdaMachine.Annotation
import LambdaMachine.Check
import public LambdaMachine.LoaderError
import LambdaMachine.CheckWorld
import LambdaMachine.InferTypes
import LambdaMachine.Transform.PreUnliterate
import LambdaMachine.Transform.NumberLiterals
import LambdaMachine.Lang
import LambdaMachine.Parser
import LambdaMachine.Pretty
import LambdaMachine.SemanticToken
import LambdaMachine.Transform.EliminateDo
import LambdaMachine.Transform.EliminateIf
import LambdaMachine.Transform.EliminateUnderscore
import LambdaMachine.Transform.EliminateIdiom
import LambdaMachine.Transform.EliminateBang
import LambdaMachine.Transform.Qualify
import LambdaMachine.Transform.RunMain
import LambdaMachine.Types
import Lib.Control.EitherReaderSt
import Lib.Control.EitherSt
import Lib.Control.IOEither
import Lib.Directory
import Lib.Extension.Data.List
import Lib.Id
import Lib.Other
import Lib.Pretty
import System.File
import System.Path
import Me.Russoul.Text.Range

import Text.PrettyPrint.Prettyprinter.Doc

public export
record LoaderResult where
  constructor MkLoaderResult
  condSource : Maybe String
  condFile : Maybe FileName
  condProgram : Maybe Program
  condTypeEnvironment : Maybe TypeEnv
  condWarnings : Maybe String
  ||| A LambdaBase source (`.lbs`, LambdaBase.LoadFile): no types, no LambdaM program
  condLBLoaded : Maybe LBLoaded
  condSemanticTokens : Maybe (SnocList SemanticToken)
  condSubst : Maybe Subst
  condSymbolTypes : Maybe (List (FileName, Range, Ty))
  condLiteralTypes : Maybe (SortedMap LiteralId TypeVarId)
  condLiteralTys : Maybe (SortedMap LiteralId Ty)
  ||| `-- %autopar ...` hint lines of the main file (Massimult.Hints)
  condPragmas : List String

export
emptyLoaderResult : LoaderResult
emptyLoaderResult =
  MkLoaderResult Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing []

export
showError : CompilerError -> Maybe String -> String
showError er condSource =
  case getAnnotation er of
    Nothing => show er
    Just ann@(MkAnn fileName start end) =>
      case condSource of
        Nothing => show ann ++ "\n" ++ show er
        Just src =>
          let srcLines = lines src
              numLines = min 3 (max 1 (fst end - fst start))
              -- positions are 0-based, the labels 1-based as `showPos` prints them
              relevantLines  = take (cast numLines) (drop (cast (fst start)) srcLines)
              relevantLines' = map (\(l,n) => show n ++ " | " ++ l)
                                  (zip relevantLines [(fst start + 1) .. (fst start + numLines)])
          in show ann ++ "\n" ++ unlines relevantLines' ++ show er


firstExisting : List FileName -> IO (Maybe FileName)
firstExisting [] = Prelude.pure Nothing
firstExisting (p :: ps) = Prelude.do
  Right f <- openFile p Read
    | Left _ => firstExisting ps
  closeFile f
  Prelude.pure (Just p)

||| Search order, first existing wins: beside the main program, in its
||| `StdLib/`, then `<root>/LambdaM/` and `<root>/LambdaM/StdLib/` of each root of the
||| root path, in its order (`rootsOf`).
importCandidates : List String -> Maybe FileName -> Import -> List FileName
importCandidates basePath condRootPath imp =
  let MkNamespace nsl = getNamespace imp
      rel  = concat (intersperse dirSep (forget nsl)) ++ ".lm"
      dirs = basePath :: (basePath ++ [stdLibDir]) ::
               concatMap (\r => [[r, libDir], [r, libDir, stdLibDir]]) (rootsOf condRootPath)
  in map (\dir => concat (intersperse dirSep (dir ++ [rel]))) dirs

||| Left: every path that was searched, for the error message.
filenameForImport : List String -> Maybe FileName -> Import -> IO (Either (List FileName) FileName)
filenameForImport basePath condRootPath imp = Prelude.do
  let cands = importCandidates basePath condRootPath imp
  found <- firstExisting cands
  Prelude.pure (maybeToEither cands found)

||| Dependencies first; the roots are visited in order, so the last root (the
||| main module) ends up last. A root missing from the map is skipped.
sortModules : SortedMap Namespace Module -> List Namespace -> Either LoaderError (List Module)
sortModules moduleMap roots = Prelude.do
    orderedNames <- foldlM visitRoot [] roots
    Right $ reverse orderedNames <&> \ns =>
      fromMaybe (error "sortModules(Impossible2)") (lookup ns moduleMap)
  where
    sortModules' : List Namespace -> List Namespace -> Module -> Either LoaderError (List Namespace)
    sortModules' path visited mod =
      if elem mod.name path
        then Left (CyclicDependency (show mod.name))
      else if elem mod.name visited
        then Prelude.pure visited
      else Prelude.do
        edges <- Prelude.for mod.imports $ \(MkImport an ns) =>
          maybeToEither (MissingModule an (show ns)) $ lookup ns moduleMap
        visited' <- foldlM (sortModules' (mod.name :: path)) visited edges
        Prelude.pure $ mod.name :: visited'
    visitRoot : List Namespace -> Namespace -> Either LoaderError (List Namespace)
    visitRoot visited ns = case lookup ns moduleMap of
      Just m => sortModules' [] visited m
      Nothing => Right visited


||| `extraRoots`: modules kept in the program although nothing imports them.
programFromModules :
     (filename : String)
  -> (mainModuleName : Namespace)
  -> (extraRoots : List Namespace)
  -> (modules: List Module)
  -> Either LoaderError Program
programFromModules filename mainModuleName extraRoots modules = Prelude.do
  let moduleMap = SortedMap.fromList (map (\mod => (mod.name,mod)) modules)
  sortedModules <- sortModules moduleMap (extraRoots ++ [mainModuleName])
  Prelude.pure $ MkProgram (MkAnn filename (0, 0) (0, 0)) mainModuleName sortedModules

||| A file's text: an open editor buffer when the overlay has one (the language server's
||| unsaved documents), else the file on disk.
readSource : SortedMap FileName String -> FileName -> IO (Either FileError String)
readSource overlay f = maybe (readFile f) (Prelude.pure . Right) (lookup f overlay)

||| Also collects the `-- %autopar` lines of every imported source (a line in an
||| imported file is read like one in the main file).
withImports :
     (overlay : SortedMap FileName String)
  -> (basePath: List String)
  -> (comdLibPath: Maybe FileName)
  -> (imports: List (Import, Module))
  -> (importsDone : List Import)
  -> (modules: List Module)
  -> (pragmas : List String)
  -> IO (Either LoaderError (List Module, List String))
withImports overlay basePath condRootPath [] importsDone modules pragmas = IOEither.pure (modules, pragmas)
withImports overlay basePath condRootPath ((fstImport, fstModule) :: restImports) importsDone modules pragmas =
  if elem fstImport importsDone
    then withImports overlay basePath condRootPath restImports importsDone modules pragmas
  else IOEither.do
    importFilename <- mapError (\searched => LoadError (Just fstImport.ann)
                                  ("Module " ++ show (getNamespace fstImport) ++ " not found; searched: "
                                    ++ concat (intersperse ", " searched)))
      $ filenameForImport basePath condRootPath fstImport
    inp <- mapError (\error => LoadError (Just fstImport.ann) (show error ++ " " ++ importFilename))
      $ readSource overlay importFilename
    (pst, mod) <- mapError (\error => ParseError fstImport.ann (show error  ++ " " ++ importFilename))
      $ fromEither
      $ runParser inp importFilename (moduleParser importFilename)
    let pragmas' = pragmas ++ pragmaLines inp
    case mod.imports of
      [] =>
        withImports overlay
          basePath
          condRootPath
          restImports
          (fstImport :: importsDone)
          (mod :: modules)
          pragmas'
      imps =>
        withImports overlay
          basePath
          condRootPath
          (zip imps (replicate (length imps) mod) ++ restImports)
          (fstImport :: importsDone)
          (mod :: modules)
          pragmas'

||| Does the module an import names exist on the search path?
importExists : List String -> Maybe FileName -> Import -> IO Bool
importExists basePath condRootPath imp =
  isRight <$> filenameForImport basePath condRootPath imp

existingImports : List String -> Maybe FileName -> List Import -> IO (List Import)
existingImports basePath condRootPath [] = Prelude.pure []
existingImports basePath condRootPath (i :: is) = Prelude.do
  ok <- importExists basePath condRootPath i
  rest <- existingImports basePath condRootPath is
  Prelude.pure (if ok then i :: rest else rest)

||| `extraModules`: library modules loaded alongside the program without being
||| imported by it (a later pass may name their functions fully qualified;
||| importing it would change the program's own name resolution). Silently
||| dropped when absent, so a missing library never turns into a load error.
loadWithImports : (overlay : SortedMap FileName String)
               -> FileName
               -> Maybe FileName
               -> List Namespace
               -> IO (Either LoaderError (SnocList SemanticToken, String {- source -}, Program, List String {- imported pragmas -}))
loadWithImports overlay filename condRootPath extraModules = IOEither.do
  inp <- mapError (\error => LoadError Nothing (show error ++ " " ++ filename))
    $ readSource overlay filename
  (pst, mod) <- mapError (\err => ParseError (fromLoc filename (loc err)) (show err))
    $ fromEither
    $ runParser inp filename (moduleParser filename)
  let MkNamespace modName = mod.name
      -- the main file's directory; `fullPath` drops the root component of an
      -- absolute path, put it back so program-local candidates stay absolute
      dirComps = reverse $ drop (length modName) $ reverse (fullPath filename)
      basePath = if isPrefixOf dirSep filename then "" :: dirComps else dirComps
      wanted = map (\ns => MkImport mod.annotation ns) extraModules
  present <- liftIO $ existingImports basePath condRootPath (filter (\i => not (elem i mod.imports)) wanted)
  let extraRoots = map getNamespace present
  case mod.imports ++ present of
    [] => IOEither.do
      prog <- fromEither $ programFromModules filename mod.name [] [mod]
      pure (cast pst.semanticTokens, inp, prog, [])
    imps => IOEither.do
      (modules', importedPragmas) <- withImports overlay basePath condRootPath (zip imps (replicate (length imps) mod)) [] [mod] []
      prog <- fromEither $ programFromModules filename mod.name extraRoots (mod :: modules')
      pure (pst.semanticTokens, inp, prog, importedPragmas)

processProgramSequencing : Program -> Program
processProgramSequencing prog =
  let prog = eliminateIdiomProgram prog
      prog = eliminateBangProgram prog
      prog = eliminateDoProgram prog
      prog = eliminateUnderscoreProgram prog
      prog = eliminateIfProgram prog
      prog = preUnliterateProgram prog
  in prog

||| Loads the program with imports, checks and type checks it, reading a file from the overlay
||| when it has it (the language server's open documents, saved or not), else from disk.
export
loadAndTypecheckOverlay :
     SortedMap FileName String
  -> FileName
  -> Maybe FileName
  -> List Namespace
  -> IO (Maybe LoaderError, LoaderResult)
loadAndTypecheckOverlay overlay filename condRootPath extraImports = Prelude.do
  finalProgram <- loadWithImports overlay filename condRootPath extraImports
  case finalProgram of
    Left err   => Prelude.pure $ (Just err, {condSource := Just filename} emptyLoaderResult)
    Right (semanticTokens, src, prog, importedPragmas) =>
      let prog = processProgramSequencing prog in
      case EitherSt.run (qualify prog) semanticTokens of
        Left err    =>  Prelude.pure
           ( Just (QualifierError (getAnnotation err) (showError err Nothing))
           , {condSource := Just filename} emptyLoaderResult
           )
        Right (semanticTokens, prog') =>
          let warnings = check prog'
              condWarn = case warnings of
                                  [] => Nothing
                                  l  => Just $ unlines (map (\e => "WARNING " ++ show e) l)
              -- the World is linear: a reuse is refused like a type error
              checked : Either (List CompilerError) InferProgRes -> Either (List CompilerError) InferProgRes
              checked (Right res) = case checkWorld res.subst res.env res.symbolTypes prog' of
                                      [] => Right res
                                      errs => Left errs
              checked failed = failed
           in case checked (inferProgControl prog') of
                Left err  => Prelude.pure
                  ( Just (TypeError (getAnnotation $ unsafeHead err) (unlines (map (\e => "ERROR " ++ showError e Nothing) err)))
                  , { condSource := Just src
                    , condWarnings := condWarn
                    , condSemanticTokens := Just semanticTokens
                    } emptyLoaderResult
                  )
                Right (MkInferProgRes env0 _ subst symbolTypes literalTypes _ literalTys compMod _ _) =>
                  -- a `main : IO t` is run by the compiler (the one World mint)
                  let (env, prog'') = runMainProgram env0 ({modules := substituteComp compMod (prog'.modules)} prog') in Prelude.pure
                  ( Nothing
                  , { condTypeEnvironment := Just env
                    , condProgram := Just prog''
                    , condFile := Just filename
                    , condSource := Just src
                    , condWarnings := condWarn
                    , condSemanticTokens := Just semanticTokens
                    , condSubst := Just subst
                    , condSymbolTypes := Just symbolTypes
                    , condLiteralTypes := Just literalTypes
                    , condLiteralTys := Just literalTys
                    , condPragmas := pragmaLines src ++ importedPragmas
                    } emptyLoaderResult
                  )

-- Loads the program with imports and do checks and typecheck the result
export
loadAndTypecheckWithImports :
     FileName
  -> Maybe FileName
  -> List Namespace
  -> IO (Maybe LoaderError, LoaderResult)
loadAndTypecheckWithImports = loadAndTypecheckOverlay empty

||| A `.lbs` file with its imports (LambdaBase.LoadFile); the source is kept for
||| the error display, as for `.lm`.
loadLambdaBase : FileName -> Maybe FileName -> IO (Maybe LoaderError, LoaderResult)
loadLambdaBase filename condRootPath = Prelude.do
  res <- loadLBFile filename condRootPath
  case res of
    Left err => Prelude.pure (Just err, {condSource := Just filename} emptyLoaderResult)
    Right loaded => Prelude.do
      src <- readFile filename
      Prelude.pure ( Nothing
                   , { condFile := Just filename
                     , condSource := either (const Nothing) Just src
                     , condLBLoaded := Just loaded } emptyLoaderResult)

||| The one entry for every source kind, by extension: `.lm` (with imports, checked
||| and typed), `.lbs` (LambdaBase with imports); no extension means `.lm`.
export
loadAny : FileName
       -> Maybe FileName
       -> List Namespace
       -> IO (Maybe LoaderError, LoaderResult)
loadAny filename condRootPath extraImports = Prelude.do
  case extension filename of
    Just "lm" => loadAndTypecheckWithImports filename condRootPath extraImports
    Just "lbs" => loadLambdaBase filename condRootPath
    Just other => Prelude.pure $ (Just (LoadError Nothing ("Unknown file extension " ++ other)), emptyLoaderResult)
    Nothing   => loadAndTypecheckWithImports (filename ++ ".lm") condRootPath extraImports
