module GeneratedData

import Compiler.Common
import Core.CompileExpr
import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Normalise
import Core.TT
import Core.Value
import Data.List
import Idris.Syntax
import Libraries.Utils.Path
import NamedDump
import System.File

%default covering

ConstructorInfo : Type
ConstructorInfo = (Name, Nat, Maybe Int)

ConstructorOwners : Type
ConstructorOwners = List (Name, Name)

ConstructorGroup : Type
ConstructorGroup = (Name, List ConstructorInfo)

public export
record GeneratedDataPhase where
  constructor MkGeneratedDataPhase
  dataDeclarations : String
  remainingDefinitions : List (Name, FC, NamedDef)

mapIndexed : (Nat -> a -> b) -> List a -> List b
mapIndexed function = go 0
  where
  go : Nat -> List a -> List b
  go index [] = []
  go index (value :: values) =
    function index value :: go (S index) values

constructorInfo : (Name, FC, NamedDef) -> Maybe ConstructorInfo
constructorInfo (name, _, MkNmCon tag arity _) = Just (name, arity, tag)
constructorInfo _ = Nothing

constructorOrder : ConstructorInfo -> ConstructorInfo -> Ordering
constructorOrder (leftName, leftArity, leftTag)
                 (rightName, rightArity, rightTag) =
  case compare leftArity rightArity of
    EQ => case compare leftTag rightTag of
            EQ => compare leftName rightName
            order => order
    order => order

isConstructorDefinition : (Name, FC, NamedDef) -> Bool
isConstructorDefinition (_, _, MkNmCon _ _ _) = True
isConstructorDefinition _ = False

findOwner : Name -> ConstructorOwners -> Name
findOwner constructor [] = intrinsicOwner constructor
  where
  intrinsicOwner : Name -> Name
  intrinsicOwner name =
    case nameRoot name of
      "NIL" => UN (Basic "_generated_list_shape")
      "CONS" => UN (Basic "_generated_list_shape")
      "NOTHING" => UN (Basic "_generated_maybe_shape")
      "JUST" => UN (Basic "_generated_maybe_shape")
      _ => name
findOwner constructor ((candidate, owner) :: owners) =
  if constructor == candidate
     then owner
     else findOwner constructor owners

addToGroup : Name -> ConstructorInfo -> List ConstructorGroup ->
             List ConstructorGroup
addToGroup owner constructor [] = [(owner, [constructor])]
addToGroup owner constructor ((candidate, constructors) :: groups) =
  if owner == candidate
     then (candidate, constructor :: constructors) :: groups
     else (candidate, constructors) :: addToGroup owner constructor groups

constructorGroups : ConstructorOwners -> List ConstructorInfo ->
                    List ConstructorGroup
constructorGroups owners constructors =
  sortBy (\(left, _), (right, _) => compare left right)
         (foldl add [] constructors)
  where
  add : List ConstructorGroup -> ConstructorInfo -> List ConstructorGroup
  add groups constructor@(name, _, _) =
    addToGroup (findOwner name owners) constructor groups

dumpGeneratedData : List ConstructorGroup -> String
dumpGeneratedData [] = ""
dumpGeneratedData groups =
  "Generated data declarations (" ++ show (length groups) ++ ")\n" ++
  "===============================\n" ++
  concat (mapIndexed dumpGroup groups) ++ "\n"
  where
  constructorName : ConstructorInfo -> String
  constructorName (name, _, _) = nameRoot name

  dumpGroup : Nat -> ConstructorGroup -> String
  dumpGroup index (_, constructors) =
    "data _generated_name_" ++ show index ++ " = " ++
    concat (intersperse " | "
            (map constructorName (sortBy constructorOrder constructors))) ++
    ".\n"

export
constructorOwner : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe Name)
constructorOwner constructor = do
  defs <- get Ctxt
  Just global <- lookupCtxtExact constructor (gamma defs)
    | Nothing => pure Nothing
  case definition global of
    DCon _ _ _ => do
      Just typeName <- owner defs !(nf defs Env.empty (type global))
        | Nothing => pure Nothing
      pure (Just !(toFullNames typeName))
    _ => pure Nothing
  where
  owner : Defs -> ClosedNF -> Core (Maybe Name)
  owner defs (NBind fc _ (Pi {}) scope) =
    owner defs !(scope defs
                  (toClosure defaultOpts Env.empty (Erased fc Placeholder)))
  owner _ (NTCon _ name _ _) = pure (Just name)
  owner _ _ = pure Nothing

constructorOwners : {auto c : Ref Ctxt Defs} ->
                    List ConstructorInfo -> Core ConstructorOwners
constructorOwners constructors =
  catMaybes <$> traverse addOwner constructors
  where
  addOwner : ConstructorInfo -> Core (Maybe (Name, Name))
  addOwner (constructor, _, _) = do
    Just owner <- constructorOwner constructor
      | Nothing => pure Nothing
    pure (Just (constructor, owner))

export
generateDataPhase : {auto c : Ref Ctxt Defs} ->
                    CompileData -> Core GeneratedDataPhase
generateDataPhase compiled = do
  owners <- constructorOwners constructors
  pure $ MkGeneratedDataPhase
           (dumpGeneratedData (constructorGroups owners constructors))
           definitions
  where
  reachable : List (Name, FC, NamedDef)
  reachable = reachableDefinitions (forget compiled.mainExpr)
                                   compiled.namedDefs

  constructors : List ConstructorInfo
  constructors = mapMaybe constructorInfo reachable

  definitions : List (Name, FC, NamedDef)
  definitions = sortDefinitions (filter (not . isConstructorDefinition)
                                        reachable)

dumpCompileDataGenerated : {auto c : Ref Ctxt Defs} ->
                           CompileData -> Core String
dumpCompileDataGenerated compiled = do
  phase <- generateDataPhase compiled
  pure $ dumpCompileDataParts phase.dataDeclarations
                              compiled phase.remainingDefinitions

compileDumpGenerated : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                       String -> String -> ClosedTerm -> String ->
                       Core (Maybe String)
compileDumpGenerated defs syn tmpDir outputDir term filename = do
  compiled <- getCompileData {c = defs} False Cases term
  rendered <- dumpCompileDataGenerated {c = defs} compiled
  let path = outputDir </> filename
  Right () <- coreLift $ writeFile path rendered
    | Left err => throw (FileErr path err)
  pure (Just path)

executeDumpGenerated : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                       String -> ClosedTerm -> Core ()
executeDumpGenerated defs syn tmpDir term = do
  compiled <- getCompileData {c = defs} False Cases term
  rendered <- dumpCompileDataGenerated {c = defs} compiled
  coreLift $ putStr rendered

export
generatedDataCodegen : Codegen
generatedDataCodegen = MkCG compileDumpGenerated
                            executeDumpGenerated
                            Nothing Nothing
