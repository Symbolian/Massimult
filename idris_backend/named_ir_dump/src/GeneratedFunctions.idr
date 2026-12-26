module GeneratedFunctions

import Compiler.Common
import Core.CompileExpr
import Core.Context
import Core.FC
import Core.Name
import Core.TT
import Data.List
import Data.Vect
import GeneratedData
import Idris.Syntax
import Libraries.Utils.Path
import NamedDump
import System.File

%default covering

FunctionInfo : Type
FunctionInfo = (Name, List Name, NamedCExp)

FunctionNames : Type
FunctionNames = List (Name, String)

mapIndexed : (Nat -> a -> b) -> List a -> List b
mapIndexed function = go 0
  where
  go : Nat -> List a -> List b
  go index [] = []
  go index (value :: values) =
    function index value :: go (S index) values

pad : Nat -> String
pad depth = pack (replicate (depth * 2) ' ')

join : String -> List String -> String
join separator = concat . intersperse separator

sanitise : String -> String
sanitise value = pack (map clean (unpack value))
  where
  clean : Char -> Char
  clean character = if isAlphaNum character then character else '_'

localName : Name -> String
localName name = "_local_" ++ sanitise (show name)

findFunctionName : Name -> FunctionNames -> String
findFunctionName target [] = show target
findFunctionName target ((name, generated) :: names) =
  if target == name
     then generated
     else findFunctionName target names

functionInfo : (Name, FC, NamedDef) -> Maybe FunctionInfo
functionInfo (name, _, MkNmFun arguments body) =
  Just (name, arguments, body)
functionInfo _ = Nothing

isFunctionDefinition : (Name, FC, NamedDef) -> Bool
isFunctionDefinition (_, _, MkNmFun _ _) = True
isFunctionDefinition _ = False

functionNames : List FunctionInfo -> FunctionNames
functionNames = map makeName
  where
  makeName : FunctionInfo -> (Name, String)
  makeName (name, _, _) = (name, show name)

mutual
  renderExpression : Nat -> FunctionNames -> NamedCExp -> String
  renderExpression depth names (NmLocal _ name) = localName name
  renderExpression depth names (NmRef _ name) = findFunctionName name names
  renderExpression depth names (NmLam _ argument body) =
    "(\\" ++ localName argument ++ " . " ++
    renderExpression depth names body ++ ")"
  renderExpression depth names (NmLet _ binder value body) =
    "(let " ++ localName binder ++ " = " ++
    renderExpression depth names value ++ " in " ++
    renderExpression depth names body ++ ")"
  renderExpression depth names (NmApp _ function arguments) =
    "(" ++ join " " (renderExpression depth names function ::
                       map (renderExpression depth names) arguments) ++ ")"
  renderExpression depth names (NmCon _ name _ _ arguments) =
    case arguments of
      [] => nameRoot name
      _ => "(" ++ join " " (nameRoot name ::
                              map (renderExpression depth names) arguments) ++
           ")"
  renderExpression depth names (NmOp _ operation arguments) =
    "(" ++ join " " (sanitise (show operation) ::
                       map (renderExpression depth names) (toList arguments)) ++
    ")"
  renderExpression depth names (NmExtPrim _ name arguments) =
    "(" ++ join " " (("_external_" ++ sanitise (show name)) ::
                       map (renderExpression depth names) arguments) ++
    ")"
  renderExpression depth names (NmForce _ _ body) =
    "!(" ++ renderExpression depth names body ++ ")"
  renderExpression depth names (NmDelay _ _ body) =
    "[| " ++ renderExpression depth names body ++ " |]"
  renderExpression depth names (NmConCase _ scrutinee alternatives defaultCase) =
    "case " ++ renderExpression depth names scrutinee ++ " of\n" ++
    concat (map (renderConAlternative (S depth) names) alternatives) ++
    renderDefault (S depth) names defaultCase
  renderExpression depth names (NmConstCase _ scrutinee alternatives defaultCase) =
    "case " ++ renderExpression depth names scrutinee ++ " of\n" ++
    concat (map (renderConstAlternative (S depth) names) alternatives) ++
    renderDefault (S depth) names defaultCase
  renderExpression depth names (NmPrimVal _ constant) = sanitise (show constant)
  renderExpression depth names (NmErased _) = "_erased"
  renderExpression depth names (NmCrash _ message) =
    "(error " ++ show message ++ ")"

  renderConAlternative : Nat -> FunctionNames -> NamedConAlt -> String
  renderConAlternative depth names (MkNConAlt name _ _ arguments body) =
    pad depth ++ nameRoot name ++
    (case arguments of
       [] => ""
       _ => " " ++ join " " (map localName arguments)) ++
    " => " ++ renderExpression depth names body ++ "\n"

  renderConstAlternative : Nat -> FunctionNames -> NamedConstAlt -> String
  renderConstAlternative depth names (MkNConstAlt constant body) =
    pad depth ++ show constant ++ " => " ++
    renderExpression depth names body ++ "\n"

  renderDefault : Nat -> FunctionNames -> Maybe NamedCExp -> String
  renderDefault depth names Nothing = ""
  renderDefault depth names (Just body) =
    pad depth ++ "_ => " ++ renderExpression depth names body ++ "\n"

dumpGeneratedFunctions : List FunctionInfo -> FunctionNames -> String
dumpGeneratedFunctions functions names =
  "Generated function definitions (" ++ show (length functions) ++ ")\n" ++
  "==================================\n" ++
  concat (mapIndexed dumpFunction functions) ++ "\n"
  where
  dumpFunction : Nat -> FunctionInfo -> String
  dumpFunction index (original, arguments, body) =
    findFunctionName original names ++
    (case arguments of
       [] => ""
       _ => " " ++ join " " (map localName arguments)) ++
    " = " ++ renderExpression 0 names body ++ "\n\n"

dumpGeneratedEntry : FunctionNames -> ClosedCExp -> String
dumpGeneratedEntry names entry =
  "Generated entry expression\n" ++
  "==========================\n" ++
  renderExpression 0 names (forget entry) ++ "\n\n"

dumpRemainingDefinitions : List (Name, FC, NamedDef) -> String
dumpRemainingDefinitions [] = ""
dumpRemainingDefinitions definitions =
  "Remaining NamedDef definitions (" ++ show (length definitions) ++ ")\n" ++
  "==============================\n" ++
  dumpDefinitions definitions

dumpCompileDataFunctions : {auto c : Ref Ctxt Defs} ->
                           CompileData -> Core String
dumpCompileDataFunctions compiled = do
  dataPhase <- generateDataPhase compiled
  let functions = mapMaybe functionInfo dataPhase.remainingDefinitions
  let names = functionNames functions
  let remaining = filter (not . isFunctionDefinition)
                         dataPhase.remainingDefinitions
  pure $ dataPhase.dataDeclarations ++
         dumpGeneratedEntry names compiled.mainExpr ++
         dumpGeneratedFunctions functions names ++
         dumpRemainingDefinitions remaining

compileDumpFunctions : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                       String -> String -> ClosedTerm -> String ->
                       Core (Maybe String)
compileDumpFunctions defs syn tmpDir outputDir term filename = do
  compiled <- getCompileData {c = defs} False Cases term
  rendered <- dumpCompileDataFunctions {c = defs} compiled
  let path = outputDir </> filename
  Right () <- coreLift $ writeFile path rendered
    | Left err => throw (FileErr path err)
  pure (Just path)

executeDumpFunctions : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                       String -> ClosedTerm -> Core ()
executeDumpFunctions defs syn tmpDir term = do
  compiled <- getCompileData {c = defs} False Cases term
  rendered <- dumpCompileDataFunctions {c = defs} compiled
  coreLift $ putStr rendered

export
generatedFunctionsCodegen : Codegen
generatedFunctionsCodegen = MkCG compileDumpFunctions
                              executeDumpFunctions
                              Nothing Nothing
