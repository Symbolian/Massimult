module Main

import Compiler.Common
import Core.Context
import GeneratedData
import GeneratedFunctions
import Idris.Driver
import Idris.Syntax
import Libraries.Utils.Path
import NamedDump
import ToLambdaBase
import System.File

%default covering

compileDumpWith : (CompileData -> String) ->
                  Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                  String -> String -> ClosedTerm -> String ->
                  Core (Maybe String)
compileDumpWith render defs syn tmpDir outputDir term filename = do
  compiled <- getCompileData {c = defs} False Cases term
  let path = outputDir </> filename
  Right () <- coreLift $ writeFile path (render compiled)
    | Left err => throw (FileErr path err)
  pure (Just path)

executeDumpWith : (CompileData -> String) ->
                  Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                  String -> ClosedTerm -> Core ()
executeDumpWith render defs syn tmpDir term = do
  compiled <- getCompileData {c = defs} False Cases term
  coreLift $ putStr (render compiled)

namedIR : Codegen
namedIR = MkCG (compileDumpWith dumpCompileData)
                (executeDumpWith dumpCompileData)
                Nothing Nothing

namedIRAll : Codegen
namedIRAll = MkCG (compileDumpWith dumpCompileDataAll)
                   (executeDumpWith dumpCompileDataAll)
                   Nothing Nothing

main : IO ()
main = mainWithCodegens [ ("named-ir", namedIR)
                        , ("named-ir-all", namedIRAll)
                        , ("named-ir-generated", generatedDataCodegen)
                        , ("named-ir-functions", generatedFunctionsCodegen)
                        , ("lambda-base", lambdaBaseCodegen)
                        ]
