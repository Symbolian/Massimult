module Main

-- run tests with: tests/build/exec/runtests <path to>/build/exec/LambdaMachine

import Data.List
import System
import Test.Golden

regressionTests : TestPool
regressionTests = MkTestPool "regression" [] Nothing
  [ "letExtensions"
  , "noMain254"
  , "rootList"
  , "keepModule"
  , "absoluteMainPath"
  , "aritybug188"
  , "arrowParser206"
  , "backend164"
  , "bangPattern"
  , "bangPatternDoNested"
  , "bangPatternNested"
  , "bug171"
  , "crashbug167"
  , "doBasic"
  , "doNested"
  , "filter500"
  , "forwardShadow229"
  , "idiomBasic"
  , "idiomInDo"
  , "idiomNested"
  , "ifbug"
  , "letRecursion170"
  , "mutualBug"
  , "mutualData"
  , "mutualFunc"
  , "processGate"
  , "replCompletion"
  , "scottEncodingOfCaseScrutinee"
  , "tuplebug183"
  , "usingDecl"
  , "usingExpr"
  , "usingNested"
  , "usingOverride"
  , "weirdlysimplebug173"
  ]

coverageTests : TestPool
coverageTests = MkTestPool "coverage" [] Nothing
  [ "coverage-passing1"
  , "coverage-failing1"
  ]

lambdaMParserTests : TestPool
lambdaMParserTests = MkTestPool "lambdaM_parser" [] Nothing
  [ "EmptyModuleOk"
  , "Correct1"
  , "Incorrect1"
  , "Incorrect2"
  , "Incorrect3"
  , "Incorrect4"
  , "LetBlockOk"
  , "LetBlockBad1"
  , "LetBlockBad2"
  , "LetBlockBad3"
  , "ForwardDecl"
  , "DoubleLitBad"
  , "StrLitBadEscape"
  ]

main : IO ()
main = do
    runner
      [
        testPaths "lambdabase_loader"
      , testPaths "roundtrip_conversions"
      , testPaths "roundtrip_fac"
      , testPaths "roundtrip_facbin"
      , testPaths "roundtrip_fib"
      , testPaths "roundtrip_idris_fixedwidth"
      , testPaths "roundtrip_idris_fixedwidth_exact"
      , testPaths "roundtrip_idris_lambdabase"
      , testPaths "roundtrip_io"
      , testPaths "roundtrip_ioref_error"
      , testPaths "roundtrip_io_sieve"
      , testPaths "roundtrip_io_stdio"
      , testPaths "roundtrip_plus1"
      , testPaths "roundtrip_plus99bin"
      , testPaths "roundtrip_prim_arith"
      , testPaths "roundtrip_prim_bits"
      , testPaths "roundtrip_prim_cmp"
      , testPaths "roundtrip_prim_double"
      , testPaths "roundtrip_prim_int"
      , testPaths "roundtrip_prim_string"
      , testPaths "roundtrip_socket"
      , testPaths "roundtrip_socket_utf8"
      , testPaths "roundtrip_st_error"
      , testPaths "roundtrip_string"
      , testPaths "endpoint"
      , testPaths "job_level"
      , testPaths "examples"
      , testPaths "lsp_protocol"

      , testPaths' "regression" regressionTests
      , testPaths' "lambdaM_parser" lambdaMParserTests
      , testPaths' "coverage" coverageTests
      ]

  where
    testPaths' : String -> TestPool -> TestPool
    testPaths' dir = { testCases $= map ((dir ++ "/") ++) }

    testPaths : String -> TestPool
    testPaths dir = MkTestPool dir [] Nothing [dir]
