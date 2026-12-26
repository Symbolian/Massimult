module Massimult.Pipeline

import Data.Either
import Data.List
import Data.Maybe
import Data.SortedMap

import LambdaBase.Lang
import LambdaBase.LoadFile
import LambdaBase.NormByEval
import LambdaBase.Prim
import LambdaBase.SExp
import LambdaBase.Transform

import LambdaMachine.Annotation
import LambdaMachine.Compile.ConstructorIndex
import LambdaMachine.Compile.Dependencies
import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables
import LambdaMachine.Compile.LetExpr
import LambdaMachine.Compile.Literals
import LambdaMachine.Compile.Patterns
import LambdaMachine.Compile.Recursion
import LambdaMachine.Compile.Reliteral
import LambdaMachine.InferTypes
import LambdaMachine.Lang
import LambdaMachine.LoadFile
import LambdaMachine.Transform.EliminateLazy
import LambdaMachine.Transform.RunMain
import LambdaMachine.Types

import Lib.Id
import Lib.Other
import Lib.Timing

import System.Clock

%default covering

||| The state of the way from a LambdaM program to LambdaBase, of an evaluation on engine
||| Lambda and of the way back to a typed value. No step needs more than this.
public export
record FrontState where
  constructor MkFrontState
  ||| A LambdaBase source (`.lbs`): no types, no LambdaM program
  fromLambdaBase : Bool
  ||| The main module of a LambdaBase source (a LambdaM source carries it in its program)
  mainModule : Maybe Lib.Id.Namespace
  ||| A LambdaBase source as loaded: what a new evaluation starts from
  lbSource : Maybe LBProgram
  ||| The program as parsed and typed
  origProg : Maybe LambdaMachine.Lang.Program
  ||| The program after the steps so far
  transformedProg : Maybe LambdaMachine.Lang.Program
  typeEnv : Maybe TypeEnv
  literalTypes : Maybe (SortedMap LiteralId Ty)
  ||| The value, read back as a LambdaM term
  evalResult : Maybe LambdaMachine.Lang.Tm
  ||| `main` as a LambdaBase term; after an evaluation, its value
  lbTm : Maybe LBTm
  ||| The whole program as named LambdaBase functions
  lbProgram : Maybe LBProgram
  ||| The value of `lbProgram`'s main on engine Lambda
  lbProgramResult : Maybe LBTm
  ||| Library modules loaded beside the program: step 3 keeps their functions
  libraryRoots : List Lib.Id.Namespace
  ||| The hint lines of the source (`%autopar ...`, without the marker): they travel with the program
  hints : List String
  ||| Size of the LambdaBase program, summed over its functions
  programSize : Int
  ||| Size of the value
  valueSize : Int
  ||| Reductions of the evaluation on engine Lambda
  reductions : Int
  ||| Its time in milliseconds
  evalMillis : Double

export
emptyFrontState : FrontState
emptyFrontState =
  MkFrontState False Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing [] [] 0 0 0 0.0

||| The state of a LambdaBase source: the program and its main module.
export
lbFrontState : Lib.Id.Namespace -> LBProgram -> FrontState
lbFrontState ns prog =
  { fromLambdaBase := True
  , mainModule := Just ns
  , lbSource := Just prog
  , lbProgram := Just prog } emptyFrontState

||| The state of a loaded file: a LambdaM program with its types, or a LambdaBase program.
||| `roots` are the library modules loaded beside the program.
export
loadedState : (roots : List Lib.Id.Namespace) -> LoaderResult -> Maybe FrontState
loadedState roots res =
  case condProgram res of
    Just prog => Just ({ origProg := Just prog
                       , typeEnv := condTypeEnvironment res
                       , literalTypes := condLiteralTys res
                       , libraryRoots := roots
                       , hints := condPragmas res } emptyFrontState)
    Nothing => (\loaded => { hints := loaded.pragmas } (lbFrontState loaded.mainModule loaded.program)) <$> condLBLoaded res

||| The main module: a LambdaBase source's, else the original program's.
export
mainModuleOf : FrontState -> Maybe Lib.Id.Namespace
mainModuleOf es = case mainModule es of
  Just ns => Just ns
  Nothing => mainModuleName <$> origProg es

||| `main`'s qualified name, from the main module of a LambdaBase source or the
||| transformed program's (the steps from 6b on read nothing else of it).
export
mainIdOf : FrontState -> Either CompilerError Id
mainIdOf es = case mainModule es of
  Just ns => Right (withQualifiers ns (MkId "main"))
  Nothing => case transformedProg es of
    Just tp => Right (withQualifiers tp.mainModuleName (MkId "main"))
    Nothing => Left ProgrammMissing

||| The steps start again from the program as loaded.
export
takeOriginal : FrontState -> FrontState
takeOriginal cs = { transformedProg := origProg cs } cs

||| Before the steps of a LambdaM source: the program as loaded with its types inferred anew,
||| so that the literals carry the numbers their types are kept under, and a `main : IO t`
||| as the run of its action.
export
prepareMain : FrontState -> Either (List CompilerError) FrontState
prepareMain es =
  case origProg es of
    Nothing => Right es
    Just tp => Prelude.do
      res <- inferProgControl tp
      let (env', tp') = runMainProgram res.env ({ modules := substituteComp res.compModule tp.modules } tp)
      pure ({ typeEnv := Just env'
            , literalTypes := Just res.literalTys
            , transformedProg := Just tp' } es)

||| Common to most steps: applies `f` to the type environment, the program so far and the
||| original one, and keeps its result as the program so far. A step may leave no free variable.
export partial
compileStep :
     (f : TypeEnv -> LambdaMachine.Lang.Program -> LambdaMachine.Lang.Program -> Either CompilerError LambdaMachine.Lang.Program)
  -> FrontState
  -> Either CompilerError FrontState
compileStep f es = do
    te <- maybeToEither TypeEnvMissing   (typeEnv es)
    tp <- maybeToEither ProgrammMissing  (transformedProg es)
    op <- maybeToEither ProgrammMissing  (origProg es)
    p  <- f te tp op
    let fv = freeVariablesProg p
    if isNil fv
      then Right ({ transformedProg := Just p } es)
      else Left (FreeVariablesFound fv)

-- Step1
export partial
unliterate : FrontState -> Either CompilerError FrontState
unliterate cs = compileStep (unliterateProg (literalTypes cs)) cs

-- Step1.7 eliminateLazy: `Lazy a ~> Unit -> a`, `Delay e ~> delay e`,
-- `Force l ~> l {}`. After the last inference of the chain and before Step4, which
-- knows no constructor `Delay`.
export
eliminateLazy : FrontState -> Either CompilerError FrontState
eliminateLazy = compileStep (\_, tp, _ => Right (eliminateLazyProgram tp))

-- Step2
export partial
removePatterns : FrontState -> Either CompilerError FrontState
removePatterns cs = compileStep unpattern cs

-- Step3. The library modules loaded beside the program stay whole; else only what main
-- reaches survives.
export partial
removeUnused : FrontState -> Either CompilerError FrontState
removeUnused es = compileStep (removeUnusedInProg (libraryRoots es)) es

-- Step4
export
setConstructorIndexes : FrontState -> Either CompilerError FrontState
setConstructorIndexes = compileStep setConstructorIndex

||| How step 6 takes recursion out. `Unmerged`: a call between functions stays a call and a
||| mutual block stays its members (step 6b lowers the calls between them); this is the form
||| a LambdaBase file has. `Selector`: one selector function per block. `Doubling`: without Y.
public export
data RecursionScheme = Unmerged | Selector | Doubling

-- Step6 removeRecursion
export partial
removeRecursion : RecursionScheme -> FrontState -> Either CompilerError FrontState
removeRecursion Unmerged cs = compileStep removeRecursionYUnmerged cs
removeRecursion Selector cs = compileStep removeRecursionY cs
removeRecursion Doubling cs = compileStep removeRecursionDouble cs

-- Step7 removeLetExprs (LambdaBase)
export
removeLetExprs : (letTuples : Bool) -> FrontState -> Either CompilerError FrontState
removeLetExprs useTuple = compileStep (removeLetAll useTuple)

||| The true whole-program LambdaBase size: every function's own body, summed -- not
||| just `main`'s.
export
lbProgramSize : LBProgram -> Int
lbProgramSize = foldl (\acc, (MkFunc _ body) => acc + lbTmSize body) 0

-- Step8 toLambdaBase -- derives lbTm from lbProgram's `main` entry (itself
-- built by Step 6b/toLambdaBaseProgram), rather than re-inlining the whole program:
-- main's body may still reference sibling functions via `LCall`.
export
toLambdaBase : FrontState -> Either CompilerError FrontState
toLambdaBase es =
  case lbProgram es of
    Nothing => Left LBProgramMissing
    Just prog =>
      case mainIdOf es of
        Left err => Left err
        Right mainId =>
          case lookup mainId (lbFuncTable prog) of
               Just mainBody =>
                 pure ({ lbTm := Just mainBody
                       , programSize := lbProgramSize prog } es)
               Nothing => Left MainMissing

-- Step6b toLambdaBaseProgram -- must run before Step7 removeLetExprs, which splices
-- every non-main decl into main's body, destroying the separate-function structure
-- this reads. Still needs removeLetInner to eliminate genuine local `let`s within any
-- function's own body -- the other half of what Step7 normally does -- since
-- toLambdaBaseK rejects raw TmLet nodes; computed locally into tp', never written back
-- into es, so the real Step7 right after this still runs on the untouched tp and
-- produces lbTm exactly as before.
export
toLambdaBaseProgram : (letTuples : Bool) -> FrontState -> Either CompilerError FrontState
toLambdaBaseProgram useTuple es =
  case typeEnv es of
    Nothing => Left TypeEnvMissing
    Just tenv =>
      case transformedProg es of
        Nothing => Left ProgrammMissing
        Just tp => Prelude.do
          tp' <- removeLetInner useTuple tenv tp
          lbProg <- Transform.toLambdaBaseProgram tp'
          pure ({ lbProgram := Just lbProg } es)

||| The evaluation on engine Lambda: `main` of the LambdaBase program, normalised.
export
evalLBProgram : (debugLevel : Int) -> FrontState -> Either CompilerError FrontState
evalLBProgram debugLevel es =
  case lbProgram es of
    Nothing => Left LBProgramMissing
    Just prog =>
      case mainIdOf es of
        Left err => Left err
        Right mainId =>
          let (resultTm, reductionCount) = normaliseProg debugLevel prog (LCall mainId)
          in pure ({ lbProgramResult := Just resultTm
                   , reductions := reductionCount
                   , valueSize := lbTmSize resultTm
                   } es)

-- Engine Lambda has no rule for a store or a process.
storeGate : Maybe LBProgram -> Either CompilerError ()
storeGate Nothing = Right ()
storeGate (Just prog) =
  case mapMaybe (\(MkFunc _ body) => firstPrim isStorePrim body) prog of
    [] => Right ()
    (p :: _) => Left (OtherError emptyAnn
      (show p ++ " is not supported on engine Lambda: a program with a store or with processes"
       ++ " (Data.IOArray, Data.IORef, Control.ST, Control.Process) runs on engine Matrima"))

||| One evaluation on engine Lambda: the value of `main` becomes `lbTm`, which the steps back
||| read. A file or a socket cannot outlive an evaluation: what the program left open is closed.
export
evalLambda : (debugLevel : Int) -> FrontState -> IO (Either CompilerError FrontState)
evalLambda debugLevel es =
  case storeGate (lbProgram es) of
    Left err => pure (Left err)
    Right () => Prelude.do
      clockBefore <- clockTime Duration
      res <- the (IO (Either CompilerError FrontState)) $ case evalLBProgram debugLevel es of
        Left err => pure (Left err)
        Right es' => Prelude.do
          ms <- timing clockBefore
          pure (case lbProgramResult es' of
                  Just value => Right ({ lbTm := Just value, evalMillis := ms } es')
                  Nothing => Left LBProgramMissing)
      closeAllHandles
      pure res

-- Step15 normalizeLambda
covering export
normalizeLambda : FrontState -> Either CompilerError FrontState
normalizeLambda es =
  case lbTm es of
    Just tm =>
      let tm' = normalise tm
      in Right ({lbTm := Just tm'} es)
    _ => Left LBTmMissing

-- Step16 toLambdaMachine
covering
export
toLambdaMachine : FrontState -> Either CompilerError FrontState
toLambdaMachine es =
  case lbTm es of
    Just tm => Prelude.do
      res <- Transform.toLambdaMachine tm
      pure ({ evalResult := Just res } es)
    _ => Left LBTmMissing

-- Step18 recoverLiterals
export
recoverLiterals : FrontState -> Either CompilerError FrontState
recoverLiterals es =
  case es.transformedProg of
    Just tp =>
      case evalResult es of
        Just evRes => Prelude.do
          case typeEnv es of
            Just tenv =>
              case findType tenv (withQualifiers tp.mainModuleName (MkId "main")) of
                Just ty => Prelude.do
                  res <- reliterate tenv evRes ty
                  pure ({ evalResult := Just res } es)
                Nothing => Left (TypeMissing (MkId "main"))
            Nothing => Left TypeEnvMissing
        Nothing => Left EvalResultMissing
    Nothing => Left ProgrammMissing

||| Steps 15, 16 and 18: the value back as a LambdaM term, its literals by the type of `main`.
||| A LambdaBase source has no types and ends with step 16.
export
readBack : FrontState -> Either CompilerError FrontState
readBack es = let (>>=) = Prelude.(>>=) in
  normalizeLambda es >>= toLambdaMachine >>= (if fromLambdaBase es then Right else recoverLiterals)

||| What the way to LambdaBase can be told: the recursion scheme of step 6 and whether a
||| `let` of several bindings becomes a tuple.
public export
record FrontOptions where
  constructor MkFrontOptions
  recursion : RecursionScheme
  letTuples : Bool

||| Steps 1 to 6b: from the LambdaM program to its named LambdaBase functions
||| (`lbProgram`), the point `--emitLB` writes.
export partial
compileToLambdaBase : FrontOptions -> FrontState -> Either CompilerError FrontState
compileToLambdaBase opts cs = let (>>=) = Prelude.(>>=) in
  -- 1
    unliterate cs
  -- 1.7 (Lazy compiled away; before Step4, which knows no constructor Delay)
    >>= eliminateLazy
  -- 2
    >>= removePatterns
  -- 3
    >>= removeUnused
  -- 4
    >>= setConstructorIndexes
  -- 6
    >>= removeRecursion opts.recursion
  -- 6b (mandatory; must run before Step7 splices every non-main decl into main,
  --     which is exactly what would destroy the separate-function structure this needs.
  --     Step 8 derives lbTm from lbProgram, so a failure here must abort
  --     compilation like every other step, not be swallowed.)
    >>= toLambdaBaseProgram opts.letTuples

||| The form `--emitLB` writes and an endpoint takes: calls between functions stay calls.
export
defaultFrontOptions : FrontOptions
defaultFrontOptions = MkFrontOptions Unmerged False

||| What engine Lambda evaluates: one selector function for each block of mutual recursion.
export
lambdaFrontOptions : FrontOptions
lambdaFrontOptions = MkFrontOptions Selector False

||| What engine Lambda evaluates: a LambdaM source through steps 1 to 8, a LambdaBase source
||| through step 8 alone.
export partial
compileForLambda : FrontOptions -> FrontState -> Either CompilerError FrontState
compileForLambda opts es = let (>>=) = Prelude.(>>=) in
  if fromLambdaBase es then toLambdaBase es
  else compileToLambdaBase opts es >>= removeLetExprs opts.letTuples >>= toLambdaBase

||| The program as one LambdaBase module, as `--emitLB` writes it: a LambdaM source after
||| Steps 1 to 6b, a LambdaBase source as loaded.
export partial
lbModuleOf : FrontOptions -> FrontState -> Either String LBModule
lbModuleOf opts es =
  let asModule : Lib.Id.Namespace -> LBProgram -> LBModule
      asModule ns prog = MkLBModule ns [] (Just (0, withQualifiers ns (MkId "main"))) prog [] (hints es)
  in if fromLambdaBase es
       then case (mainModule es, lbSource es) of
              (Just ns, Just prog) => Right (asModule ns prog)
              _ => Left "no LambdaBase program loaded"
       else case compileToLambdaBase opts (takeOriginal es) of
              Left err => Left (show err)
              Right es' => case (lbProgram es', mainModuleOf es') of
                (Just prog, Just ns) => Right (asModule ns prog)
                _ => Left "no LambdaBase program after Step 6b"
