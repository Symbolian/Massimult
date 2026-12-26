||| The translation's environment, its state and the monad `T`.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.State

import Compiler.Common
import Control.Monad.Reader
import Control.Monad.State
import Core.CompileExpr
import Core.Context
import Core.FC
import Core.Name
import Core.Options
import Core.TT
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String
import Data.Vect
import GeneratedData
import Idris.Syntax
import Libraries.Utils.Path
import NamedDump
import System.File
import System.Info
import IdrisLB.SExp
import IdrisLB.Stdio

%default covering

-- *** Translation state

||| Constructor name -> every constructor of its data type, in declaration
||| order. An `LInj` index is the position in this list, and an `LCase` has one
||| branch per entry, in the same order.
public export
Families : Type
Families = SortedMap Name (List Name)

||| A function that only compares two of its parameters (`comparisonOf`), such as
||| `<=_Ord_Int`: the comparison `op` (`lt`, `eq`, ...) on `ty` of the parameters `left`
||| and `right`. `givesBool`: its result is a Bool constructor, as Idris's `Bool` is
||| with the enumerations as constructors (`IdrisLB.Enums`), not the 0/1 of a comparison
||| primitive.
public export
record Comparer where
  constructor MkComparer
  params : List Name
  op : String
  ty : PrimType
  left : Name
  right : Name
  givesBool : Bool

||| The two compared arguments of a call that passes `as` for the parameters.
export
comparedArgs : Comparer -> List a -> Maybe (a, a)
comparedArgs cf as =
  let named = zip cf.params as in
  (,) <$> lookup cf.left named <*> lookup cf.right named

||| What the whole program needs for its effects to happen, and in order. Fixed
||| before translation starts (`lambdaBaseText`).
public export
record Effects where
  constructor MkEffects
  ||| The program reaches stdio, so effects must keep their order (`letIn`).
  usesStdio : Bool
  ||| The functions that can reach a World mint (`mintFunctions`); none without stdio,
  ||| where nothing an effect does can be seen.
  mints : SortedSet Name
  ||| The functions that take the tuple `runtimeName`, and the top-level constants
  ||| read from it, with their 1-based place (`runtimeValues`).
  runtimeUsers : SortedSet Name
  cafs : SortedMap Name Nat

||| What `Integer` translates to: the 64-bit Int, which wraps (the default,
||| `--directive integer=int`); the Int with every overflow an error
||| (`integer=checked`); or the exact `__IdrisInteger` (`integer=exact`).
public export
data IntegerMode = WrapInt | CheckedInt | ExactInt

public export
Eq IntegerMode where
  WrapInt == WrapInt = True
  CheckedInt == CheckedInt = True
  ExactInt == ExactInt = True
  _ == _ = False

public export
record Env where
  constructor MkEnv
  families : Families
  ||| The functions that are only a comparison of two of their parameters (`comparerFunctions`)
  comparers : SortedMap Name Comparer
  ||| The functions that are only a `div` or `mod` (`divisionWrapper`)
  divisions : SortedMap Name (Bool, PrimType)
  effects : Effects
  ||| The constructor fields of the enclosing alternatives, each as a select
  ||| from its payload: the branch body uses them in place of the field names.
  fieldSel : SortedMap Name SExp
  ||| In the scope of an `eff` let: what an erased value stands for (`worldAfter`).
  erasedWorld : Maybe SExp
  ||| What `Integer` (and so `Nat`) is: the wrapping 64-bit Int, the Int with every
  ||| overflow an error (`checkedDefs`), or the unbounded `__IdrisInteger`.
  integerMode : IntegerMode
  ||| The exact Integers known to be Small here, by their variable, with their
  ||| value: inside the Small branch of a case on them (`knownSmallChain`).
  knownSmall : SortedMap String SExp

||| Whether the program has a run's tuple (`runtimeValues`).
export
hasRuntime : Env -> Bool
hasRuntime env = not (null env.effects.runtimeUsers)

||| Whether `n` takes the run's tuple as its first parameter.
export
takesRuntime : Env -> Name -> Bool
takesRuntime env n = contains n env.effects.runtimeUsers

||| The run's tuple, as the first argument of `n` if `n` takes it.
export
runtimeArg : Env -> Name -> List SExp
runtimeArg env n = if takesRuntime env n then [atom runtimeName] else []

public export
record TState where
  constructor MkTState
  nextFresh : Nat
  helpers : SortedSet String
  unsupported : SortedSet String
  ||| What translates, but may compute a different value than Idris does
  warnings : SortedSet String
  calls : SortedSet String
  ||| Case defaults lifted to functions of their own (`liftDefault`), newest first
  lifted : List SExp

public export
T : Type -> Type
T = ReaderT Env (State TState)

||| `modify` with its state type fixed, so record updates elaborate.
export
change : (TState -> TState) -> T ()
change = modify

||| `local` with its environment type fixed, for the same reason.
export
withEnv : (Env -> Env) -> T a -> T a
withEnv = local

||| What `knownSmall` knows of variables named `xs`, forgotten: binding one of
||| these names afresh hides the outer variable, whose Small payload it is.
export
forgetSmall : List Name -> SortedMap String SExp -> SortedMap String SExp
forgetSmall xs m = foldl (\m', x => delete (localId x) m') m xs

||| Binds `xs` afresh: a field select of the same name no longer applies, nor does
||| what `knownSmall` knows of the outer variable. The lambda, the plain `let` and
||| `liftDefault` bind through it; the strict `let` and a constructor's fields,
||| which bind a name to a select, forget it as well (`forgetSmall`).
export
binding : List Name -> T a -> T a
binding xs = withEnv { fieldSel $= \m => foldl (flip delete) m xs, knownSmall $= forgetSmall xs }

export
fresh : T Nat
fresh = do
  st <- the (T TState) get
  change { nextFresh $= S }
  pure st.nextFresh

||| A fresh name for the payload of a `boxCase`.
export
freshBox : T String
freshBox = ("%%box" ++) . show <$> fresh

export
note : String -> T ()
note what = change { unsupported $= insert what }

export
warn : String -> T ()
warn what = change { warnings $= insert what }

export
unsupported : String -> T SExp
unsupported what = do
  note what
  pure (errorTm ("idris2-lambdabase: unsupported " ++ what))

||| A call of the helper `name` (`allHelperDefs`), recorded as used; the helpers its
||| definition calls in turn come with it (`withDependencies`).
export
useHelper : String -> List SExp -> T SExp
useHelper name args = do
  change { helpers $= insert name }
  pure (app (call name) args)

export
family : Name -> T (List Name)
family n = do
  env <- ask
  pure (fromMaybe [n] (lookup n env.families))

export
conIndex : Name -> T Integer
conIndex n = do
  cons <- family n
  pure (maybe 0 finToInteger (findIndex (== n) cons))
