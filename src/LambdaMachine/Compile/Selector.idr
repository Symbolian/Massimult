module LambdaMachine.Compile.Selector

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.PatternMatching
import LambdaMachine.Compile.Patterns
import LambdaMachine.Compile.Substitute

import Data.Fin
import Data.List
import Data.List1
import Data.SortedMap
import Data.Stream

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types

import Lib.Extension.Data.List
import Lib.Id
import Lib.Pretty
selectorVar : List VarId -> Nat -> Tm
selectorVar [] n = assert_total $ idris_crash "no available variables in selectorVar"
selectorVar (x :: xs) 0 = (TmVar emptyAnn x)
selectorVar (x :: xs) (S y) = selectorVar xs y

mkSelectorLambdasHlp : List VarId -> Tm -> Tm
mkSelectorLambdasHlp [] vartm = vartm -- insert the variable term in the body of the lambda
mkSelectorLambdasHlp (x :: xs) vartm = TmAbs emptyAnn (PatternVar emptyAnn x) (mkSelectorLambdasHlp xs vartm)

-- invariants : List of varids is not 0
mkSelectorLambdas : List VarId -> Nat -> Tm
mkSelectorLambdas varids position = mkSelectorLambdasHlp varids (selectorVar varids position)

-- makes generalised 'True and False'/Selectors in lambda calculus:
public export
mkSelector : Environment -> (size : Nat) -> Nat -> (Environment, Tm)
mkSelector environment size n =
  let varsToUse = take size (environment.freshvars)
      vars = drop size (environment.freshvars)
  in  ((MkEnv environment.types vars) , mkSelectorLambdas varsToUse n)

public export
-- makes generalised 'True and False'/Selectors in lambda calculus
mkSelectors :  Environment -> (size : Nat) -> Nat -> (Environment, List Tm)
mkSelectors environment size position = case (gte position size) of
  True => (environment, [])  -- nothing to do, all positions done
  False =>
    let (environment', tailselectors) = mkSelectors environment size (S position)
        (environment'', newselector) =  mkSelector environment' size position
    in  (environment'', newselector :: tailselectors)

ifsApplications : Tm -> List Tm -> Tm
ifsApplications tm [] = tm
ifsApplications tm (x :: xs) = ifsApplications (TmApp emptyAnn tm x) xs

public export
-- List Tm should not be null as there is no null selector:
mkSelect : Environment -> List Tm -> (Environment, Tm)
mkSelect environment tms =
  let s = head (environment.freshvars)
  in  (MkEnv (environment.types) (tail environment.freshvars),
      TmAbs emptyAnn (PatternVar emptyAnn s) (ifsApplications (TmVar emptyAnn s) tms))

