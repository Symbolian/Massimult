module LambdaMachine.Emit

import Data.List

import LambdaMachine.Lang

%default covering

||| A term and every term inside it.
export
allTerms : Tm -> List Tm
allTerms tm = tm :: children tm
  where
    tuple : LMTuple -> List Tm
    tuple MkLMUnit = []
    tuple (MkLMTuple t rest) = allTerms t ++ tuple rest
    array : LMArray -> List Tm
    array MkLMEmpty = []
    array (MkLMArray t rest) = allTerms t ++ array rest
    children : Tm -> List Tm
    children (TmAbs _ _ t) = allTerms t
    children (TmApp _ f x) = allTerms f ++ allTerms x
    children (TmLet _ bs t) = concatMap (\b => allTerms b.rhs) bs ++ allTerms t
    children (TmIf _ c t e) = allTerms c ++ allTerms t ++ allTerms e
    children (TmCase _ s arms) = allTerms s ++ concatMap (\(MkCase _ _ t) => allTerms t) arms
    children (TmTuple _ tpl) = tuple tpl
    children (TmArray _ arr) = array arr
    children _ = []
