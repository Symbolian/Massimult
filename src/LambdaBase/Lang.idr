module LambdaBase.Lang

import LambdaBase.Prim
import Lib.Names


import Data.List
import Data.Nat
import Data.SnocList
import Data.SortedMap
import Data.SortedSet

import Lib.Control.St
import Lib.Extension.Data.Stream
import Lib.Extension.Data.String
import Lib.Id
import Lib.Other
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default covering



mutual
  public export
  data LBBranches : Type where
    -- branchId serves as both tag and binder
    MkLBBranches   : (constructorId : Maybe Id) -> (boundVariableId : Id) -> LBTm -> LBBranches -> LBBranches
    MkLBNoBranches : LBBranches

  public export
  data LBTuple : Type where
    MkLBTuple: LBTm -> LBTuple -> LBTuple
    MkLBUnit:  LBTuple

  ||| Basic untyped lambda calculus + LRec for recursion + primitives
  public export
  data LBTm : Type where
    -- lambda core
    LApp    : LBTm -> LBTm -> LBTm
    LVar    : Id -> LBTm
    LAbs    : Id -> LBTm -> LBTm

    -- recursion / primitives
    LY      : Nat -> LBTm
    LPrim   : Prim -> LBTm

    -- reference to a named top-level function (see LBFunc below);
    -- n-ary calls are just this applied via ordinary LApp spines
    LCall   : Id -> LBTm

    -- products
    LTuple  : LBTuple -> LBTm
    LSelect : Nat -> LBTm

    -- sums eg. Z | S x
    LCase   : LBTm -> LBBranches -> LBTm
    LInj    : Id -> Nat -> LBTm -> LBTm

||| A named top-level function: its name and its (possibly curried, via nested LAbs) body.
||| One `LBFunc` corresponds to one top-level `MkFunc` in LambdaMachine.
public export
data LBFunc : Type where
  MkFunc : Id -> LBTm -> LBFunc

||| A whole program as a set of named, non-inlined top-level functions.
public export
LBProgram : Type
LBProgram = List LBFunc

namespace LBTuple
  export
  toList : LBTuple -> List LBTm
  toList MkLBUnit = []
  toList (MkLBTuple x rest) = x :: toList rest

  export
  fromList : List LBTm -> LBTuple
  fromList [] = MkLBUnit
  fromList (x :: xs) = MkLBTuple x (fromList xs)

namespace LBBranch
  export
  fromList : List (Maybe Id, Id, LBTm) -> LBBranches
  fromList [] = MkLBNoBranches
  fromList ((tag, boundVar, rhs) :: xs) = MkLBBranches tag boundVar rhs (fromList xs)

  export
  toList : LBBranches -> List (Maybe Id, Id, LBTm)
  toList MkLBNoBranches = []
  toList (MkLBBranches tag bound rhs rest) = (tag, bound, rhs) :: toList rest

||| Replace arbitrary variable names with consecutive names by the order of appearance from left to right
||| Use genVarIds, which submits x, y, z, u, v, w, x1, y1, ... x2, y2, ...
export
canonicalizeLBVars : LBTm -> LBTm
canonicalizeLBVars tm = fst (canonicalizeLBVars' genVarIds empty tm)
  where
    mutual
      canonicalizeLBTuple :  Stream Id -> SortedMap Id Id -> LBTuple -> (LBTuple, Stream Id)
      canonicalizeLBTuple vars transMap MkLBUnit = (MkLBUnit, vars)
      canonicalizeLBTuple vars transMap (MkLBTuple tm rest) =
        let (tm', vars') = canonicalizeLBVars' vars transMap tm
            (tpl', vars'') = canonicalizeLBTuple vars' transMap rest
        in (MkLBTuple tm' tpl', vars'')

      canonicalizeLBBranches : Stream Id -> SortedMap Id Id -> LBBranches -> (LBBranches, Stream Id)
      canonicalizeLBBranches vars transMap MkLBNoBranches = (MkLBNoBranches, vars)
      canonicalizeLBBranches (x' :: vars) transMap (MkLBBranches tag x rhs branches) =
        let (rhs, vars) = canonicalizeLBVars' vars (insert x x' transMap) rhs in
        let (branches, vars) = canonicalizeLBBranches vars (insert x x' transMap) branches in
        (MkLBBranches tag x' rhs branches, vars)


      canonicalizeLBVars' : Stream Id -> SortedMap Id Id -> LBTm -> (LBTm, Stream Id)
      canonicalizeLBVars' vars transMap (LApp l r) =
          let (l', vars')  = canonicalizeLBVars' vars transMap l
              (r', vars'') = canonicalizeLBVars' vars' transMap r
          in (LApp l' r', vars'')
      canonicalizeLBVars' vars transMap (LVar id) =
          case lookup id transMap of
              Just newId => (LVar newId, vars)
              Nothing => (LVar id, vars)
      canonicalizeLBVars' vars transMap (LAbs id tm) =
          let newId = head vars
              newMap = insert id newId transMap
              (tm', vars') = canonicalizeLBVars' (tail vars) newMap tm
          in (LAbs newId tm', vars')
      canonicalizeLBVars' vars transMap (LTuple t) =
          let (t', vars') = canonicalizeLBTuple vars transMap t
          in (LTuple t', vars')
      canonicalizeLBVars' vars transMap (LPrim p) = (LPrim p, vars)
      canonicalizeLBVars' vars transMap (LY a) = (LY a, vars)
      canonicalizeLBVars' vars transMap (LCall id) = (LCall id, vars)
      canonicalizeLBVars' vars transMap (LSelect a) = (LSelect a, vars)
      canonicalizeLBVars' vars transMap (LInj tag idx t) =
          let (t, vars)  = canonicalizeLBVars' vars transMap t in
          (LInj tag idx t, vars)
      canonicalizeLBVars' vars transMap (LCase scrutinee branches) =
          let (scrutinee, vars) = canonicalizeLBVars' vars transMap scrutinee in
          let (branches, vars) = canonicalizeLBBranches vars transMap branches in
          (LCase scrutinee branches, vars)


mutual
  ||| Lambda base term size. Counts the applications and abstractions of a lambda base term
  export
  lbTmSize : LBTm -> Int
  lbTmSize (LApp l r) = 1 + (lbTmSize l + lbTmSize r)
  lbTmSize (LTuple tuple) = lbTupleSize tuple
  lbTmSize (LAbs id tm) = 1 + (lbTmSize tm)
  lbTmSize (LVar _)  = 1
  lbTmSize (LPrim _) = 1
  lbTmSize (LY _)    = 1
  lbTmSize (LCall _) = 1
  lbTmSize (LSelect _) = 1
  lbTmSize (LInj _ _ t) = 1 + lbTmSize t
  lbTmSize (LCase t branches) = 1 + lbTmSize t + lbTmBranchesSize branches

  lbTmBranchesSize : LBBranches -> Int
  lbTmBranchesSize MkLBNoBranches = 0
  lbTmBranchesSize (MkLBBranches _ _ rhs branches) = 1 + lbTmSize rhs + lbTmBranchesSize branches

  lbTupleSize : LBTuple -> Int
  lbTupleSize MkLBUnit = 0
  lbTupleSize (MkLBTuple tm rest) = lbTmSize tm + lbTupleSize rest

mutual
  ||| The first primitive of a term, left to right, that the predicate accepts.
  export
  firstPrim : (Prim -> Bool) -> LBTm -> Maybe Prim
  firstPrim f (LPrim p) = if f p then Just p else Nothing
  firstPrim f (LApp l r) = firstPrim f l <|> firstPrim f r
  firstPrim f (LAbs _ t) = firstPrim f t
  firstPrim f (LInj _ _ t) = firstPrim f t
  firstPrim f (LTuple t) = firstPrimTuple f t
  firstPrim f (LCase s bs) = firstPrim f s <|> firstPrimBranches f bs
  firstPrim _ _ = Nothing

  firstPrimTuple : (Prim -> Bool) -> LBTuple -> Maybe Prim
  firstPrimTuple _ MkLBUnit = Nothing
  firstPrimTuple f (MkLBTuple t rest) = firstPrim f t <|> firstPrimTuple f rest

  firstPrimBranches : (Prim -> Bool) -> LBBranches -> Maybe Prim
  firstPrimBranches _ MkLBNoBranches = Nothing
  firstPrimBranches f (MkLBBranches _ _ rhs rest) = firstPrim f rhs <|> firstPrimBranches f rest

||| Returns the list of ids this term includes
export
freevars : LBTm -> SortedSet Id
freevars term = go SortedSet.empty term
  where
    mutual
      go : SortedSet Id -> LBTm -> SortedSet Id
      go set (LApp l r)                 = go (go set l) r
      go set (LAbs id t)                = if contains id set
                                             then go set t
                                             else delete id (go set t)
      go set (LSelect _)                = set
      go set (LInj _ _ t)               = go set t
      go set (LCase scrutinee branches) = goBranches (go set scrutinee) branches
      go set (LTuple t)                 = goTuple set t
      go set (LVar id)                  = insert id set
      go set (LPrim p)                  = set
      go set (LY _)                     = set
      go set (LCall _)                  = set

      goBranches : SortedSet Id -> LBBranches -> SortedSet Id
      goBranches set MkLBNoBranches = set
      goBranches set (MkLBBranches tag x rhs branches) =
        let hypothesis = goBranches (go set rhs) branches in
        if contains x set
          then
            hypothesis
          else
            delete x hypothesis

      goTuple : SortedSet Id -> LBTuple -> SortedSet Id
      goTuple set MkLBUnit = set
      goTuple set (MkLBTuple tm rest) = goTuple (go set tm) rest


||| Does id occur in term?
export
occursInLB : (id : Id) -> LBTm -> Bool
occursInLB id tm = contains id (freevars tm)

public export
app : LBTm -> List LBTm -> LBTm
app t [] = t
app t (e :: es) = app (LApp t e) es

export
abs : List Id -> LBTm -> LBTm
abs [] body = body
abs (v :: vs) body = LAbs v (abs vs body)

export
fresh : St (Stream Id) Id
fresh = St.do
  x :: xs <- get
  put xs
  pure x

mutual
  export
  replace : LBTm -> List (Id, LBTm) -> St (Stream Id) LBTm
  replace (LApp a b) subst = [| LApp (replace a subst) (replace b subst) |]
  replace (LTuple tpl) subst = [| LTuple (replaceTuple tpl subst) |]
  replace (LVar y) [] = St.pure $ LVar y
  replace (LVar y) ((x, e) :: es) =
    if x == y
      then replace e es
      else replace (LVar y) es
      -- (y' ↦ f[y' / y])[e / x]
  replace (LAbs y f) subst = St.do
    y' <- fresh
    [| LAbs (pure y') (replace f ((y, LVar y') :: subst)) |]
  replace (LY a) subst = [| LY (pure a) |]
  replace (LCall id) subst = [| LCall (pure id) |]
  replace (LPrim p) subst = [| LPrim (pure p) |]
  replace (LSelect n) subst = [| LSelect (pure n) |]
  replace (LInj tag idx t) subst = [| LInj (pure tag) (pure idx) (replace t subst) |]
  replace (LCase scrutinee branches) subst = [| LCase (replace scrutinee subst) (replaceBranches branches subst) |]

  replaceBranches : LBBranches -> List (Id, LBTm) -> St (Stream Id) LBBranches
  replaceBranches MkLBNoBranches subst = [| MkLBNoBranches |]
  replaceBranches (MkLBBranches tag y rhs branches) subst = St.do
    y' <- fresh
    [| MkLBBranches (pure tag) (pure y') (replace rhs ((y, LVar y') :: subst)) (replaceBranches branches subst) |]

  replaceTuple : LBTuple -> List (Id, LBTm) -> St (Stream Id) LBTuple
  replaceTuple MkLBUnit subst = St.pure MkLBUnit
  replaceTuple (MkLBTuple tm rest) subst =
    St.[| MkLBTuple (replace tm subst) (replaceTuple rest subst) |]

||| The function table used to resolve `LCall` during evaluation: top-level function
||| name -> body. Built once from an `LBProgram` by `NormByEval.nbeEvalProg`/`normaliseProg`.
public export
LBFuncTable : Type
LBFuncTable = SortedMap Id LBTm

public export
lbFuncTable : LBProgram -> LBFuncTable
lbFuncTable = fromList . map (\(MkFunc name body) => (name, body))

export
||| Extracts all consecutive bound variables from nested `LAbs` terms.
||| If the input is an `LAbs`, it collects the variables and returns:
|||   - A list of extracted variables (in original order)
|||   - The final term that is not an `LAbs`
||| If the input is not an `LAbs`, returns `Nothing`.
decodeAbs : LBTm -> Maybe (List Id, LBTm)
decodeAbs (LAbs x tm) = Just (decodeAbs' [x] tm)  -- Start with the first variable
  where
    ||| Helper function to accumulate variables from consecutive `LAbs`
    ||| The list is reversed at the end to maintain the correct order.
    decodeAbs' : List Id -> LBTm -> (List Id, LBTm)
    decodeAbs' acc (LAbs x tm) = decodeAbs' (x :: acc) tm  -- Recursively accumulate variables
    decodeAbs' acc tm          = (reverse acc, tm)         -- Return collected variables and final term
decodeAbs _ = Nothing  -- Return Nothing if the term is not an `LAbs`

||| Constructs nested LAbs terms from a list of variables.
||| Example: `mkLAbs ["x", "y", "z"] body` → `LAbs "x" (LAbs "y" (LAbs "z" body))`
export
mkLAbs : List Id -> LBTm -> LBTm
mkLAbs [] body     = body                -- Base case: no variables, return body
mkLAbs (v :: vs) body = LAbs v (mkLAbs vs body)  -- Recursively build nested LAbs
