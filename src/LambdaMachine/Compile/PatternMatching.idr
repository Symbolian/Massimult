
module LambdaMachine.Compile.PatternMatching

import Lib.Names

import LambdaMachine.Compile.Errors

import Data.Bool
import Data.List
import Data.List.Elem
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.Stream
import Data.String

import Decidable.Equality

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Extension.Data.String
import Lib.Id
import Lib.Other
%default covering

-------------------------------------
-- HOW DOES PATTERN MATCHING WORK? --
-------------------------------------

-- A function is divided into clauses. Starting from the bottom any weakly subsumed clauses are removed. That is,
-- if a clause is weakly subsumed by any clause above it, then it is removed. This remove steo is repeated after each iteration of 'splitting',
-- and repeated again after the last 'split'. Weakly subsumed clauses are clauses which are 'less than or equal' a clause
-- above. They are the unreachable clauses. They are removed because otherwise the number of clauses will just keep
-- growing under 'splitting' and because removing them is required for coverage checking.
-- Splitting goes from left to right in a clause, from below upwards, but compares patterns vertically both above and below.
-- It looks to find a *strictly* subsuming pattern/variable and its *strictly* subsumed counterpart above or below
-- that being inspected. When found the type of the variable to split is determined by using the type of the subsumed pattern - which
-- depends simply on the fact that it must have a constructor to be strictly subsumed, and can therefore more easily be determined than
-- via unification. This is called 'type-free' splitting.

-- The very first remove step could be accompanied by a warning when a user-defined unreachable clause is removed. This must be done
-- before any splitting takes place.

---------------------------------
-- LIST AND STRING PRELIMINARIES
---------------------------------

public export
stripNamespace : String -> String
stripNamespace str = last splitter
  where
    splitter = split (\ c => c == '.') str

partial
traversal : ((a, b) -> (a, c)) -> (a, List b) -> (a, List c)
traversal f (acc, []) = (acc, [])
traversal f (acc, (x :: xs)) =
  let (acc, xs') = traversal f (acc, xs)
      (acc, x') = f (acc, x)
  in  (acc, x' :: xs')

-------------------------------
-- DEFINITIONS AND TYPES
-------------------------------

public export
record Environment where
  constructor MkEnv
  types : TypeEnv
  freshvars : Stream VarId

public export
ModuleST : Type
ModuleST = (Environment, Module)

public export
environmentOf : (Environment, b) -> Environment
environmentOf = fst

public export
contentsOf : (Environment, b) -> b
contentsOf = snd

public export
Decls : Type
Decls = List Decl

||| In BunchST it is understood that the Id of the function referred to by each Decl of a Decls are the same
public export
BunchST : Type
BunchST = (Environment, Decls)

||| In DeclsSt it is understood only that all the Decls pertaining to same Id are together, also within mutual blocks
public export
DeclsST : Type
DeclsST = (Environment, Decls)

-----------------------------------------------
-- Code for getting information from TypeEnv
-----------------------------------------------

||| All ConstrIds in TypeEnv - As per Jurgen's code using isUpper (I disown it!)
constructorIds : TypeEnv -> List ConstrId
constructorIds tenv = let scheme = schemes tenv in
  filter (\ (MkId id) => isUpper (assert_total (strHead (stripNamespace id))))
    (keys scheme)

-- All ConstrIds for Ty
constructors : TypeEnv -> Ty -> List ConstrId
constructors tenv resultType = let scheme = schemes tenv in
  filter (\ id => case lookup id scheme of
    Just (Forall _ ty') => resultTy ty' == resultType
    Nothing => False )
      (constructorIds tenv)

||| the Ty of a Constructor in the sense of having arrows
constructorsTy : TypeEnv -> ConstrId -> Maybe Ty
constructorsTy tenv constrid = let scheme = schemes tenv in
  case lookup constrid scheme of
    Just (Forall _ ty) => Just ty
    Nothing => Nothing

initArrow : Ty -> List Ty
initArrow (TVar x y _) = []
initArrow (TArrow x ty1 ty2) = ty1 :: initArrow ty2
initArrow (TCon x y xs) = []

endArrow : TypeEnv -> Ty -> Ty
endArrow tenv tvar@ (TVar x y _) = error "impossible endArrow"
endArrow tenv (TArrow ann ty1 ty2) = endArrow tenv ty2
endArrow tenv tcon@(TCon ann typeid pttns) = tcon

||| the Ty of a Constructor in the sense of end result
constructorsTy' : TypeEnv -> ConstrId -> Ty
constructorsTy' tenv constrid = let scheme = schemes tenv in
  case lookup constrid scheme of
    Just (Forall _ ty) => endArrow tenv ty
    Nothing => assert_total $ idris_crash "constructorsTy Error : Constructor with no Type"

-- Gives the number of Vars used by a ConstrId
constructorVars : TypeEnv -> ConstrId -> Nat
constructorVars tenv constrid =
  case constructorsTy tenv constrid of
    Nothing => 0
    Just x => length (initArrow x)

-------------------------------
-- Code for Patterns
-------------------------------

isPatternVar : Pattern -> Bool
isPatternVar (PatternVar _ _) = True
isPatternVar _ = False

mutual
 ||| That the first argument can be split by 0 or more splits to the second argument, ie the first subsumes the second
 subsumesP : Pattern -> Pattern -> Bool
 subsumesP (PatternConstr _ constrId xs) (PatternConstr _ constrId2 ys) =
   constrId == constrId2 && subsumesListP xs ys
 subsumesP (PatternConstr _ _ _) (PatternVar _ _) = False
 subsumesP (PatternConstr _ _ _) _ = False
 subsumesP (PatternVar _ _) _ = True
 subsumesP (PatternTuple _ ps1) (PatternTuple _ ps2) = length ps1 == length ps2 && subsumesListP ps1 ps2
 subsumesP (PatternTuple _ ps) (PatternVar _ _) = all isPatternVar ps
 subsumesP (PatternTuple _ _) _ = False
 subsumesP (PatternArray _ ps1) (PatternArray _ ps2) = length ps1 == length ps2 && subsumesListP ps1 ps2
 subsumesP (PatternArray _ ps) (PatternVar _ _) = all isPatternVar ps
 subsumesP (PatternArray _ _) _ = False

 ||| That the first List of Patterns can be split to the second List of Patterns, ie the first subsumes the second.
 subsumesListP : List Pattern -> List Pattern -> Bool
 subsumesListP [] [] = True
 subsumesListP [] (x :: xs) = False
 subsumesListP (x :: xs) [] = False
 subsumesListP (x :: xs) (y :: ys) = subsumesP x y && subsumesListP xs ys

||| Decides whether a Decl in an NDecl subsumes a later Decl. DataDecls automatically subsume.
subsumes : Decl -> Decl -> Bool
subsumes (MkFunc _ _ typx (MkBind _ _ xs _)) (MkFunc _ _ typx' (MkBind _ _ ys _)) = subsumesListP xs ys
subsumes (MkData _ _) _ = assert_total $ idris_crash "subsumes error : impossible case 1"
subsumes _ (MkData _ _) =  assert_total $ idris_crash "subsumes error : impossible case 2"   -- alternatively these can be set to 'True'
subsumes (MkMutual _ _) _ = assert_total $ idris_crash "subsumes error : impossible case 3"
subsumes _ (MkMutual _ _) = assert_total $ idris_crash "subsumes error : impossible case 4"
subsumes (MkUsing _ _ _) _ = assert_total $ idris_crash "subsumes error : impossible case 5"
subsumes _ (MkUsing _ _ _) = assert_total $ idris_crash "subsumes error : impossible case 6"
subsumes (MkFuncType _ _ _) _ = assert_total $ idris_crash "subsumes error : MkFuncType impossible case"
subsumes _ (MkFuncType _ _ _) = assert_total $ idris_crash "subsumes error : MkFuncType impossible case"

-- The split a variable takes against a tuple pattern, carried as a Ty beside the constructor
-- splits: the arity is all splitDeclOnVarIdTy needs (not the tuple type itself).
tupleSplitTy : Nat -> Ty
tupleSplitTy n = TCon emptyAnn (MkId "Internal.TupleSplit") (replicate n (tupleTy []))

tupleSplitArity : Ty -> Maybe Nat
tupleSplitArity (TCon _ (MkId "Internal.TupleSplit") args) = Just (length args)
tupleSplitArity _ = Nothing

-- This gives the variables that strictly subsume the subPattern
mutual
 strictPatternSubsumesP : TypeEnv -> Pattern -> Pattern -> List (VarId, Ty)
 strictPatternSubsumesP tenv (PatternConstr _ constrId xs) (PatternConstr _ constrId2 ys) =
   case constrId == constrId2 of
     False => []
     True => strictListPatternSubsumesListP tenv xs ys
 strictPatternSubsumesP tenv (PatternConstr _ constrId xs) (PatternVar _ _) = []
 strictPatternSubsumesP tenv (PatternConstr _ _ _) _ = []
 strictPatternSubsumesP tenv (PatternVar _ varid) (PatternConstr ann constrid pttns) = (varid, constructorsTy' tenv constrid) :: []
 strictPatternSubsumesP tenv (PatternVar _ _) (PatternVar _ _) = []
 -- a variable against a tuple splits into a tuple of the same arity (tupleSplitTy)
 strictPatternSubsumesP tenv (PatternVar _ varid) (PatternTuple _ ps) = [(varid, tupleSplitTy (length ps))]
 strictPatternSubsumesP tenv (PatternVar _ _) _ = []
 strictPatternSubsumesP tenv (PatternTuple _ ps1) (PatternTuple _ ps2) =
   if length ps1 == length ps2 then strictListPatternSubsumesListP tenv ps1 ps2 else []
 strictPatternSubsumesP tenv (PatternTuple _ _) _ = []
 strictPatternSubsumesP tenv (PatternArray _ ps1) (PatternArray _ ps2) =
   if length ps1 == length ps2 then strictListPatternSubsumesListP tenv ps1 ps2 else []
 strictPatternSubsumesP tenv (PatternArray _ _) _ = []

 -- Assumes the two Lists are the same length to be meaningful as required
 strictListPatternSubsumesListP : TypeEnv -> List Pattern -> List Pattern -> List (VarId, Ty)
 strictListPatternSubsumesListP tenv [] pttns2 = []
 strictListPatternSubsumesListP tenv (x :: xs) [] = []
 strictListPatternSubsumesListP tenv (x :: xs) (y :: ys) = strictPatternSubsumesP tenv x y ++ (strictListPatternSubsumesListP tenv xs ys)

-------------------------------
-- Code for Modules and Decls
-------------------------------

||| Finds the Id (VarId or the TypeId) of a Decl
export
declId : Decl -> Maybe Id
declId (MkFunc _ _ _ (MkBind _ varid _ _)) = Just varid
declId (MkData _ (MkDataDecl _ typeid _ _)) = Just typeid
declId (MkFuncType _ _ _) = Nothing
declId (MkMutual _ _) = Nothing
declId (MkUsing _ _ _) = error "declId(MkUsing)"

-- Decls is already grouped together:
insertDecl : Decl -> Decls -> Decls
insertDecl x [] = x :: []
insertDecl x (y :: ys) = case (declId x) of
  Nothing => x :: (y :: ys)
  Just id => case (Just id == declId y) of
    True => x :: (y :: ys)
    False => y :: (insertDecl x ys)

-- groups Decl together according to Id and/or ignoring mutuals as stand-alone
export
sortDecls : Decls -> Decls
sortDecls [] = []
sortDecls (x :: xs) = let xs' = sortDecls xs in insertDecl x xs'

-- removing subsumed clauses
removeSubsumedDecls :  Decls -> Decls
removeSubsumedDecls [] = []
removeSubsumedDecls (x :: xs) = x :: filter (\y => not (subsumes x y)) (removeSubsumedDecls xs)

||| Removes all subsumed function clauses and only permits one DataDecl alone
export
removeSubsumedBunchST : BunchST -> BunchST
removeSubsumedBunchST (environment, decls) = (environment, (removeSubsumedDecls decls))

splitOnVarId : VarId -> List Decl -> List Decl -> (List Decl, List Decl)
splitOnVarId varid acc [] = (acc, [])
splitOnVarId varid acc (x@(MkFunc ann arity mbty (MkBind ann' varid' pttns tm)) :: xs) =
  case varid == varid' of
    True => splitOnVarId varid (x :: acc) xs
    False => (acc, x :: xs)
splitOnVarId varid acc xs = (acc, xs)

||| Applying a BunchST function throughout a whole ModuleST
partial
applyBunchSTFunctionToModuleST : (BunchST -> BunchST) -> (ModuleST -> ModuleST)
applyBunchSTFunctionToModuleST bfunction modst@(environment, (MkModule annotation name imports [])) = modst
applyBunchSTFunctionToModuleST bfunction (environment, (MkModule annotation name imports (myfunc@(MkFunc ann arity mty (MkBind ann' varid pttns tm)) :: xs))) =
  let splitonvaridxs = splitOnVarId varid [] xs
      xs' = reverse (fst splitonvaridxs)
      rest = snd splitonvaridxs
      bunched = bfunction (environment, (myfunc :: xs'))  -- all have the same VarId
      environment' = environmentOf bunched
      bunched' = contentsOf bunched
      rest' = applyBunchSTFunctionToModuleST bfunction (environment', MkModule annotation name imports rest)
      environment'' = environmentOf rest'
      restdecls = (contentsOf rest').decls
  in  (environment'', MkModule annotation name imports (bunched' ++ restdecls))
applyBunchSTFunctionToModuleST bfunction (environment, (MkModule annotation name imports ((MkData x y) :: xs))) =
  let xsmod = applyBunchSTFunctionToModuleST bfunction (environment, MkModule annotation name imports xs)
      xs' = (contentsOf xsmod).decls
  in (environmentOf xsmod, MkModule annotation name imports ((MkData x y) :: xs'))
applyBunchSTFunctionToModuleST bfunction (environment, (MkModule annotation name imports ((MkMutual ann decls) :: xs))) =
  let xsmod = applyBunchSTFunctionToModuleST bfunction (environment, MkModule annotation name imports xs)
      xs' = (contentsOf xsmod).decls
      environment' = (environmentOf xsmod)
      mutmod = applyBunchSTFunctionToModuleST bfunction (environment', MkModule annotation name imports decls)
      mutdecls = (contentsOf mutmod).decls
  in  (environmentOf mutmod , MkModule annotation name imports ((MkMutual ann mutdecls) :: xs'))
-- a standalone forward declaration (manual 6.2) has done its work in type inference: dropped
applyBunchSTFunctionToModuleST bfunction (environment, (MkModule annotation name imports (MkFuncType {} :: xs))) =
  applyBunchSTFunctionToModuleST bfunction (environment, MkModule annotation name imports xs)
applyBunchSTFunctionToModuleST bfunction (environment, (MkModule annotation name imports (decl :: xs))) =
  let xsmod = applyBunchSTFunctionToModuleST bfunction (environment, MkModule annotation name imports xs)
  in (environmentOf xsmod, MkModule annotation name imports (decl :: (contentsOf xsmod).decls))

applyDeclFunctionToDecls : (Environment -> Decl -> (Environment, Decl)) -> (Environment, Decls) -> (Environment, Decls)
applyDeclFunctionToDecls declf (environment, []) = (environment, [])
applyDeclFunctionToDecls declf (environment, (x :: xs)) =
  let x' = declf environment x
      ind = applyDeclFunctionToDecls declf ((environmentOf x'), xs)
  in  (environmentOf ind, ((contentsOf x') :: (contentsOf ind)))

applyDeclFunctionToModuleST : (Environment -> Decl -> (Environment, Decl)) -> ModuleST -> ModuleST
applyDeclFunctionToModuleST declf modx@(environment, (MkModule annotation name imports decls)) =
  let decls' = applyDeclFunctionToDecls declf (environment, decls) in
  (environmentOf decls', MkModule annotation name imports (contentsOf decls'))

||| Assumes COMP is head of List
partial
export
splitCOMPOfProg : Program -> (Module, List Module)
splitCOMPOfProg (MkProgram _ _ []) =  error "impossible empty program"
splitCOMPOfProg prog@(MkProgram annotation mainModuleName (modx :: modules)) = (modx, modules)

||| Assumption : __COMP__ is the first Module, and present. Then this applies bfunction to every BunchSt of Decl.
partial export
applyToCompOfProg : Environment -> Program -> (BunchST -> BunchST) -> (Environment, Program)
applyToCompOfProg environment prog@( MkProgram annotation mainModuleName modules) bfunction =
  let splitP = splitCOMPOfProg prog
      comp' : ModuleST
      comp' = applyBunchSTFunctionToModuleST bfunction (environment, fst splitP)
  in  (fst comp', MkProgram annotation mainModuleName ((snd comp') :: (snd splitP)))

||| Assumption : __COMP__ is the first Module, and present. Then this applies dfunction to every function Decl, passing Environment.
export
applyToDeclsOfComp : Environment -> Program -> (Environment -> Decl -> (Environment, Decl)) -> (Environment, Program)
applyToDeclsOfComp environment prog@(MkProgram annotation mainModuleName modules) dfunction =
  let splitP = splitCOMPOfProg prog
      nonComps = snd splitP  -- modules which are not __Comp__
      comp' : ModuleST
      comp' = applyDeclFunctionToModuleST dfunction (environment, fst splitP)
  in  (environmentOf comp', MkProgram annotation mainModuleName ((contentsOf comp') :: nonComps))

--------------------------------------------
-- Filling Patterns and Substituting Terms
--------------------------------------------

-- Filler code

mutual
 fillVarIdOfPatternList : List Pattern -> VarId -> Pattern -> List Pattern
 fillVarIdOfPatternList [] varid filler = []
 fillVarIdOfPatternList (pttn :: pttns) varid filler = fillVarIdOfPattern pttn varid filler :: (fillVarIdOfPatternList pttns varid filler)

 fillVarIdOfPattern : Pattern -> VarId -> Pattern -> Pattern
 fillVarIdOfPattern (PatternConstr ann constrid pttns) varid filler = PatternConstr ann constrid (fillVarIdOfPatternList pttns varid filler)
 fillVarIdOfPattern (PatternVar ann varid') varid filler with (varid' == varid)
   fillVarIdOfPattern (PatternVar ann varid') varid filler | False = PatternVar ann varid'
   fillVarIdOfPattern (PatternVar ann varid') varid filler | True = filler
 fillVarIdOfPattern (PatternTuple ann pttns) varid filler = PatternTuple ann (fillVarIdOfPatternList pttns varid filler)
 fillVarIdOfPattern (PatternArray ann pttns) varid filler = PatternArray ann (fillVarIdOfPatternList pttns varid filler)

mutual
 ||| Substitute a Pattern into VarId to form a new CaseExpression
 fillVarIdOfCaseExpression : CaseExpression -> VarId -> Pattern -> CaseExpression
 fillVarIdOfCaseExpression (MkCase ann pttn' tm) varid pttn = MkCase ann (fillVarIdOfPattern pttn' varid pttn) (fillVarIdOfTm tm varid pttn)

 ||| Substitute a Pattern into VarId to form a new List CaseExpression
 fillVarIdOfCaseExpressionList : List CaseExpression -> VarId -> Pattern -> List CaseExpression
 fillVarIdOfCaseExpressionList [] varid pttn = []
 fillVarIdOfCaseExpressionList (x :: xs) varid pttn = fillVarIdOfCaseExpression x varid pttn :: (fillVarIdOfCaseExpressionList xs varid pttn)

 ||| Substitute a Pattern into VarId to form a new Binding
 fillVarIdOfBinding : Binding -> VarId -> Pattern -> Binding
 fillVarIdOfBinding (MkBind ann varid' pttns tm) varid pttn = MkBind ann varid' (fillVarIdOfPatternList pttns varid pttn) (fillVarIdOfTm tm varid pttn)

 ||| Substitute a Pattern into VarId to form a new List Binding
 fillVarIdOfBindingList : List Binding -> VarId -> Pattern -> List Binding
 fillVarIdOfBindingList [] varid pttns = []
 fillVarIdOfBindingList (x :: xs) varid pttn = fillVarIdOfBinding x varid pttn :: (fillVarIdOfBindingList xs varid pttn)

 ||| Substitutes a Pattern into VarId to form a new Tm term
 fillVarIdOfTm : Tm -> VarId -> Pattern -> Tm
 fillVarIdOfTm (TmVar ann varid') varid pttn with (varid' == varid)
   fillVarIdOfTm (TmVar ann varid') varid pttn | False = TmVar ann varid'                                -- passes through untouched
   fillVarIdOfTm (TmVar ann varid') varid pttn | True = patternToTerm pttn                               -- critical to function
 fillVarIdOfTm (TmHole ann holeid) varid pttn = TmHole ann holeid                                        -- shouldn't be present at this stage
 fillVarIdOfTm (TmAbs ann pttn' tm) varid pttn = TmAbs ann (fillVarIdOfPattern pttn' varid pttn) (fillVarIdOfTm tm varid pttn)
 fillVarIdOfTm (TmApp ann tm1 tm2) varid pttn = TmApp ann (fillVarIdOfTm tm1 varid pttn) (fillVarIdOfTm tm2 varid pttn)
 fillVarIdOfTm (TmTuple ann tuple) varid pttn = TmTuple ann (fillVarIdOfTuple tuple varid pttn)
 fillVarIdOfTm (TmArray ann array) varid pttn = TmArray ann (fillVarIdOfArray array varid pttn)
 -- TmArray ann (map (\ tm => fillVarIdOfTm tm varid pttn) tms)
 fillVarIdOfTm (TmLet ann bindings tm) varid pttn = TmLet ann (fillVarIdOfBindingList bindings varid pttn) (fillVarIdOfTm tm varid pttn) -- doesn't touch bound variables
 fillVarIdOfTm (TmIf ann booltm tm2 tm3) varid pttn = TmIf ann (fillVarIdOfTm booltm varid pttn) (fillVarIdOfTm tm2 varid pttn) (fillVarIdOfTm tm3 varid pttn)
 fillVarIdOfTm (TmConstr ann constrid ind arity) varid pttn = (TmConstr ann constrid ind arity)                              -- pass through untouched
 fillVarIdOfTm (TmCase ann case_tm caseexprs) varid pttn = TmCase ann (fillVarIdOfTm case_tm varid pttn) (fillVarIdOfCaseExpressionList caseexprs varid pttn)
 fillVarIdOfTm (TmLiteral ann lit litid) varid pttn = TmLiteral ann lit litid                                        -- shouldn't be present at this stage?
 fillVarIdOfTm (TmPrim ann prim) varid pttn = TmPrim ann prim
 fillVarIdOfTm (TmSelect ann prim) varid pttn = TmSelect ann prim
 fillVarIdOfTm (TmPick ann prim) varid pttn = TmPick ann prim
 fillVarIdOfTm t@(TmAmbiguous _ _) varid pttn = t
 fillVarIdOfTm (TmUsing ann ids nums scope) varid pttn = TmUsing ann ids nums (fillVarIdOfTm scope varid pttn)
 fillVarIdOfTm (TmDo ann block) varid pttn = TmDo ann (fillVarIdOfDoBlock block varid pttn)
 fillVarIdOfTm (TmIdiom ann tm) varid pttn = TmIdiom ann (fillVarIdOfTm tm varid pttn)
 fillVarIdOfTm (TmBang ann tm) varid pttn = TmBang ann (fillVarIdOfTm tm varid pttn)

 fillVarIdOfDoClause : DoClause -> VarId -> Pattern -> DoClause
 fillVarIdOfDoClause (DoBinder ann varid' tm) varid pttn = DoBinder ann varid' (fillVarIdOfTm tm varid pttn)
 fillVarIdOfDoClause (DoLet ann varid' tm) varid pttn = DoLet ann varid' (fillVarIdOfTm tm varid pttn)
 fillVarIdOfDoClause (DoExpr ann tm) varid pttn = DoExpr ann (fillVarIdOfTm tm varid pttn)

 fillVarIdOfDoBlock : DoBlock -> VarId -> Pattern -> DoBlock
 fillVarIdOfDoBlock (MkDoBlock ann init (ann', last)) varid pttn =
   MkDoBlock ann (map (\c => fillVarIdOfDoClause c varid pttn) init) (ann', fillVarIdOfTm last varid pttn)

 fillVarIdOfTuple : LMTuple -> VarId -> Pattern -> LMTuple
 fillVarIdOfTuple MkLMUnit varid pttn = MkLMUnit
 fillVarIdOfTuple (MkLMTuple tm rest) varid pttn = MkLMTuple (fillVarIdOfTm tm varid pttn) (fillVarIdOfTuple rest varid pttn)

 fillVarIdOfArray : LMArray -> VarId -> Pattern -> LMArray
 fillVarIdOfArray MkLMEmpty varid pttn = MkLMEmpty
 fillVarIdOfArray (MkLMArray tm rest) varid pttn = MkLMArray (fillVarIdOfTm tm varid pttn) (fillVarIdOfArray rest varid pttn)

-- Splitting and substitution code

splitVarIdOfBindingHlp : Binding -> VarId -> List Pattern -> List Binding
splitVarIdOfBindingHlp binding varid [] = []
splitVarIdOfBindingHlp binding varid (x :: xs) = fillVarIdOfBinding binding varid x :: (splitVarIdOfBindingHlp binding varid xs)

||| Fills a binding with the List Pattern of VarId split, creating a List Binding of splits
splitVarIdOfBinding : Binding -> VarId -> List Pattern -> List Binding
splitVarIdOfBinding binding varid [] = (binding :: [])  -- no split possible, leave alone
splitVarIdOfBinding binding varid (x :: xs) = splitVarIdOfBindingHlp binding varid (x :: xs)

partial
fillerVars : Ann -> (Environment, ConstrId) -> (Environment, List VarId)
fillerVars ann (environment, constrid) =
  let numbernewvars = constructorVars environment.types constrid
      newvars = take numbernewvars environment.freshvars in
        (MkEnv environment.types (drop numbernewvars (environment.freshvars)), newvars)

||| Defines the Pattern given by a constructor ConstrId to be used in Substitions. Eg. S gives (S x)
||| with new (x : Nat) created.
partial
fillerPattern : Ann -> (Environment, ConstrId) -> (Environment, Pattern)
fillerPattern ann (environment, constrid) =
  let fillervars = fillerVars ann (environment, constrid)
      environment' = environmentOf fillervars
      fillervarlist = contentsOf fillervars
      varpatternlist : List Pattern
      varpatternlist = map (\ v => PatternVar ann v) fillervarlist
  in  (environment', PatternConstr ann constrid varpatternlist)

||| Defines the Pattern given by a constructor ConstrId to be used in Substitions. Eg. Z, S gives [Z, (S x)]
||| with new (x : Nat) created.
partial
fillerPatternList : Environment -> Ann -> List ConstrId -> (Environment, List Pattern)
fillerPatternList environment ann constrids = (traversal (fillerPattern ann) (environment, constrids))

newMkFuncs : Ann -> Maybe Ty -> List Binding -> Decls
newMkFuncs ann typexpr bindings = map (\ b => MkFunc ann (Just (bindingArity b)) typexpr b) bindings

||| Splits an MkFunc NDecl on a VarID
covering
splitDeclOnVarIdTy : Environment -> Decl -> VarId -> Ty -> (Environment, Decls)
splitDeclOnVarIdTy environment nd@((MkData ann binding)) varid ty = (environment, nd :: [])
splitDeclOnVarIdTy environment nd@(decl@(MkFunc ann arity typexpr binding)) varid ty =
  let varidfillerpatterns : (Environment, List Pattern)
      varidfillerpatterns = case tupleSplitArity ty of
        Just n => -- one tuple of fresh variables
          let vars = map (PatternVar ann) (take n environment.freshvars)
              environment' = MkEnv environment.types (drop n environment.freshvars)
          in (environment', [PatternTuple ann vars])
        Nothing => fillerPatternList environment ann (constructors environment.types ty)
      newbindings = splitVarIdOfBinding binding varid (contentsOf varidfillerpatterns)
      newfuncs = newMkFuncs ann typexpr newbindings
  in  (environmentOf varidfillerpatterns, newfuncs)
splitDeclOnVarIdTy environment nd@(decl@(MkMutual _ _ )) varid ty = error "splitDeclOnVarIdTy : impossible case"
splitDeclOnVarIdTy environment (MkFuncType {}) varid ty = error "splitDeclOnVarIdTy(MkFuncType)"
splitDeclOnVarIdTy environment (MkUsing {}) varid ty = error "splitDeclOnVarIdTy(MkUsing)"

---------------------------------------------------------------------
-- Vertical subsumption and iterating the pattern matching algorithm
---------------------------------------------------------------------

-- The following section of code tests for vertically subsumption of patterns

testStrictlySubsumingPatternTyHlp : TypeEnv -> Pattern -> Pattern -> Maybe (VarId, Ty)
testStrictlySubsumingPatternTyHlp tenv pttn pttn' =
  case strictPatternSubsumesP tenv pttn pttn' of
    [] => Nothing
    (x :: xs) => Just x

testStrictlySubsumingPatternTy : TypeEnv -> Pattern -> List Pattern -> Maybe (VarId, Ty)
testStrictlySubsumingPatternTy tenv pttn [] = Nothing
testStrictlySubsumingPatternTy tenv pttn (x :: xs) =
  case testStrictlySubsumingPatternTy tenv pttn xs of
    Just varidty => Just varidty
    Nothing => testStrictlySubsumingPatternTyHlp tenv pttn x

sliceVertically : Decls -> Nat -> List Pattern
sliceVertically [] n = []
sliceVertically (MkData _ _ :: xs) n = sliceVertically xs n   -- ignore illegal
sliceVertically (MkFuncType _ _ _ :: xs) n = sliceVertically xs n
sliceVertically (MkMutual _ _ :: xs) n = sliceVertically xs n -- ignore illegal
sliceVertically (MkUsing {} :: xs) n = error "sliceVertically(MkUsing)"
sliceVertically (MkFunc _ _ _ (MkBind _ _ pttns _) :: xs) n with (inBounds n pttns)
  sliceVertically (MkFunc _ _ _ (MkBind _ _ pttns _) :: xs) n | (No contra) = []  -- index n out of bounds
  sliceVertically (MkFunc _ _ _ (MkBind _ _ pttns _) :: xs) n | (Yes prf) = index n pttns :: (sliceVertically xs n)

testStrictlySubsumingPatternsTyHlp2 : TypeEnv -> List Pattern -> Decls -> Nat ->  Maybe (VarId, Ty)
testStrictlySubsumingPatternsTyHlp2 tenv pttns decls n with (inBounds n pttns)
  testStrictlySubsumingPatternsTyHlp2 tenv pttns decls n | (No contra) = Nothing
  testStrictlySubsumingPatternsTyHlp2 tenv pttns decls n | (Yes prf) = testStrictlySubsumingPatternTy tenv (index n pttns) (sliceVertically decls n)

testStrictlySubsumingPatternsTyHlp : TypeEnv -> List Pattern -> Decls -> Nat -> Maybe (VarId, Ty)
testStrictlySubsumingPatternsTyHlp tenv pttns decls 0 = Nothing
testStrictlySubsumingPatternsTyHlp tenv pttns decls (S k) =
  let step = testStrictlySubsumingPatternsTyHlp2 tenv pttns decls k in
    case testStrictlySubsumingPatternsTyHlp tenv pttns decls k of
      Nothing => step
      Just x => Just x

testStrictlySubsumingPatternsTy : TypeEnv -> List Pattern -> Decls -> Maybe (VarId, Ty)
testStrictlySubsumingPatternsTy tenv pttns decls = testStrictlySubsumingPatternsTyHlp tenv pttns decls (length pttns)

varIdIsStrictlySubsumingDeclTy : TypeEnv -> Decl -> Decls -> Maybe (VarId, Ty)
varIdIsStrictlySubsumingDeclTy tenv func@(MkFunc ann arity typexpr (MkBind _ _ pttns _)) decls = testStrictlySubsumingPatternsTy tenv pttns decls
varIdIsStrictlySubsumingDeclTy tenv (MkData x y) decls = assert_total $ idris_crash "varIdIStrictlySubsumingDecl error: impossible case assuming no datadecls get here"  -- could be Nothing, I have a doubt that this should crash ***
varIdIsStrictlySubsumingDeclTy tenv mut@(MkMutual ann xs) decls = Nothing
varIdIsStrictlySubsumingDeclTy tenv (MkFuncType _ _ _) decls = Nothing
varIdIsStrictlySubsumingDeclTy tenv (MkUsing {}) decls = error "varIdIsStrictlySubsumingDeclTy(MkUsing)"

declWithStrictlySubsumingParamHlp : TypeEnv -> Decls -> Decls ->  Maybe (Nat, (VarId, Ty))
declWithStrictlySubsumingParamHlp tenv [] alldecls = Nothing
declWithStrictlySubsumingParamHlp tenv (x :: xs) decls =
  case declWithStrictlySubsumingParamHlp tenv xs decls of
    Just nvarsty => Just nvarsty
    Nothing => case varIdIsStrictlySubsumingDeclTy tenv x decls of
      Nothing => Nothing
      Just nvarsty' => Just (length xs, nvarsty')

||| Starting at the bottom of an Decls list, we find the lowest Decl 'inverse index' and a parameter VarId that are strictly subsuming
||| That is, we identify which VarId to split next.
declWithStrictlySubsumingParam : TypeEnv -> Decls -> Maybe (Nat, (VarId, Ty))
declWithStrictlySubsumingParam tenv decls = declWithStrictlySubsumingParamHlp tenv decls decls

invertIndex : (inverseindex : Nat) -> (lengthlist : Nat) -> Maybe Nat
invertIndex _ 0 = Nothing
invertIndex 0 (S k) = Just k
invertIndex (S j) (S k) = invertIndex j k

||| Finds the next strictly subsuming (sub)pattern (looking vertically both up and down), take the next variable in that subsuming pattern
||| and split on it. It may or may not still be subsuming as a result of one iteration, but either way this is iterated.
splitOnStrictlySubsumingDecl : BunchST -> Maybe BunchST
splitOnStrictlySubsumingDecl start@(environment, decls) =
  case declWithStrictlySubsumingParam environment.types decls of
    Nothing => Nothing
    Just (n, (varid, ty)) => case invertIndex n (length decls) of
      Nothing => Nothing
      Just index =>
        let top = take index decls
            end = drop index decls in case end of
              [] => Nothing
              middle :: bottom =>
                let newmiddle = splitDeclOnVarIdTy environment middle varid ty in
                  Just (environmentOf newmiddle, top ++ (contentsOf newmiddle) ++ bottom)

||| Pattern Matching implemented here:
||| The idea is that horizontal orthogonality can only be broken when there is either one line subsumed by another or when
||| there is (vertically) one pattern (or subpattern) that strictly subsumes a vertical counterpart. So, first, one removes
||| all subsumed clauses. Then one splits on a strictly subsuming pattern variable (starting from the bottom to maintain the correct ordering).
||| However, the subsuming pattern can be anywhere vertically above or below.
||| Repeat splitting until no change. Finish with a removeSubsumed in case the last split created a subsumed clause.
export
splitAndRemoveBunchST : BunchST -> BunchST
splitAndRemoveBunchST bunchst = case splitOnStrictlySubsumingDecl (removeSubsumedBunchST bunchst) of
  Nothing => removeSubsumedBunchST bunchst
  Just bunchst' => splitAndRemoveBunchST bunchst'

--------------------------------
-- Split and Remove For Cases --
--------------------------------

caseToBinding : Pattern -> Tm -> Binding
caseToBinding pttn tm = MkBind (annotationTm tm) (MkId "null") (pttn :: []) tm

caseToDecl : CaseExpression -> Decl
caseToDecl (MkCase ann pttn tm) = let binding' = (caseToBinding pttn tm) in
  MkFunc ann (Just (bindingArity binding')) Nothing binding'

casesToBunch : List CaseExpression -> Decls
casesToBunch [] = []
casesToBunch (x :: xs) = caseToDecl x :: casesToBunch xs

patternSTToCaseExpressionST : Environment -> Pattern -> Tm -> (Environment, CaseExpression)
patternSTToCaseExpressionST environment pttn tm = (environment, MkCase (annotationTm tm) pttn tm)

bindingSTToCaseExpressionST : Environment -> Binding -> (Environment, CaseExpression)
bindingSTToCaseExpressionST environment (MkBind ann varid [] tm) = assert_total $ idris_crash ("empty Binding not allowed in bindingSTToCaseExpressionST")
bindingSTToCaseExpressionST environment (MkBind ann varid (x :: (y :: xs)) tm) = assert_total $ idris_crash ("non-singleton Binding of s Let not allowed in bindingSTToCaseExpressionST")
bindingSTToCaseExpressionST environment (MkBind ann varid (pttn :: []) tm) = patternSTToCaseExpressionST environment pttn tm

-- MkCase: Ann -> Pattern -> Tm -> CaseExpression
declSTToCaseExpressionST : Environment -> Decl -> (Environment, CaseExpression)
declSTToCaseExpressionST environment (MkFunc ann arity mbty binding) = bindingSTToCaseExpressionST environment binding
declSTToCaseExpressionST environment (MkData _ _) = assert_total $ idris_crash ("MkData not allowed in declSTToCaseExpressionST")
declSTToCaseExpressionST _ _ = assert_total $ idris_crash "impossible mutual in declSTToCaseExpressionST"

bunchSTToCaseExpressionST : BunchST -> (Environment, List CaseExpression)
bunchSTToCaseExpressionST (environment, []) = (environment, [])
bunchSTToCaseExpressionST (environment, (x :: xs)) =
  let (environment', cs) = bunchSTToCaseExpressionST (environment, xs)
      (environment'', c) = declSTToCaseExpressionST environment' x
  in  (environment'', c :: cs)

mutual
  splitAndRemoveInsideCasexpr : Environment -> CaseExpression -> (Environment, CaseExpression)
  splitAndRemoveInsideCasexpr environment (MkCase ann pttn tm) =
    let (environment', tm') = splitAndRemoveCasesHlp environment tm
    in  (environment', MkCase ann pttn tm')

  splitAndRemoveInsideCasexprs : Environment -> List CaseExpression -> (Environment, List CaseExpression)
  splitAndRemoveInsideCasexprs environment [] = (environment, [])
  splitAndRemoveInsideCasexprs environment (x :: xs) =
    let (environment', x') = splitAndRemoveInsideCasexpr environment x
        (environment'', xs') = splitAndRemoveInsideCasexprs environment' xs
    in  (environment'', (x' :: xs'))

  -- the tm that is 'split' here is not visible and is undergoing its own checks
  splitAndRemoveCasexprs : Environment -> List CaseExpression -> (Environment, List CaseExpression)
  splitAndRemoveCasexprs environment casexprs =
    let (environment', casexprs') = splitAndRemoveInsideCasexprs environment casexprs
        casesAsBunch = casesToBunch casexprs'
    in  bunchSTToCaseExpressionST (splitAndRemoveBunchST (environment', casesAsBunch))

  -- I have a doubt here - these bindings only come from a Let, are these singletons?
  splitAndRemoveBindings : Environment -> List Binding -> (Environment, List Binding)
  splitAndRemoveBindings environment [] = (environment, [])
  splitAndRemoveBindings environment ((MkBind ann varid pttns tm) :: xs) =
    let (environment', xs') = splitAndRemoveBindings environment xs
        (environment'', tm') = splitAndRemoveCasesHlp environment' tm
    in  (environment'', (MkBind ann varid pttns tm') :: xs')

  splitAndRemoveLMTuple : Environment -> LMTuple -> (Environment, LMTuple)
  splitAndRemoveLMTuple environment (MkLMTuple tm lmt) =
    let (environment', lmt') = splitAndRemoveLMTuple environment lmt
        (environment'', tm') = splitAndRemoveCasesHlp environment' tm
    in  (environment'', MkLMTuple tm' lmt')
  splitAndRemoveLMTuple environment MkLMUnit = (environment, MkLMUnit)

  splitAndRemoveLMArray : Environment -> LMArray -> (Environment, LMArray)
  splitAndRemoveLMArray environment (MkLMArray tm lmt) =
    let (environment', lmt') = splitAndRemoveLMArray environment lmt
        (environment'', tm') = splitAndRemoveCasesHlp environment' tm
    in  (environment'', MkLMArray tm' lmt')
  splitAndRemoveLMArray environment MkLMEmpty = (environment, MkLMEmpty)

  splitAndRemoveCasesHlp : Environment -> Tm -> (Environment, Tm)
  splitAndRemoveCasesHlp environment (TmAbs ann pttn tm1) =
    let (environment', tm1') = splitAndRemoveCasesHlp environment tm1
    in  (environment', (TmAbs ann pttn tm1'))
  splitAndRemoveCasesHlp environment (TmApp ann tm1 tm2) =
    let (environment', tm1') = splitAndRemoveCasesHlp environment tm1
        (environment'', tm2') = splitAndRemoveCasesHlp environment' tm2
    in  (environment'', TmApp ann tm1' tm2')
  splitAndRemoveCasesHlp environment (TmLet ann bindings tm1) =
    let (environment', bindings') = splitAndRemoveBindings environment bindings
        (environment'', tm1') = splitAndRemoveCasesHlp environment' tm1
    in  (environment'', TmLet ann bindings' tm1')
  splitAndRemoveCasesHlp environment (TmIf ann tm0 tm1 tm2) =
    let tm0' = splitAndRemoveCasesHlp environment tm0
        tm0'' = contentsOf tm0'
        tm1' = splitAndRemoveCasesHlp (environmentOf tm0') tm1
        tm1'' = contentsOf tm1'
        tm2' = splitAndRemoveCasesHlp (environmentOf tm1') tm2
        tm2'' = contentsOf tm2'
    in  (environmentOf tm2', TmIf ann tm0'' tm1'' tm2'')
  splitAndRemoveCasesHlp environment (TmCase ann tm casexprs) =
    let (environment', tm') = splitAndRemoveCasesHlp environment tm
        (environment'', casexprs') = splitAndRemoveCasexprs environment' casexprs
    in  (environment'', TmCase ann tm' casexprs')
  splitAndRemoveCasesHlp environment (TmTuple ann lmt) =
    let (environment', lmt') = splitAndRemoveLMTuple environment lmt
    in  (environment', TmTuple ann lmt')
  splitAndRemoveCasesHlp environment (TmArray ann lmt) =
    let (environment', lmt') = splitAndRemoveLMArray environment lmt
    in  (environment', TmArray ann lmt')
  splitAndRemoveCasesHlp environment tm = (environment, tm)


mutual
  splitAndRemoveCasesDecls : Environment -> List Decl -> (Environment, List Decl)
  splitAndRemoveCasesDecls environment [] = (environment, [])
  splitAndRemoveCasesDecls environment (decl :: decls) =
    let (environment', decls') = splitAndRemoveCasesDecls environment decls
        (environment'', decl') = splitAndRemoveCases environment' decl
    in  (environment'', decl' :: decls')

  export
  splitAndRemoveCases : Environment -> Decl -> (Environment, Decl)
  splitAndRemoveCases environment (MkData ann dd) = (environment, MkData ann dd)
  splitAndRemoveCases environment (MkFunc ann arity mbty (MkBind ann' varid pttns tm)) =
    let (environment', tm') = splitAndRemoveCasesHlp environment tm in
        (environment', (MkFunc ann arity mbty (MkBind ann' varid pttns tm')))
  splitAndRemoveCases environment (MkMutual ann decls) =
    let (environment', decls') = splitAndRemoveCasesDecls environment decls
    in  (environment', MkMutual ann decls')
  splitAndRemoveCases environment ft@(MkFuncType _ _ _) = (environment, ft)
  splitAndRemoveCases environment (MkUsing {}) = error "splitAndRemoveCases(MkUsing)"

------------------------------------------------------------------------
-- Repeat variables. This code removes repeat variables from a clause --
--              Also does the RHS, ie in Let statements               --
------------------------------------------------------------------------

-- For example, f x x = something, is illegal, and must throw an error.

mutual
  ||| checks for repeat variables in a Pattern based on a List VarId of variables so far, recursively evaluated
  errorOnRepeatVarPattern : List VarId -> Pattern -> Either CompilerError (List VarId, Pattern)
  errorOnRepeatVarPattern varids (PatternConstr ann constrid pttns) =
    case errorOnRepeatVarListPattern varids pttns of
      Left error => Left error
      Right (varids', pttns') => Right (varids', PatternConstr ann constrid pttns')
  errorOnRepeatVarPattern varids (PatternVar ann varid) =
    case isElem varid varids of
      Yes x => Left (RepeatVariable ann varid)
      No  y => Right (varid :: varids, PatternVar ann varid)
  errorOnRepeatVarPattern varids (PatternTuple ann pttns) =
    case errorOnRepeatVarListPattern varids pttns of
      Left error => Left error
      Right (varids', pttns') => Right (varids', PatternTuple ann pttns')
  errorOnRepeatVarPattern varids (PatternArray ann pttns) =
    case errorOnRepeatVarListPattern varids pttns of
      Left error => Left error
      Right (varids', pttns') => Right (varids', PatternArray ann pttns')

  ||| checks for repeat variables in a Pattern based on a List VarId of variables so far, recursively evaluated
  errorOnRepeatVarListPattern : List VarId -> List Pattern -> Either CompilerError (List VarId, List Pattern)
  errorOnRepeatVarListPattern varids [] = Right (varids, [])
  errorOnRepeatVarListPattern varids (x :: xs) =
    case errorOnRepeatVarListPattern varids xs of
      Left error => Left error
      Right (varids', xs') =>
        case errorOnRepeatVarPattern varids' x of
          Left error => Left error
          Right (varids'', x') => Right (varids'', x' :: xs')

mutual
  errorOnRepeatVarBinding : Binding -> Maybe CompilerError
  errorOnRepeatVarBinding (MkBind ann varid pttns tm) = case (errorOnRepeatVarTerm tm) of
    Just error => Just error
    Nothing => case (errorOnRepeatVarListPattern [] pttns) of
      Left error => Just error
      _ => Nothing

  errorOnRepeatVarBindings : List Binding -> Maybe CompilerError
  errorOnRepeatVarBindings [] = Nothing
  errorOnRepeatVarBindings (x :: xs) = case (errorOnRepeatVarBindings xs) of
    Just error => Just error
    Nothing => errorOnRepeatVarBinding x

  errorOnRepeatVarCasexpr : CaseExpression -> Maybe CompilerError
  errorOnRepeatVarCasexpr (MkCase ann pttn tm) = case (errorOnRepeatVarTerm tm) of
    Just error => Just error
    Nothing => case (errorOnRepeatVarPattern [] pttn) of
      Left error => Just error
      _ => Nothing

  errorOnRepeatVarCasexprs : List CaseExpression -> Maybe CompilerError
  errorOnRepeatVarCasexprs [] = Nothing
  errorOnRepeatVarCasexprs (x :: xs) = case (errorOnRepeatVarCasexprs xs) of
    Just error => Just error
    Nothing => errorOnRepeatVarCasexpr x

  -- for the RHS of a clause also:
  errorOnRepeatVarTerm : Tm -> Maybe CompilerError
  errorOnRepeatVarTerm (TmAbs ann pttn tm) = case (errorOnRepeatVarTerm tm) of
    Just error => Just error
    Nothing => case (errorOnRepeatVarPattern [] pttn) of
      Left error => Just error
      _ => Nothing
  errorOnRepeatVarTerm (TmApp ann tm1 tm2) = case (errorOnRepeatVarTerm tm1) of
    Just error => Just error
    Nothing => errorOnRepeatVarTerm tm2
  errorOnRepeatVarTerm (TmLet ann bindings tm) = case (errorOnRepeatVarTerm tm) of
    Just error => Just error
    Nothing => errorOnRepeatVarBindings bindings
  errorOnRepeatVarTerm (TmIf ann tm0 tm1 tm2) =
    case (errorOnRepeatVarTerm tm0) of
      Just error => Just error
      Nothing => case (errorOnRepeatVarTerm tm1) of
        Just error => Just error
        Nothing => errorOnRepeatVarTerm tm2
  errorOnRepeatVarTerm (TmCase ann tm casexprs) =
    case (errorOnRepeatVarTerm tm) of
      Just error => Just error
      Nothing => errorOnRepeatVarCasexprs casexprs
  errorOnRepeatVarTerm _ = Nothing

mutual
  ||| produces an error if a Decl has a repeat variable
  errorOnRepeatVarDecl : Decl -> Maybe CompilerError
  errorOnRepeatVarDecl (MkFunc ann arity typexpr (MkBind ann' funcid pttns tm)) = case errorOnRepeatVarListPattern [] pttns of
    Left error => Just error
    Right x => errorOnRepeatVarTerm tm
  errorOnRepeatVarDecl (MkFuncType _ _ _) = Nothing
  errorOnRepeatVarDecl (MkData _ _) = Nothing  -- pass through
  errorOnRepeatVarDecl (MkMutual ann []) = Nothing
  errorOnRepeatVarDecl (MkMutual ann (x :: xs)) = case errorOnRepeatVarDecl x of
    Just error => Just error
    Nothing => errorOnRepeatVarDecls xs
  errorOnRepeatVarDecl (MkUsing {}) = error "errorOnRepeatVarDecl(MkUsing)"

  errorOnRepeatVarDecls : Decls -> Maybe CompilerError
  errorOnRepeatVarDecls [] = Nothing
  errorOnRepeatVarDecls (x :: xs) = case errorOnRepeatVarDecl x of
    Nothing => errorOnRepeatVarDecls xs
    Just error => Just error

export
errorOnRepeatVarModule : Module -> Maybe CompilerError
errorOnRepeatVarModule (MkModule annotation name imports decls) = errorOnRepeatVarDecls decls
