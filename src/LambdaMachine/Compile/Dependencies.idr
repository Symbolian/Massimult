
module LambdaMachine.Compile.Dependencies

import LambdaBase.Prim

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables

import Data.List
import Data.List1
import Data.SortedSet
import Data.String

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Check
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id
import Lib.Other
%default covering

-- | Safely check if the first character of an unqualified identifier is uppercase.
--   If the identifier's string is empty, we return False (or handle it in another appropriate way).
isUnqualifiedUpper : Id -> Bool
isUnqualifiedUpper ident =
  case unpack (getUnqualified ident) of
    []      => False
    (c :: _) => isUpper c

-- False means this is a variable to be added to alreadyFound
localOrAlreadyFoundCheck : (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> Id -> Bool
localOrAlreadyFoundCheck localVars alreadyFound id =
       contains id localVars
    || contains id alreadyFound
    || id == MkId "Internal.Async.await" -- Builtin

-- finds Ids used in List Pattern or a Pattern mutually.
mutual
  -- the first List Id is updated localVars, the second is updated alreadyFound
  findRecursivelyPattern : (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (pttn : Pattern) -> (SortedSet Id, SortedSet Id)
  findRecursivelyPattern localVars alreadyFound (PatternConstr ann constrid pttns) =
    case (localOrAlreadyFoundCheck localVars alreadyFound constrid) of
      True => findRecursivelyPatterns localVars alreadyFound pttns
      False => findRecursivelyPatterns localVars (insert constrid alreadyFound) pttns
  findRecursivelyPattern localVars alreadyFound (PatternVar ann varid) = (insert varid localVars, alreadyFound)
  findRecursivelyPattern localVars alreadyFound (PatternTuple _ pttns) = findRecursivelyPatterns localVars alreadyFound pttns
  findRecursivelyPattern localVars alreadyFound (PatternArray _ pttns) = findRecursivelyPatterns localVars alreadyFound pttns

  -- the first List Id is updated localVars, the second is updated alreadyFound
  findRecursivelyPatterns : (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (pttns : List Pattern) -> (SortedSet Id, SortedSet Id)
  findRecursivelyPatterns localVars alreadyFound [] = (localVars, alreadyFound)
  findRecursivelyPatterns localVars alreadyFound (pttn :: pttns) =
    let (localVars', alreadyFound') = findRecursivelyPatterns localVars alreadyFound pttns
    in findRecursivelyPattern localVars' alreadyFound' pttn

mutual
  findRecursivelyCase : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (caseexpr : CaseExpression) -> SortedSet Id
  findRecursivelyCase prog localVars alreadyFound (MkCase ann pttn tm) =
    let (localVars', alreadyFound') = findRecursivelyPattern localVars alreadyFound pttn
    in findRecursivelyTerm prog localVars' alreadyFound' tm

  findRecursivelyCases : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (caseexprs : List CaseExpression) -> SortedSet Id
  findRecursivelyCases prog localVars alreadyFound [] = alreadyFound
  findRecursivelyCases prog localVars alreadyFound (x :: xs) =
    let alreadyFound' = findRecursivelyCases prog localVars alreadyFound xs
    in findRecursivelyCase prog localVars alreadyFound' x

  findRecursivelyTerm  : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (tm : Tm) -> SortedSet Id
  findRecursivelyTerm prog localVars alreadyFound (TmVar ann varid) =
    case (localOrAlreadyFoundCheck localVars alreadyFound varid) of
      True => alreadyFound
      False => findRecursively prog localVars alreadyFound varid      -- critical line: is NOT: "insert varid alreadyFound"
  findRecursivelyTerm prog localVars alreadyFound  (TmHole ann _) = alreadyFound
  findRecursivelyTerm prog localVars alreadyFound (TmAbs ann pttn tm) =
    let (localVars', alreadyFound') = findRecursivelyPattern localVars alreadyFound pttn
    in findRecursivelyTerm prog localVars' alreadyFound' tm
  findRecursivelyTerm prog localVars alreadyFound (TmApp ann tm1 tm2) =
    let alreadyFoundTm1 = findRecursivelyTerm prog localVars alreadyFound tm1
    in findRecursivelyTerm prog localVars alreadyFoundTm1 tm2
  findRecursivelyTerm prog localVars alreadyFound (TmTuple ann tuple) =
    findRecursivelyTuple prog localVars alreadyFound tuple
  findRecursivelyTerm prog localVars alreadyFound (TmArray ann array) =
    findRecursivelyArray prog localVars alreadyFound array
  findRecursivelyTerm prog localVars alreadyFound (TmLet ann bindings tm) =
    let (localVars', alreadyFound') = findRecursivelyBindings prog localVars alreadyFound bindings
    in findRecursivelyTerm prog localVars' alreadyFound' tm
  findRecursivelyTerm prog localVars alreadyFound (TmIf ann _ _ _) = alreadyFound -- shouldn't be present after Scott encoding
  findRecursivelyTerm prog localVars alreadyFound (TmConstr ann constrid _ _) =
    case (localOrAlreadyFoundCheck localVars alreadyFound constrid) of
      True => alreadyFound
      False => insert constrid alreadyFound    -- may not be required: Check.
  findRecursivelyTerm prog localVars alreadyFound (TmCase ann tm caseexprs) =
    let alreadyFoundTm = findRecursivelyTerm prog localVars alreadyFound tm
    in findRecursivelyCases prog localVars alreadyFoundTm caseexprs
  findRecursivelyTerm prog localVars alreadyFound (TmLiteral ann _ _) = alreadyFound
  findRecursivelyTerm prog localVars alreadyFound (TmPrim ann _) = alreadyFound
  findRecursivelyTerm prog localVars alreadyFound (TmSelect ann _) = alreadyFound
  findRecursivelyTerm prog localVars alreadyFound (TmPick ann _) = alreadyFound
  findRecursivelyTerm prog localVars alreadyFound (TmAmbiguous {}) = error "findRecursivelyTerm(TmAmbiguous): must not occur here"
  findRecursivelyTerm prog localVars alreadyFound (TmUsing {}) = error "findRecursivelyTerm(TmUsing): must not occur here"
  findRecursivelyTerm prog localVars alreadyFound (TmDo {}) = error "findRecursivelyTerm(TmDo): must not occur here"
  findRecursivelyTerm prog localVars alreadyFound (TmIdiom {}) = error "findRecursivelyTerm(TmIdiom): must not occur here"
  findRecursivelyTerm prog localVars alreadyFound (TmBang {}) = error "findRecursivelyTerm(TmBang): must not occur here"

  findRecursivelyTuple  : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (tpl : LMTuple) -> SortedSet Id
  findRecursivelyTuple prog localVars alreadyFound MkLMUnit = alreadyFound
  findRecursivelyTuple prog localVars alreadyFound (MkLMTuple tm tpl) =
    let alreadyFoundTm = findRecursivelyTerm prog localVars alreadyFound tm
    in findRecursivelyTuple prog localVars alreadyFoundTm tpl

  findRecursivelyArray  : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (tpl : LMArray) -> SortedSet Id
  findRecursivelyArray prog localVars alreadyFound MkLMEmpty = alreadyFound
  findRecursivelyArray prog localVars alreadyFound (MkLMArray tm array) =
    let alreadyFoundTm = findRecursivelyTerm prog localVars alreadyFound tm
    in findRecursivelyArray prog localVars alreadyFoundTm array

  findRecursivelyBindings : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (bindings : List Binding) -> (SortedSet Id, SortedSet Id)
  findRecursivelyBindings program localVars alreadyFound [] = (localVars, alreadyFound)
  findRecursivelyBindings program localVars alreadyFound (binding@(MkBind ann varid pttns tm) :: bindings') =
    let (localVars', alreadyFound') = findRecursivelyBindings program localVars alreadyFound bindings'
        localVars'' = insert varid localVars'
    in (localVars'', findRecursivelyBinding program localVars'' alreadyFound' binding)

  -- the calling function is responsible for allocating the varid of the binding to localVars or alreadyFound
  findRecursivelyBinding : Program -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (binding : Binding) -> SortedSet Id
  findRecursivelyBinding prog localVars alreadyFound (MkBind ann varid pttns tm) =
    let (localVars', alreadyFound') = findRecursivelyPatterns localVars alreadyFound pttns
    in (findRecursivelyTerm prog localVars' alreadyFound' tm)

  ||| Find all used functions.
  ||| @ program
  ||| @ alreadyFound accumulator for dependencies
  ||| @ id Identifier for which to collect dependencies
  findRecursively : (program: Program) -> (localVars : SortedSet Id) -> (alreadyFound : SortedSet Id) -> (id : Id) -> SortedSet Id
  findRecursively program localVars alreadyFound id =
    case getCompModule program of
      Nothing => assert_total $ idris_crash "impossible empty __Comp__ at findRecursively"
      Just compModule =>
        case (localOrAlreadyFoundCheck localVars alreadyFound id) of
          True => alreadyFound                          -- don't allow duplicates or it won't terminate due to recursion
          False =>
            if isUnqualifiedUpper id  -- constructors don't have external sub Ids
            then insert id alreadyFound
            else
              let bindings = findFuncInDecls id compModule.decls  -- finds all bindings associated with function id.
                  binding : Binding
                  binding = case bindings of
                   [] => assert_total $ idris_crash "impossible empty function (\{show id}) at findRecursively"
                   (b :: bs) => b
                  alreadyFound' = insert id alreadyFound
              in findRecursivelyBinding program localVars alreadyFound' binding

funcIdsIn : List Decl -> List Id
funcIdsIn [] = []
funcIdsIn (MkFunc _ _ _ (MkBind _ varid _ _) :: ds) = varid :: funcIdsIn ds
funcIdsIn (MkMutual _ inner :: ds) = funcIdsIn inner ++ funcIdsIn ds
funcIdsIn (_ :: ds) = funcIdsIn ds

||| Every function of the root modules: library modules loaded beside the program
||| (`libraryRoots`), kept whole for a pass that runs after this step.
rootIds : List Namespace -> List Decl -> List Id
rootIds [] _ = []
rootIds roots decls = filter inRoots (funcIdsIn decls)
  where
    inRoots : Id -> Bool
    inRoots id = let (quals, _) = splitQualified id
                 in any (\(MkNamespace nsl) => forget nsl == quals) roots

||| Find all used functions in a program starting from "main" and the root modules'
||| functions, and return its names
findUsed : List Namespace -> Program -> SortedSet Id
findUsed roots program =
    case getCompModule program of
      Just mod => foldl (findRecursively program empty) empty
                        (withQualifiers program.mainModuleName (MkId "main") :: rootIds roots mod.decls)
      Nothing => empty

mutual
  inConstr : SortedSet Id -> Constr -> Bool
  inConstr fids (MkConstr _ constrId _) = contains constrId fids

  -- Takes one Decl and decides what to do with it for purposes of filterIds
  filterDataDecl : SortedSet Id -> Ann -> DataDecl -> List Decl
  filterDataDecl fids ann (MkDataDecl ann' tconid params constrs) =
    [MkData ann (MkDataDecl ann' tconid params constrs) | any (inConstr fids) constrs]

  -- Takes one Decl and decides what to do with it for purposes of filterIds
  filterDecl : SortedSet Id -> Decl -> List Decl
  filterDecl fids f@(MkFunc _ _ _ (MkBind _ varid _ _)) = if contains varid fids then f :: [] else []
  filterDecl fids (MkFuncType {}) = []
  filterDecl fids (MkData ann dataDecl) = filterDataDecl fids ann dataDecl
  filterDecl fids (MkUsing {}) = error "filterDecl(MkUsing): Not supposed to be here"
  filterDecl fids (MkMutual ann decls) = MkMutual ann (filterIds fids decls) :: []

  -- Filters Decls according to whether Id was found, but also edits Mutuals accordingly
  filterIds : SortedSet Id -> List Decl -> List Decl
  filterIds fids decls = [x | decl <- decls, x <- filterDecl fids decl]

||| Remove all unused functions from a program; the functions of the root modules
||| count as used.
export
partial
removeUnusedInProg : List Namespace -> TypeEnv -> Program -> Program -> Either CompilerError Program
removeUnusedInProg roots te prog _ =
  case getCompModule prog of
    Nothing => Left (NotFound emptyAnn (MkId (show compModuleNamespace)))
    Just compModule =>
      -- a module without main loads as a library, but the walk from main has nowhere to start
      if null (findFuncInDecls (withQualifiers prog.mainModuleName (MkId "main")) compModule.decls)
        then Left MainMissing
        else
          let fids = Prelude.toList (findUsed roots prog)
              compDecls' = filterIds (fromList fids) compModule.decls
              compModule' = the Module $ {decls := compDecls'} compModule
          in pure $ {modules := compModule' :: filter (\m => m.name /= compModuleNamespace) prog.modules} prog
