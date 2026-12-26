module LambdaMachine.Compile.Recursion

import LambdaBase.Prim
import Lib.Names
import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.PatternMatching
import LambdaMachine.Compile.Patterns
import LambdaMachine.Compile.Selector
import LambdaMachine.Compile.Substitute
import Data.Fin
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.Stream
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types
import Lib.Extension.Data.List
import Lib.Id
import Lib.Other
import Lib.Pretty
import Text.PrettyPrint.Prettyprinter

%default covering

annOfDecl : Decl -> Ann
annOfDecl (MkFunc a _ _ _) = a
annOfDecl (MkFuncType a _ _) = a
annOfDecl (MkData a _) = a
annOfDecl (MkMutual a _) = a
annOfDecl (MkUsing a _ _) = a

varidOfDecl : Decl -> VarId
varidOfDecl (MkFunc _ _ _ (MkBind _ varid _ _)) = varid
varidOfDecl (MkFuncType _ varid _) = varid
varidOfDecl (MkData _ _) = error "MkData in varidOfDecl"
varidOfDecl (MkMutual _ _) = error "MkMutual in varidOfDecl"
varidOfDecl (MkUsing {}) = error "MkUsing in varidOfDecl"

termOfDecl : Decl -> Tm
termOfDecl (MkFunc _ _ _ (MkBind _ _ _ tm)) = tm
termOfDecl (MkFuncType {}) = error "MkFuncType in termOfDecl"
termOfDecl (MkData _ _) = error "MkData in termOfDecl"
termOfDecl (MkMutual _ _) = error "MkMutual in termOfDecl"
termOfDecl (MkUsing {}) = error "MkUsing in termOfDecl"

-- introduce fresh variable stream
addFreshVariables01 : TypeEnv -> Either CompilerError Environment
addFreshVariables01 tenv = Right (MkEnv tenv mvarIds01)

mutual
  isRecursiveTm : VarId -> Tm -> Lazy Bool
  isRecursiveTm varId (TmLiteral _ _ _) = False
  isRecursiveTm varId (TmPrim _ _) = False
  isRecursiveTm varId (TmVar _ varId2) = varId == varId2
  isRecursiveTm varId (TmHole _ holeId) = False
  isRecursiveTm varId (TmAbs _ (PatternVar _ varId2) tm) =
      if varId == varId2
        then False
        else isRecursiveTm varId tm
  isRecursiveTm varId (TmAbs _ (PatternConstr _ _ patterns) tm) =
      if elem varId (concatMap allPatternVars patterns)
        then False
        else isRecursiveTm varId tm
  isRecursiveTm varId (TmAbs _ p@(PatternTuple _ _) tm) =
      if elem varId (allPatternVars p)
        then False
        else isRecursiveTm varId tm
  isRecursiveTm varId (TmAbs _ p@(PatternArray _ _) tm) =
      if elem varId (allPatternVars p)
        then False
        else isRecursiveTm varId tm
  isRecursiveTm varId (TmApp _ tml tmr) =
      isRecursiveTm varId tml || isRecursiveTm varId tmr
  isRecursiveTm varId (TmTuple _ tuple) =
      isRecursiveTuple varId tuple
  isRecursiveTm varId (TmArray _ array) =
      isRecursiveArray varId array
 --     or (map (isRecursiveTm varId) tms)
  isRecursiveTm varId (TmLet _ bindings tm) =
        or (map (isRecursiveBinding varId) bindings) || isRecursiveTm varId tm
  isRecursiveTm varId t@(TmIf _ tmc tmp tmn) =
      isRecursiveTm varId tmc
      || isRecursiveTm varId tmp
      || isRecursiveTm varId tmn
  isRecursiveTm varId t@(TmConstr _ constrId _ _) = False
  isRecursiveTm varId (TmSelect _ n) = False
  isRecursiveTm varId (TmPick _ n) = False
  isRecursiveTm varId (TmAmbiguous {}) = False
  isRecursiveTm varId (TmUsing {}) = error "TmUsing: Not supposed to be here"
  isRecursiveTm varId (TmDo {}) = error "TmDo: Not supposed to be here"
  isRecursiveTm varId (TmIdiom {}) = error "TmIdiom: Not supposed to be here"
  isRecursiveTm varId (TmBang {}) = error "TmBang: Not supposed to be here"
  isRecursiveTm varId t@(TmCase _ tm caseExpressions) =
    or (map (isRecursiveCase varId) caseExpressions) || isRecursiveTm varId tm

  isRecursiveTuple : VarId -> LMTuple -> Lazy Bool
  isRecursiveTuple varId MkLMUnit = False
  isRecursiveTuple varId (MkLMTuple tm rest) = isRecursiveTm varId tm || isRecursiveTuple varId rest

  isRecursiveArray : VarId -> LMArray -> Lazy Bool
  isRecursiveArray varId MkLMEmpty = False
  isRecursiveArray varId (MkLMArray tm rest) = isRecursiveTm varId tm || isRecursiveArray varId rest

  isRecursiveCase : VarId -> CaseExpression -> Lazy Bool
  isRecursiveCase varId (MkCase _ (PatternConstr ann2 constrId patterns) tm) = assert_total $
    if elem varId (concatMap allPatternVars patterns)
      then False
      else isRecursiveTm varId tm
  isRecursiveCase varId (MkCase _ (PatternVar ann2 varId2) tm) = assert_total $
    if varId == varId2
      then False
      else isRecursiveTm varId tm
  isRecursiveCase varId (MkCase _ p@(PatternTuple _ _) tm) = assert_total $
    if elem varId (allPatternVars p)
      then False
      else isRecursiveTm varId tm
  isRecursiveCase varId (MkCase _ p@(PatternArray _ _) tm) = assert_total $
    if elem varId (allPatternVars p)
      then False
      else isRecursiveTm varId tm

  isRecursiveBinding : VarId -> Binding -> Lazy Bool
  isRecursiveBinding varId (MkBind _ varId2 patterns tm) = assert_total $
    if varId == varId2
      then False
      else if elem varId (concatMap allPatternVars patterns)
              then False
              else isRecursiveTm varId tm

mutual
  adoptRecursiveCallTm : List VarId -> Tm -> Tm
  adoptRecursiveCallTm varIds t@(TmLiteral _ _ _) = t
  adoptRecursiveCallTm varIds t@(TmPrim _ _) = t
  adoptRecursiveCallTm varIds t@(TmSelect _ _) = t
  adoptRecursiveCallTm varIds t@(TmPick _ _) = t
  adoptRecursiveCallTm varIds t@(TmAmbiguous {}) = t
  adoptRecursiveCallTm varIds (TmUsing {}) = error "TmUsing not supposed to be here"
  adoptRecursiveCallTm varIds (TmDo {}) = error "TmDo not supposed to be here"
  adoptRecursiveCallTm varIds (TmIdiom {}) = error "TmIdiom not supposed to be here"
  adoptRecursiveCallTm varIds (TmBang {}) = error "TmBang not supposed to be here"
  adoptRecursiveCallTm varIds t@(TmVar ann varId) =
    if elem varId varIds
      then (TmApp emptyAnn t t)
      else t
  adoptRecursiveCallTm varIds t@(TmHole _ _) = t
  adoptRecursiveCallTm varIds t@(TmAbs ann (PatternVar ann2 varId) tm) =
      let varIds' = delete varId varIds
          tm' = adoptRecursiveCallTm varIds' tm
      in TmAbs ann (PatternVar ann2 varId) tm'
  adoptRecursiveCallTm varIds (TmAbs ann (PatternConstr ann2 constrId patterns) tm) =
      let varIds' = varIds \\ concatMap allPatternVars patterns
          tm' = adoptRecursiveCallTm varIds' tm
      in (TmAbs ann (PatternConstr ann2 constrId patterns) tm')
  adoptRecursiveCallTm varIds (TmAbs ann p@(PatternTuple _ _) tm) =
      let varIds' = varIds \\ allPatternVars p
          tm' = adoptRecursiveCallTm varIds' tm
      in TmAbs ann p tm'
  adoptRecursiveCallTm varIds (TmAbs ann p@(PatternArray _ _) tm) =
      let varIds' = varIds \\ allPatternVars p
          tm' = adoptRecursiveCallTm varIds' tm
      in TmAbs ann p tm'
  adoptRecursiveCallTm varIds (TmApp ann tml tmr) =
      let tml' = adoptRecursiveCallTm varIds tml
          tmr' = adoptRecursiveCallTm varIds tmr
      in (TmApp ann tml' tmr')
  adoptRecursiveCallTm varIds (TmTuple ann tuple) =
      let tuple' = adoptRecursiveCallTuple varIds tuple
      in (TmTuple ann tuple')
  adoptRecursiveCallTm varIds t@(TmArray ann array) =
      let arr' = adoptRecursiveCallArray varIds array   --map (adoptRecursiveCallTm varIds) tms
      in TmArray ann arr'
  adoptRecursiveCallTm varIds (TmIf ann tmc tmp tmn) =
      let tmc' = adoptRecursiveCallTm varIds tmc
          tmp' = adoptRecursiveCallTm varIds tmp
          tmn' = adoptRecursiveCallTm varIds tmn
      in TmIf ann tmc' tmp' tmn'
  adoptRecursiveCallTm varIds t@(TmConstr _ _ _ _) = t
  adoptRecursiveCallTm varIds (TmCase ann tm caseExpressions) =
      let tm' = adoptRecursiveCallTm varIds tm
          caseExpressions' = map (adoptRecursiveCallCase varIds) caseExpressions
      in TmCase ann tm' caseExpressions'

  adoptRecursiveCallTm varIds (TmLet ann bindings tm) =
      let (varIds', bindings') = foldl adoptRecursiveCallBinding (varIds,[]) bindings
          tm' =  adoptRecursiveCallTm varIds' tm
      in TmLet ann (reverse bindings') tm'

  adoptRecursiveCallTuple : List VarId -> LMTuple -> LMTuple
  adoptRecursiveCallTuple varIds MkLMUnit = MkLMUnit
  adoptRecursiveCallTuple varIds (MkLMTuple tm rest) =
      MkLMTuple (adoptRecursiveCallTm varIds tm) (adoptRecursiveCallTuple varIds rest)

  adoptRecursiveCallArray : List VarId -> LMArray -> LMArray
  adoptRecursiveCallArray varIds MkLMEmpty = MkLMEmpty
  adoptRecursiveCallArray varIds (MkLMArray tm rest) =
      MkLMArray (adoptRecursiveCallTm varIds tm) (adoptRecursiveCallArray varIds rest)

  adoptRecursiveCallCase : List VarId -> CaseExpression -> CaseExpression
  adoptRecursiveCallCase varIds (MkCase ann (PatternConstr ann2 constrId patterns) tm) = assert_total $
    let varIds' = varIds \\ concatMap allPatternVars patterns
        tm' = adoptRecursiveCallTm varIds' tm
    in  (MkCase ann (PatternConstr ann2 constrId patterns) tm')
  adoptRecursiveCallCase varIds (MkCase ann (PatternVar ann2 varId) tm) = assert_total $
    let varIds' = delete varId varIds
        tm' = adoptRecursiveCallTm varIds' tm
    in  MkCase ann (PatternVar ann2 varId) tm'
  adoptRecursiveCallCase varIds (MkCase ann p@(PatternTuple _ _) tm) = assert_total $
    let varIds' = varIds \\ allPatternVars p
        tm' = adoptRecursiveCallTm varIds' tm
    in MkCase ann p tm'
  adoptRecursiveCallCase varIds (MkCase ann p@(PatternArray _ _) tm) = assert_total $
    let varIds' = varIds \\ allPatternVars p
        tm' = adoptRecursiveCallTm varIds' tm
    in MkCase ann p tm'

  adoptRecursiveCallBinding : (List VarId, List Binding) -> Binding -> (List VarId, List Binding)
  adoptRecursiveCallBinding (varIds,acc) b@(MkBind ann varId patterns tm) = assert_total $
    let varIds' = delete varId varIds
        varIds'' = varIds' \\ concatMap allPatternVars patterns
        tm' = adoptRecursiveCallTm varIds'' tm
    in (varIds', MkBind ann varId patterns tm' :: acc)

isRecursive : Binding -> Maybe VarId
isRecursive (MkBind _ varId patterns tm) =
  if isRecursiveTm varId tm
        then Just varId
        else Nothing

wrapRecursive : List VarId -> Binding -> Binding
wrapRecursive ids b@(MkBind ann2 varId@(MkId vid) patterns tm) =
  if elem varId ids
      then
        let newId = MkId (vid ++ "'")
            tm' = substitute varId (TmApp emptyAnn (TmVar emptyAnn newId) (TmVar emptyAnn newId)) tm
            tm'' = TmAbs emptyAnn (PatternVar emptyAnn newId) tm'
        in MkBind ann2 varId patterns tm''
      else b

adoptRecursiveCall : List VarId -> Binding -> Binding
adoptRecursiveCall varIds (MkBind ann varId patterns tm) =
    let varIds' = delete varId varIds
        varIds'' = varIds' \\ concatMap allPatternVars patterns
        tm' = adoptRecursiveCallTm varIds'' tm
    in MkBind ann varId patterns tm'

removeRecursionModule : TypeEnv -> Module -> Either CompilerError Module
removeRecursionModule tenv (MkModule ann name imports decls) =
    let decls' = recursiveFunc decls
    in  Right (MkModule ann name imports decls')
  where
        isRecursiveD : Decl -> Maybe VarId
        isRecursiveD (MkFuncType _ _ _) = Nothing
        isRecursiveD (MkData _ _) = Nothing
        isRecursiveD (MkFunc _ _ _ b) = isRecursive b
        isRecursiveD (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionModule"
        isRecursiveD (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionModule"
        wrapRecursiveD : List VarId -> Decl -> Decl
        wrapRecursiveD ids ft@(MkFuncType _ _ _) = ft
        wrapRecursiveD ids d@(MkData _ _) = d
        wrapRecursiveD ids f@(MkFunc ann arity mbType b) =
          let b' = wrapRecursive ids b
          in MkFunc ann arity mbType b'
        wrapRecursiveD ids (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionModule"
        wrapRecursiveD ids (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionModule"
        adoptRecursiveCallD : List VarId -> Decl -> Decl
        adoptRecursiveCallD ids ft@(MkFuncType _ _ _) = ft
        adoptRecursiveCallD ids d@(MkData _ _) = d
        adoptRecursiveCallD ids (MkFunc ann arity mbType b) =
          let b' = adoptRecursiveCall ids b
          in MkFunc ann arity mbType b'
        adoptRecursiveCallD ids (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionModule"
        adoptRecursiveCallD ids (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionModule"
        recursiveFunc : List Decl -> List Decl
        recursiveFunc decls =
          let recursiveFunctionIds = mapMaybe isRecursiveD decls
              d' = map (wrapRecursiveD recursiveFunctionIds) decls
          in map (adoptRecursiveCallD recursiveFunctionIds) d'

||| Removes the recursion without Y combinator
export
removeRecursionTop : TypeEnv -> Program -> Either CompilerError Program
removeRecursionTop tenv (MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                            then removeRecursionModule tenv mod
                            else pure mod) modules
    pure $ MkProgram ann mainModuleName modules'

mutual
  removeRecursionLetTm : Tm -> Tm
  removeRecursionLetTm t@(TmLiteral _ _ _) = t
  removeRecursionLetTm t@(TmPrim _ _) = t
  removeRecursionLetTm t@(TmSelect _ _) = t
  removeRecursionLetTm t@(TmPick _ _) = t
  removeRecursionLetTm t@(TmAmbiguous {}) = t
  removeRecursionLetTm (TmUsing {}) = error "TmUsing: Not supposed to be here"
  removeRecursionLetTm (TmDo {}) = error "TmDo: Not supposed to be here"
  removeRecursionLetTm (TmIdiom {}) = error "TmIdiom: Not supposed to be here"
  removeRecursionLetTm (TmBang {}) = error "TmBang: Not supposed to be here"
  removeRecursionLetTm t@(TmVar ann varId) = t
  removeRecursionLetTm t@(TmHole ann holeId) = t
  removeRecursionLetTm t@(TmAbs ann (PatternVar ann2 varId) tm) =
      let tm' = removeRecursionLetTm tm
      in TmAbs ann (PatternVar ann2 varId) tm'
  removeRecursionLetTm (TmAbs ann (PatternConstr ann2 constrId patterns) tm) =
      let tm' = removeRecursionLetTm tm
      in (TmAbs ann (PatternConstr ann2 constrId patterns) tm')
  removeRecursionLetTm (TmAbs ann p@(PatternTuple _ _) tm) =
      TmAbs ann p (removeRecursionLetTm tm)
  removeRecursionLetTm (TmAbs ann p@(PatternArray _ _) tm) =
      TmAbs ann p (removeRecursionLetTm tm)
  removeRecursionLetTm (TmApp ann tml tmr) =
      let tml' = removeRecursionLetTm tml
          tmr' = removeRecursionLetTm tmr
      in (TmApp ann tml' tmr')
  removeRecursionLetTm (TmTuple ann tuple) =
      let tuple' = removeRecursionLetTuple tuple
      in (TmTuple ann tuple')
  removeRecursionLetTm (TmArray ann array) =
      let array' = removeRecursionLetArray array
      in (TmArray ann array')
   --   let tms' = map removeRecursionLetTm tms
   --   in TmArray ann tms'
  removeRecursionLetTm (TmIf ann tmc tmp tmn) =
      let tmc' = removeRecursionLetTm tmc
          tmp' = removeRecursionLetTm tmp
          tmn' = removeRecursionLetTm tmn
      in TmIf ann tmc' tmp' tmn'
  removeRecursionLetTm t@(TmConstr _ _ _ _) = t
  removeRecursionLetTm (TmCase ann tm caseExpressions) =
      let tm' = removeRecursionLetTm tm
          caseExpressions' = map removeRecursionLetCase caseExpressions
      in TmCase ann tm' caseExpressions'
  removeRecursionLetTm (TmLet ann bindings tm) =
      let bindings' = map removeRecursionLetBinding bindings
          recursiveFunctionIds = mapMaybe isRecursive bindings
          bindings'' = map (wrapRecursive recursiveFunctionIds) bindings'
          bindings''' = map (adoptRecursiveCall recursiveFunctionIds) bindings''
          tm' = adoptRecursiveCallTm recursiveFunctionIds tm
      in (TmLet ann bindings''' tm')

  removeRecursionLetTuple : LMTuple -> LMTuple
  removeRecursionLetTuple MkLMUnit = MkLMUnit
  removeRecursionLetTuple (MkLMTuple tm rest) =
      MkLMTuple (removeRecursionLetTm tm) (removeRecursionLetTuple rest)

  removeRecursionLetArray : LMArray -> LMArray
  removeRecursionLetArray MkLMEmpty = MkLMEmpty
  removeRecursionLetArray (MkLMArray tm rest) =
      MkLMArray (removeRecursionLetTm tm) (removeRecursionLetArray rest)

  removeRecursionLetCase : CaseExpression -> CaseExpression
  removeRecursionLetCase (MkCase ann (PatternConstr ann2 constrId patterns) tm) = assert_total $
      let tm' = removeRecursionLetTm tm
      in  (MkCase ann (PatternConstr ann2 constrId patterns) tm')
  removeRecursionLetCase (MkCase ann (PatternVar ann2 varId) tm) = assert_total $
      let tm' = removeRecursionLetTm tm
      in  MkCase ann (PatternVar ann2 varId) tm'
  removeRecursionLetCase (MkCase ann p@(PatternTuple _ _) tm) = assert_total $
      MkCase ann p (removeRecursionLetTm tm)
  removeRecursionLetCase (MkCase ann p@(PatternArray _ _) tm) = assert_total $
      MkCase ann p (removeRecursionLetTm tm)

  removeRecursionLetBinding : Binding -> Binding
  removeRecursionLetBinding (MkBind ann2 varId patterns tm) = assert_total $
      let tm' = removeRecursionLetTm tm
      in  MkBind ann2 varId patterns tm'

removeRecursionLetModule : TypeEnv -> Module -> Either CompilerError Module
removeRecursionLetModule tenv (MkModule ann name imports decls) =
    let decls' = map removeRecursionLetDecl decls
    in Right (MkModule ann name imports decls')
  where
    removeRecursionLetDecl : Decl -> Decl
    removeRecursionLetDecl ft@(MkFuncType _ _ _) = ft
    removeRecursionLetDecl d@(MkData _ _) = d
    removeRecursionLetDecl (MkFunc ann arity mbType (MkBind ann2 varId patterns tm)) =
        let tm' = removeRecursionLetTm tm
        in (MkFunc ann arity mbType (MkBind ann2 varId patterns tm'))
    removeRecursionLetDecl d@(MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionLetModule"
    removeRecursionLetDecl d@(MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionLetModule"

removeRecursionLet : TypeEnv -> Program -> Either CompilerError Program
removeRecursionLet tenv (MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                            then removeRecursionLetModule tenv mod
                            else pure mod) modules
    pure (MkProgram ann mainModuleName modules')

------------------------------------------------------------------------------
-- == For Y combinator
------------------------------------------------------------------------------

wrapWithY : List VarId -> Int -> Binding -> Binding
wrapWithY ids arity b@(MkBind ann2 varId@(MkId vid) patterns tm) =
  if elem varId ids
      then
        let newId = MkId vid
            tm' = TmApp emptyAnn
                    (TmPrim emptyAnn (MkPrimY arity))
                    (TmAbs emptyAnn (PatternVar emptyAnn newId) tm)
        in MkBind ann2 varId patterns tm'
      else b

removeRecursionTopYModule : TypeEnv -> Module -> Either CompilerError Module
removeRecursionTopYModule tenv (MkModule ann name imports decls) =
    let recursiveFunctionIds = mapMaybe isRecursiveD decls
        decls' = map (wrapRecursiveD recursiveFunctionIds) decls
    in Right (MkModule ann name imports decls')
  where
    isRecursiveD : Decl -> Maybe VarId
    isRecursiveD (MkFuncType _ _ _) = Nothing
    isRecursiveD (MkData _ _) = Nothing
    isRecursiveD (MkFunc _ _ _ b) = isRecursive b
    isRecursiveD (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionTopYModule"
    isRecursiveD (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionTopYModule"

    wrapRecursiveD : List VarId -> Decl -> Decl
    wrapRecursiveD ids ft@(MkFuncType _ _ _) = ft
    wrapRecursiveD ids d@(MkData _ _) = d
    wrapRecursiveD ids f@(MkFunc ann arity mbType b@(MkBind _ fid _ _)) =
      {- let arity = case lookup fid tenv.schemes of
                    Nothing            => 1 + 1 -- essential case for Mutual 'If's (previously impossible)
                    Just (Forall _ ty) => typeArity ty + 1 -}
      let arity' : Nat
          arity' = case arity of
                     Nothing => if ((stripNamespace (show fid)) == "main") then 0 else assert_total $ idris_crash "wrapRecursiveD : Nothing for arity"
                     Just n => n + 1
          b' = wrapWithY ids (cast arity') b
      in MkFunc ann (Just arity') mbType b'
    wrapRecursiveD ids (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionTopYModule"
    wrapRecursiveD ids (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionTopYModule"

removeRecursionTopY : TypeEnv -> Program -> Either CompilerError Program
removeRecursionTopY tenv (MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                            then removeRecursionTopYModule tenv mod
                            else pure mod) modules
    pure (MkProgram ann mainModuleName modules')

------------------------------------------------------------------------

countLeadingLambdas : Tm -> Nat
countLeadingLambdas (TmAbs _ _ tm) = S (countLeadingLambdas tm)
countLeadingLambdas _ = Z

mutual
  removeRecursionLetTmY : Tm -> Tm
    --should be removed at this stage
  removeRecursionLetTmY t@(TmLiteral _ _ _) = t
  removeRecursionLetTmY t@(TmPrim _ _) = t
  removeRecursionLetTmY t@(TmSelect _ _) = t
  removeRecursionLetTmY t@(TmPick _ _) = t
  removeRecursionLetTmY t@(TmAmbiguous {}) = t
  removeRecursionLetTmY (TmUsing {}) = error "TmUsing: Not supposed to be here"
  removeRecursionLetTmY (TmDo {}) = error "TmDo: Not supposed to be here"
  removeRecursionLetTmY (TmIdiom {}) = error "TmIdiom: Not supposed to be here"
  removeRecursionLetTmY (TmBang {}) = error "TmBang: Not supposed to be here"
  removeRecursionLetTmY t@(TmVar ann varId) = t
  removeRecursionLetTmY t@(TmHole ann holeId) = t
  removeRecursionLetTmY t@(TmAbs ann (PatternVar ann2 varId) tm) =
      let tm' = removeRecursionLetTmY tm
      in TmAbs ann (PatternVar ann2 varId) tm'
  removeRecursionLetTmY (TmAbs ann (PatternConstr ann2 constrId patterns) tm) =
      let tm' = removeRecursionLetTmY tm
      in (TmAbs ann (PatternConstr ann2 constrId patterns) tm')
  removeRecursionLetTmY (TmAbs ann p@(PatternTuple _ _) tm) =
      TmAbs ann p (removeRecursionLetTmY tm)
  removeRecursionLetTmY (TmAbs ann p@(PatternArray _ _) tm) =
      TmAbs ann p (removeRecursionLetTmY tm)
  removeRecursionLetTmY (TmApp ann tml tmr) =
      let tml' = removeRecursionLetTmY tml
          tmr' = removeRecursionLetTmY tmr
      in (TmApp ann tml' tmr')
  removeRecursionLetTmY (TmTuple ann tuple) =
      TmTuple ann (removeRecursionLetTupleY tuple)
  removeRecursionLetTmY (TmArray ann array) =
      TmArray ann (removeRecursionLetArrayY array)
    --  let tms' = map removeRecursionLetTmY tms
    --  in TmArray ann tms'
  removeRecursionLetTmY (TmIf ann tmc tmp tmn) =
      let tmc' = removeRecursionLetTmY tmc
          tmp' = removeRecursionLetTmY tmp
          tmn' = removeRecursionLetTmY tmn
      in TmIf ann tmc' tmp' tmn'
  removeRecursionLetTmY t@(TmConstr _ _ _ _) = t
  removeRecursionLetTmY (TmCase ann tm caseExpressions) =
      let tm' = removeRecursionLetTmY tm
          caseExpressions' = map removeRecursionLetCaseY caseExpressions
      in TmCase ann tm' caseExpressions'
  removeRecursionLetTmY (TmLet ann bindings tm) =
      let bindings' = map removeRecursionLetBindingY bindings
          recursiveFunctions = mapMaybe isRecursive bindings
          wrapB : Binding -> Binding
          wrapB b@(MkBind _ _ _ rhs) =
            wrapWithY recursiveFunctions (cast (S (countLeadingLambdas rhs))) b
          bindings'' = map wrapB bindings'
          tm' = removeRecursionLetTmY tm
      in TmLet ann bindings'' tm'

  removeRecursionLetTupleY : LMTuple -> LMTuple
  removeRecursionLetTupleY MkLMUnit = MkLMUnit
  removeRecursionLetTupleY (MkLMTuple tm rest) =
    MkLMTuple (removeRecursionLetTmY tm) (removeRecursionLetTupleY rest)

  removeRecursionLetArrayY : LMArray -> LMArray
  removeRecursionLetArrayY MkLMEmpty = MkLMEmpty
  removeRecursionLetArrayY (MkLMArray tm rest) =
    MkLMArray (removeRecursionLetTmY tm) (removeRecursionLetArrayY rest)

  removeRecursionLetCaseY : CaseExpression -> CaseExpression
  removeRecursionLetCaseY (MkCase ann (PatternConstr ann2 constrId patterns) tm) = assert_total $
    let tm' = removeRecursionLetTmY tm
    in  (MkCase ann (PatternConstr ann2 constrId patterns) tm')
  removeRecursionLetCaseY (MkCase ann (PatternVar ann2 varId) tm) = assert_total $
    let tm' = removeRecursionLetTmY tm
    in  MkCase ann (PatternVar ann2 varId) tm'
  removeRecursionLetCaseY (MkCase ann p@(PatternTuple _ _) tm) = assert_total $
    MkCase ann p (removeRecursionLetTmY tm)
  removeRecursionLetCaseY (MkCase ann p@(PatternArray _ _) tm) = assert_total $
    MkCase ann p (removeRecursionLetTmY tm)

  removeRecursionLetBindingY : Binding -> Binding
  removeRecursionLetBindingY (MkBind ann2 varId patterns tm) = assert_total $
    let tm' = removeRecursionLetTmY tm
    in  MkBind ann2 varId patterns tm'

removeRecursionLetYModule : TypeEnv -> Module -> Either CompilerError Module
removeRecursionLetYModule tenv (MkModule ann name imports decls) =
    let decls' = map removeRecursionLetDecl decls
    in Right (MkModule ann name imports decls')
  where
    removeRecursionLetDecl : Decl -> Decl
    removeRecursionLetDecl ft@(MkFuncType _ _ _) = ft
    removeRecursionLetDecl d@(MkData _ _) = d
    removeRecursionLetDecl (MkFunc ann arity mbType (MkBind ann2 varId patterns tm)) =
        let tm' = removeRecursionLetTmY tm
        in (MkFunc ann arity mbType (MkBind ann2 varId patterns tm'))
    removeRecursionLetDecl (MkMutual _ _) = assert_total $ idris_crash "There should be no Mutuals during removeRecursionLetYModule"
    removeRecursionLetDecl (MkUsing _ _ _) = assert_total $ idris_crash "There should be no Using during removeRecursionLetYModule"

removeRecursionLetY : TypeEnv -> Program -> Either CompilerError Program
removeRecursionLetY tenv (MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                            then removeRecursionLetYModule tenv mod
                            else pure mod) modules
    pure (MkProgram ann mainModuleName modules')

varidMkFunc : Decl -> VarId
varidMkFunc (MkFuncType _ _ _) = assert_total $ idris_crash "MkFuncType inside mutual at varidMkFunc"
varidMkFunc (MkFunc _ arity mbty (MkBind _ varid pttns tm)) = varid
varidMkFunc (MkData _ _) = assert_total $ idris_crash "MkData inside mutual at varidMkFunc"
varidMkFunc (MkMutual _ _) = assert_total $ idris_crash "MkMutual inside mutual at varidMkFunc"
varidMkFunc (MkUsing _ _ _) = assert_total $ idris_crash "MkUsing inside mutual at varidMkFunc"

mutual
  substituteCase : List VarId -> List Tm -> CaseExpression -> CaseExpression
  substituteCase varids tms (MkCase ann pttn tm) = MkCase ann pttn (substituteTerms varids tms tm)

  substituteCases : List VarId -> List Tm -> List CaseExpression -> List CaseExpression
  substituteCases varids tms [] = []
  substituteCases varids tms (x :: xs) = (substituteCase varids tms x) :: substituteCases varids tms xs

  -- For inside Let statements we need to substitute into a single Binding
  substituteTermsBinding : List VarId -> List Tm -> Binding -> Binding
  substituteTermsBinding varids tms (MkBind ann varid pttns tm) = MkBind ann varid pttns (substituteTerms varids tms tm)

  -- For inside Let statements we need to substitute into Bindings
  substituteTermsBindings : List VarId -> List Tm -> List Binding -> List Binding
  substituteTermsBindings varids tms [] = []
  substituteTermsBindings varids tms (x :: xs) = (substituteTermsBinding varids tms x) :: (substituteTermsBindings varids tms xs)

  -- Substitutes 'n' Terms into 'n' TmVar, in a Term:
  substituteTerms : List VarId -> List Tm -> Tm -> Tm
  substituteTerms [] tms (TmVar ann varid) = (TmVar ann varid) -- no substitution
  substituteTerms (varid' :: varids) [] (TmVar ann varid) = assert_total $ idris_crash "no terms to subst in substituteTerms"
  substituteTerms (varid' :: varids) (x :: xs) (TmVar ann varid) =
    case (varid' == varid) of
      True => x
      False => substituteTerms varids xs (TmVar ann varid)
  substituteTerms varids tms (TmAbs ann pttn tm) = TmAbs ann pttn (substituteTerms varids tms tm) -- pttn should contain none of the relevant varids
  substituteTerms varids tms (TmApp ann tml tmr) = TmApp ann (substituteTerms varids tms tml) (substituteTerms varids tms tmr)
  substituteTerms varids tms (TmLet ann bindings tm) = TmLet ann (substituteTermsBindings varids tms bindings) (substituteTerms varids tms tm)
  substituteTerms varids tms (TmIf ann tm tm1 tm2) = TmIf ann (substituteTerms varids tms tm) (substituteTerms varids tms tm1) (substituteTerms varids tms tm2)
  substituteTerms varids tms (TmCase ann tm casexprs) = TmCase ann (substituteTerms varids tms tm) (substituteCases varids tms casexprs)
  substituteTerms varids tms other = other  -- these contain no TmVar to substitute

-- Substitutes 'n' Terms into 'n' TmVar simultaneously, in a Decl:
covering
substituteTermsDecl : List VarId -> List Tm -> Decl -> Decl
substituteTermsDecl varids tms (MkFunc ann arity mbty (MkBind ann' varid pttns tm)) =
  MkFunc ann arity mbty (MkBind ann' varid pttns (substituteTerms varids tms tm))
substituteTermsDecl varids tms ft@(MkFuncType _ _ _) = ft
substituteTermsDecl varids tms (MkData ann ddecl) = (MkData ann ddecl)
substituteTermsDecl varids tms (MkMutual ann decls) =
  MkMutual ann (map (\d => substituteTermsDecl varids tms d) decls)
substituteTermsDecl varids tms (MkUsing {}) = error "substituteTermsDecl(MkUsing)"

-- ...and into a Decls
covering
substituteTermsDecls : List VarId -> List Tm -> Decls -> Decls
substituteTermsDecls varids tms [] = []
substituteTermsDecls varids tms (x :: xs) =
  (substituteTermsDecl varids tms x) :: (substituteTermsDecls varids tms xs)

-- Checks the arities are all the same:
arityMutualCheck : Nat -> Decls -> Nat
arityMutualCheck arity [] = arity
arityMutualCheck arity ((MkFunc x Nothing y z) :: xs) = assert_total $ idris_crash "arityMutualCheck: Nothing present"
arityMutualCheck arity ((MkFunc x (Just w) y z) :: xs) = case (arity == w) of
  True => arityMutualCheck arity xs
  False => assert_total $ idris_crash "arityMutualCheck: different arities present"
arityMutualCheck arity (MkFuncType {} :: xs) = assert_total $ idris_crash "arityMutualCheck: MkFuncType present"
arityMutualCheck arity (MkData x y :: xs) = assert_total $ idris_crash "arityMutualCheck: MkData present"
arityMutualCheck arity (MkMutual x ys :: xs) = assert_total $ idris_crash "arityMutualCheck: sub Mutual present"
arityMutualCheck arity (MkUsing {} :: xs) = assert_total $ idris_crash "arityMutualCheck: sub Using present"

-- Returns the common arity of all the Decl in a Decls, or crashes
-- if the arities are different or there is a Nothing arity present,
-- or if there is a sub-Mutual or MkData present.
arityMutual : Decls -> Maybe Nat
arityMutual [] = assert_total $ idris_crash "arityMutual: no Decl present"
arityMutual (MkFunc x Nothing y z :: xs) = assert_total $ idris_crash "arityMutual: Nothing present"
arityMutual (MkFunc x (Just arity) y z :: xs) = Just (arityMutualCheck arity xs)
arityMutual (MkFuncType {} :: xs) = assert_total $ idris_crash "arityMutual: MkFuncType present"
arityMutual (MkData x y :: xs) = assert_total $ idris_crash "arityMutual: MkData present"
arityMutual (MkMutual x ys :: xs) = assert_total $ idris_crash "arityMutual: sub Mutual present"
arityMutual (MkUsing {} :: xs) = assert_total $ idris_crash "arityMutual: sub Using present"

covering
combineMkFuncs : Environment -> Decls -> (Environment, Decl, List Tm)
combineMkFuncs environment [] = assert_total $ idris_crash "empty Decls in combineMkFunc"
combineMkFuncs environment (x :: xs) =
  let newfuncvarid = unsafeHead (take 1 environment.freshvars)  -- oddeven declared
      environment' = MkEnv (environment.types) (drop 1 environment.freshvars)
      size = length (x :: xs)  -- always at least 1
      -- makes a List of Selectors eg [True, False, S2, S3 ...]:
      (environment'', selectors) = mkSelectors environment' size 0
      -- zips decl with its corresponding selector, to extract annotation:
      xselectors = zip (x :: xs) selectors
      -- eg oddeven True is first entry, the 'substitution' terms:
      substs = map (\s => TmApp (annOfDecl (fst s)) (TmVar (annOfDecl (fst s)) newfuncvarid) (snd s)) xselectors
      varidsof = map varidOfDecl (x :: xs)
      tms' = map (\x' => substituteTerms varidsof substs (termOfDecl x')) (x :: xs)
      (environment''', selectTm) = mkSelect environment'' tms'
      -- arityMutual must give a single arity value for all sub-functions
  in (environment''', MkFunc emptyAnn (arityMutual (x :: xs)) Nothing (MkBind emptyAnn newfuncvarid [] selectTm) , substs)

-- Remember: this is unpatterned already, so one MkFunc per VarId
covering
removeFirstMutualMkFuncs : Environment -> Decls -> Either CompilerError (Environment, Decls)
removeFirstMutualMkFuncs environment [] = (Right (environment, []))   -- this signifies end of removeTopMutuakMkFuncs algorithm
removeFirstMutualMkFuncs environment ds@(MkFunc {} :: decls) = Right (environment, ds)  -- pass through
removeFirstMutualMkFuncs environment ds@(MkFuncType {} :: decls) = Right (environment, ds)  -- pass through
removeFirstMutualMkFuncs environment ds@(MkData {} :: decls) = Right (environment, ds)   -- pass through
removeFirstMutualMkFuncs environment (MkUsing {} :: nextdecls) = error "removeFirstMutualMkFuncs(MkUsing)"
removeFirstMutualMkFuncs environment ((MkMutual ann decls) :: nextdecls) =
  let varids = map varidMkFunc decls -- returns the VarId of functions, it must be a function or Crash
  in do
  -- define xyz, a single combined 'ifs' mutual function, plus a substitutions List,
  -- one for each sub-function:
  (environment', xyz, substs) <- Right (combineMkFuncs environment decls)
  (environment'', decls') <- let xyz' = substituteTermsDecl varids substs xyz
                                 nextdecls' = map (\d => substituteTermsDecl varids substs d) nextdecls
                             in  Right (environment', (xyz' :: nextdecls'))
  pure (environment'', decls')

-- looks at first Decl in Decls. If it is a mutual block of MkFuncs it gets reduced to a MkFunc. All later Decl are updated.
-- The algorithm then proceeds to the next Decl in Decls.
covering
removeTopMutualMkFuncs : Environment -> Decls -> Either CompilerError (Environment, Decls)
removeTopMutualMkFuncs environment decls =
  let res = removeFirstMutualMkFuncs environment decls
  in case res of
    Left e => Left e
    Right (environment', []) => Right (environment', [])
    Right (environment', decl' :: decls') =>
      let res' = removeTopMutualMkFuncs environment' decls'
      in case res' of
        Left e => Left e
        Right (environment'', decls'') => Right (environment'', decl' :: decls'')

maxDeclsArity : Decls -> Nat
maxDeclsArity [] = 0
maxDeclsArity ((MkFunc _ Nothing _ _) :: xs) = assert_total $ idris_crash "maxDeclsArity: Nothing arity"
maxDeclsArity ((MkFunc _ (Just x) _ _) :: xs) = max x (maxDeclsArity xs)
maxDeclsArity (_ :: xs) = assert_total $ idris_crash "bumpMutualArity: MkData or MkMutual present"

addLambdaToBindingTm : Environment -> Tm -> (Environment, Tm)
addLambdaToBindingTm (MkEnv types freshvars) tm =
  let ann = annotationTm tm
      varid = head freshvars -- new variable for Lambda pattern
  in  (MkEnv types (tail freshvars), TmAbs ann (PatternVar ann varid) tm)

addLambdasToBindingTm : Environment -> Tm -> Nat -> (Environment, Tm)
addLambdasToBindingTm environment tm 0 = (environment, tm)
addLambdasToBindingTm environment tm (S k) =
  let (environment', tm') = addLambdasToBindingTm environment tm k
  in addLambdaToBindingTm environment' tm'

bumpNullBinding : Environment -> Binding -> Nat -> (Environment, Binding)
bumpNullBinding environment (MkBind ann varid pttns tm) bump =
  let (environment', tm') = addLambdasToBindingTm environment tm bump
  in (environment', MkBind ann varid pttns tm')

-- Only MkFuncs allowed in Decl. 'Nothing' for arity not allowed also.
-- This gives a function Varid a 'bumped' up arity as required by
-- adding lambda abstractions to the function. bump' records how many
-- lambdas were added.
bumpDecl : Environment -> Decl -> Nat -> (Environment, Decl, Nat)
bumpDecl environment mkf@(MkFunc ann Nothing mbt nullbinding) bump = assert_total $ idris_crash "bumpDecl: Nothing arity not allowed"
bumpDecl environment mkf@(MkFunc ann (Just x) mbt nullbinding) bump =
  case (lt bump x) of
    True => assert_total $ idris_crash "bumpDecl : impossible max arity less than x"
    False => case (bump == x) of
      True => (environment, mkf, 0) -- nothing to do
      False =>
        let bump' = minus bump x
            (environment', nullbinding') = bumpNullBinding environment nullbinding bump'
        in  (environment', MkFunc ann (Just bump) mbt nullbinding', bump')
bumpDecl environment _ bump = assert_total $ idris_crash "bumpDecl: non-MkFunc"

-- This Tm is to be substituted into TmVars referring to the Decl function
-- on the RHS to make up for any increase in arity.
bumpedSubstitutionTerm : Decl -> Nat -> Tm -> Tm
bumpedSubstitutionTerm (MkFunc ann arity mbt (MkBind ann' varid pttns tm)) 0 bumpUnit = TmVar ann varid
bumpedSubstitutionTerm x@(MkFunc ann arity mbt binding) (S k) bumpUnit =
  TmApp ann (bumpedSubstitutionTerm x k bumpUnit) bumpUnit
bumpedSubstitutionTerm _ _ _ = assert_total $ idris_crash "bumpedSubstitutionTerm: non-MkFunc"

-- invariant: all arities are 'Just' and less than or equal 'bump';
-- only MkFuncs allowed in Mutuals. Decls here is contents of one Mutual:
bumpMkMutual : Environment -> Decls -> Nat -> (Environment, Decls, List Tm)
bumpMkMutual environment [] bump = (environment, [], [])
bumpMkMutual environment (x :: xs) bump =
  -- x' is the new Decl for x with extra Lambdas
  -- bump' is how many of the lambdas have been added in this step
  let (environment', x', bump') = bumpDecl environment x bump
      bumpId = head (environment'.freshvars)
      environment'' = MkEnv environment.types (tail (environment'.freshvars))
      bumpUnit = TmAbs emptyAnn (PatternVar emptyAnn bumpId) (TmVar emptyAnn bumpId)
      x'ExtendedTm = bumpedSubstitutionTerm x' bump' bumpUnit
      (environment''', xs', xs'ExtendedTms) = bumpMkMutual environment'' xs bump
  -- ExtendedTms include a null Term applied to each new lambda
  in  (environment''', (x' :: xs'), x'ExtendedTm :: xs'ExtendedTms)

varidsOfDecls : Decls -> List VarId
varidsOfDecls [] = []
varidsOfDecls ((MkFunc ann arity mbt (MkBind ann' varid pttns tm)) :: xs) =
  varid :: (varidsOfDecls xs)
varidsOfDecls (_ :: xs) = assert_total $ idris_crash "varidsOfDecls : non-MkFunc"

covering
bumpMutualMkFuncs : Environment -> List Decl -> (Environment, List Decl)
bumpMutualMkFuncs environment [] = (environment, [])
bumpMutualMkFuncs environment ((MkMutual ann decls) :: xs) =
  let bump = (maxDeclsArity decls)
      (environment', decls', decls'ExtendedTm) = bumpMkMutual environment decls bump
      varids = varidsOfDecls decls'
      decls'' = substituteTermsDecls varids decls'ExtendedTm decls'
      xs' = substituteTermsDecls varids decls'ExtendedTm xs
      (environment'', xs'') = bumpMutualMkFuncs environment' xs'
  in  (environment'', (MkMutual ann decls'') :: xs'')
bumpMutualMkFuncs environment (x :: xs) =
  let (environment', xs') = bumpMutualMkFuncs environment xs
  in  (environment', x :: xs')

mutual
  usedIdTm : Tm -> Id -> Bool
  usedIdTm (TmVar ann varid) id = varid == id
  usedIdTm (TmAbs ann pttn tm) id = usedIdTm tm id   -- ignore pttn
  usedIdTm (TmApp ann tm1 tm2) id = usedIdTm tm1 id || usedIdTm tm2 id
  usedIdTm (TmLet ann bindings tm) id = usedIdBindings bindings id || usedIdTm tm id
  usedIdTm (TmIf ann tm1 tm2 tm3) id = usedIdTm tm1 id || usedIdTm tm2 id || usedIdTm tm3 id
  usedIdTm (TmCase ann tm cases) id = usedIdTm tm id || usedIdCases cases id
  usedIdTm (TmTuple ann lmt) id = usedIdLMT lmt id
  usedIdTm (TmArray ann lmt) id = usedIdLMA lmt id
  usedIdTm _ _ = False   --TmHol, TmConstr, TmLiteral, TmPrim, TmSelect

  usedIdLMT : LMTuple -> Id -> Bool
  usedIdLMT (MkLMTuple tm lmt) id = usedIdTm tm id || usedIdLMT lmt id
  usedIdLMT MkLMUnit id = False

  usedIdLMA : LMArray -> Id -> Bool
  usedIdLMA (MkLMArray tm lmt) id = usedIdTm tm id || usedIdLMA lmt id
  usedIdLMA MkLMEmpty id = False

  usedIdCases : List CaseExpression -> Id -> Bool
  usedIdCases [] id = False
  usedIdCases (c :: cs) id = usedIdCases cs id || usedIdCase c id

  usedIdCase : CaseExpression -> Id -> Bool -- this time go into patterns
  usedIdCase (MkCase ann pttn tm) id = usedIdTm tm id || usedIdPattern pttn id

  usedIdPatterns : List Pattern -> Id -> Bool
  usedIdPatterns [] _ = False
  usedIdPatterns (pttn :: pttns) id = usedIdPattern pttn id || usedIdPatterns pttns id

  usedIdPattern : Pattern -> Id -> Bool
  usedIdPattern (PatternConstr ann constrid pttns) id = usedIdPatterns pttns id
  usedIdPattern (PatternVar ann varid) id = varid == id
  usedIdPattern (PatternTuple _ pttns) id = usedIdPatterns pttns id
  usedIdPattern (PatternArray _ pttns) id = usedIdPatterns pttns id

  usedIdBindings : List Binding -> Id -> Bool
  usedIdBindings [] _ = False
  usedIdBindings (b :: bs) id = usedIdBinding b id || usedIdBindings bs id

  -- ignore Patterns and Binding VarId:
  usedIdBinding : Binding -> Id -> Bool
  usedIdBinding (MkBind ann varId pttns tm) id = usedIdTm tm id

usedIdDecl : Decl -> Id -> Bool
usedIdDecl (MkFunc ann arity mty b) id = usedIdBinding b id
usedIdDecl _ _ =  assert_total $ idris_crash "usedIdDecl : should be a MkFunc here!"

-- which List Decl are used to *one-depth* in Decl (excluding Self)?
filterForUsedIds : Decl -> List Decl -> SortedSet Id
filterForUsedIds decl [] = empty
filterForUsedIds decl (d :: decls) =
  let ids = filterForUsedIds decl decls in
  let id = varidOfDecl d in
  if (varidOfDecl decl) == id then ids else -- ignore Self
  (if usedIdDecl decl id then (insert id ids) else ids)

-- A dictionary of *one-depth* dependencies, where the 'snd' components are Sorted Lists
declsToDepends : List Decl -> List (Id , List Id)
declsToDepends decls = map (\x => (varidOfDecl x, Prelude.toList (filterForUsedIds x decls))) decls

-- Can assume we have precisely 1 entry per Id.
lookupDepends : List (Id , List Id) -> Id -> List Id
lookupDepends [] _ = []
lookupDepends  ((id', depends) :: entries) id =
  if id' == id then depends else lookupDepends entries id

-- Lists must be canonically sorted with no repeats invariant
mergeLists : List Id -> List Id -> List Id
mergeLists [] b = b
mergeLists a [] = a
mergeLists (a :: as) (b :: bs) =
  case compare a b of
    LT => a :: (mergeLists as (b :: bs))
    EQ => a :: mergeLists as bs
    GT => b :: mergeLists (a :: as) bs

-- Are any of 'dependencies' in a'::as?
--                 dependencies    a'::as
dependentIdsList : List Id -> List Id -> Bool
dependentIdsList [] _ = False
dependentIdsList (x :: xs) as = elem x as || (dependentIdsList xs as)

updateDependencies : List (Id, List Id) -> List Id -> Id -> List Id -> List (Id, List Id)
updateDependencies [] dependencies' a dependencies = []
updateDependencies ((id, ids) :: lls) dependencies' a dependencies =
  case id == a of
    True => ((id, mergeLists dependencies' dependencies) :: lls)               -- maintain Ordering of 'dependencies' in the head a
    False => (id, ids) :: (updateDependencies lls dependencies' a dependencies)

    {- case id == a' of
               True => updateDependencies lls a' dependencies' a dependencies  -- may as well clear up in passing, a' not needed anymore
               False => (id, ids) :: updateDependencies lls a' dependencies' a dependencies -}

--                     here, but not here?
--                       |         |
anyNewDependencies : List Id -> List Id -> Bool
anyNewDependencies [] _ = False
anyNewDependencies (d :: dep) ds = (not (elem d ds)) || anyNewDependencies dep ds

removeDependency : Id -> List Id -> List Id
removeDependency id [] = []
removeDependency id (d :: deps) = case id == d of
  True => removeDependency id deps                         -- necessary since already removed?
  False => d :: (removeDependency id deps)

--         subtract these from these (if present)
removeDependencies : List Id -> List Id -> List Id
removeDependencies [] ids = ids
removeDependencies (d :: deps) ids = removeDependency d (removeDependencies deps ids)

covering
--                     block              table                             Acc                 new table             new acc
insertBlockSpecial : List Decl -> (dependsOn : List (Id, List Id)) -> List (List Decl) -> (List (Id, List Id), List (List Decl))
insertBlockSpecial as depT [] = (depT, (as :: [])) -- add a first list to empty accumulator
insertBlockSpecial as depT ([] :: acc) =  assert_total $ idris_crash "insertElemSpecial found illegal [] list"
insertBlockSpecial [] depT ((a' :: ac) :: acc) = (depT, ((a' :: ac) :: acc))  -- nothing to do except return
insertBlockSpecial (a :: as) depT ((a' :: ac) :: acc) =
  let va' = varidOfDecl a' in
  let dependencies' = lookupDepends depT va' in               -- assume depT holds all a::as block's dependencies under a'
  let a'ac = map varidOfDecl (a' :: ac) in
  let va = varidOfDecl a in
  let dependencies = lookupDepends depT va in
  let aas = map varidOfDecl (a :: as) in

  if dependentIdsList dependencies' aas                       -- if a'::ac depends on a::as, then ...
  then
    if dependentIdsList dependencies a'ac                     -- if a::as also depends on a'::ac then merge
      then
        let newBlock = (a :: as) ++ (a' :: ac) in                -- merged (doesn't need sorting)
        let newAcc = acc in                                      -- no change, think of merging as removing (a'::ac) from the accumulator
        let newDependencies' = removeDependencies aas dependencies' in
        let newDependencies = removeDependencies a'ac dependencies in
        let newT = updateDependencies depT newDependencies' va newDependencies in
           insertBlockSpecial newBlock newT newAcc               -- recurse, now using newBlock over acc
      else                                                    -- a'::ac depends on a::as only
        let freeDependencies' = removeDependencies aas dependencies' in
        let freeDependencies = removeDependencies a'ac dependencies in
        if anyNewDependencies freeDependencies freeDependencies'   -- do dependencies' need updating due to dependence on a::as?
        then                                                     -- Yes ...
          let updateT = updateDependencies depT freeDependencies va' dependencies' in -- update dependencies of a' to next level of a
          let (newT, newAcc) = insertBlockSpecial (a' :: ac) updateT acc in          -- reinsert updated a'::ac
          insertBlockSpecial (a :: as) newT newAcc                                   -- try inserting a::as again
        else
          (depT, (a :: as) :: ((a' :: ac) :: acc))               -- No, so just append a::as
  else                                                         -- a'::ac does not depend on a::as
    if dependentIdsList dependencies a'ac                      -- so, if a::as depends on a'::ac (but not vice versa)...
    then                                                       -- yes...
      let freeDependencies' = removeDependencies aas dependencies' in       --necessary since already not in there?
      let updateT = updateDependencies depT freeDependencies' va dependencies in  -- let a::as inherit dependencies from a'::ac, if any
      let (newT, newAcc) = insertBlockSpecial (a :: as) updateT acc in
      (newT, (a' :: ac) :: newAcc)
    else                                                       -- no dependencies at all...
      let (newT, newAcc) = insertBlockSpecial (a :: as) depT acc in
      (newT, (a' :: ac) :: newAcc)

-- assume every Id is present in the dependsOn table precisely once
--                                    table                          acc                new table             new acc
covering
sortSpecialHlp : List Decl -> (dependsOn : List (Id, List Id)) -> List (List Decl) -> (List (Id, List Id), List (List Decl))
sortSpecialHlp [] depT acc = (depT, acc)
sortSpecialHlp (a :: as) depT acc =
  let (indDepT, indAcc) = sortSpecialHlp as depT acc in
  insertBlockSpecial (a :: []) indDepT indAcc   -- each Decl is put in 1 at a time as singleton [a]

covering
sortSpecial : List Decl -> (dependsTable : List (Id, List Id)) -> List (List Decl)
sortSpecial decls depT =                      -- initialize with empty accumulator and initial table
  let (table, sortedDecls) = sortSpecialHlp decls depT [] in sortedDecls

-- a table of type List (Id, List Id) is passes to sortSpecial
covering
reorderDeclsHlp : Environment -> List Decl -> List (List Decl)
reorderDeclsHlp environment decls = sortSpecial decls declTable
                        where
                           declTable = declsToDepends decls   -- make sure the 'snd' of this are sorted lists

remakeDecl : Ann -> Environment -> List Decl -> Decl
remakeDecl ann environment [] = assert_total $ idris_crash "empty List in remakeDecl"
remakeDecl ann environment (x :: []) = x  -- is the annotation correct here?
remakeDecl ann environment (x :: xs) = MkMutual ann (x :: xs)

-- wraps lists of multiple Decl in Mutual blocks, reforming the
-- original mutual block in reordered form
remakeMutuals : Ann -> Environment -> List (List Decl) -> List Decl
remakeMutuals ann environment [] = []
remakeMutuals ann environment (x :: xs) =
  let x' = remakeDecl ann environment x in
    (x' :: remakeMutuals ann environment xs)

-- This reorders the Decls of a Mutual block, splitting it
-- into multiple blocks if necessary
covering
reorderDecls : Ann -> Environment -> List Decl -> List Decl
reorderDecls ann environment decls =
  let reordering = reorderDeclsHlp environment decls in
  remakeMutuals ann environment reordering

-- Takes a mutual block and spilts it or reorders it as necessary
-- to ensure it is in fact properly mutually recursive
covering
reorderMutuals : Environment -> List Decl -> List Decl
reorderMutuals environment [] = []
reorderMutuals environment (MkMutual ann decls :: xs) =
  let reorderedDecls = reorderDecls ann environment decls in
  reorderedDecls ++ reorderMutuals environment xs
reorderMutuals environment (x :: xs) = x :: reorderMutuals environment xs

mutual
  dropDataInDecl : Decl -> List Decl
  dropDataInDecl (MkUsing {}) = error "dropDataInDecl(MkUsing)"
  dropDataInDecl (MkFuncType {}) = []
  dropDataInDecl f@(MkFunc {}) = [f]
  dropDataInDecl (MkData {}) = []
  dropDataInDecl (MkMutual ann decls) = [MkMutual ann (dropDataInDecls decls)]

  dropDataInDecls : List Decl -> List Decl
  dropDataInDecls decls = [x | d <- decls, x <- dropDataInDecl d]

-- This assumes the module is __Comp__, removes mutuals at the top level, transforming them into a single MkFunc
covering
removeTopMutualComp : Environment -> Module -> Either CompilerError (Environment, Module)
removeTopMutualComp environment (MkModule ann name imports decls) =
  let decls'' = reorderMutuals environment (dropDataInDecls decls) in
  let (environment' , bumpedDecls) = bumpMutualMkFuncs environment decls''
      decls' = removeTopMutualMkFuncs environment' bumpedDecls
  in case decls' of
      Left e => Left e
      Right (environment'', decls'') => Right (environment'', MkModule ann name imports decls'')

---------------------------

-- Removes mutuals at the top level, transforming them into a single MkFunc
covering
removeTopMutual : Environment -> Program -> Either CompilerError (Environment, Program)
removeTopMutual environment (MkProgram ann mainModuleName []) = assert_total $ idris_crash "empty program at removeTopMutual"
removeTopMutual environment (MkProgram ann mainModuleName (mod :: mods)) =
  if mod.name == compModuleNamespace
  then let comp' = removeTopMutualComp environment mod
       in case comp' of
         Left e => Left e
         Right (environment', mod') => Right (environment', MkProgram ann mainModuleName (mod' :: mods))
  else assert_total $ idris_crash "__Comp__ not found as first module at removeTopMutual"

-- Members of every top-level mutual block as separate declarations (data and type
-- declarations dropped, as `removeTopMutual` drops them): an engine that resolves a call
-- between functions at run time needs no selector function for a block.
covering
flattenTopMutual : Program -> Program
flattenTopMutual (MkProgram ann mainModuleName modules) =
  MkProgram ann mainModuleName (map (\mod => if mod.name == compModuleNamespace then flattenModule mod else mod) modules)
  where
    flatten : List Decl -> List Decl
    flatten [] = []
    flatten (MkMutual _ ds :: rest) = ds ++ flatten rest
    flatten (d :: rest) = d :: flatten rest
    flattenModule : Module -> Module
    flattenModule (MkModule ann' name imports decls) = MkModule ann' name imports (flatten (dropDataInDecls decls))

||| Removes the recursion with the Y combinator, a top-level mutual block kept as its
||| members: a member that calls itself gets its own Y, a call to another member stays a
||| reference to that function, which Step 6b lowers to an `LCall` the engine resolves at
||| run time. No selector function, no arity bump.
export
covering
removeRecursionYUnmerged : TypeEnv -> Program -> Program -> Either CompilerError Program
removeRecursionYUnmerged tenv prog _ = do
  environment <- addFreshVariables01 tenv
  topLevelRemoved <- removeRecursionTopY environment.types (flattenTopMutual prog)
  removeRecursionLetY environment.types topLevelRemoved

||| Removes the recursion with the help of the Y combinator, every top-level mutual block
||| merged into one selector function first (`removeTopMutual`).
export
covering
removeRecursionY : TypeEnv -> Program -> Program -> Either CompilerError Program
removeRecursionY tenv prog _ = do
  environment <- addFreshVariables01 tenv
  (environment, prog) <- removeTopMutual environment prog
  topLevelRemoved <- removeRecursionTopY environment.types prog --(trace ("before remove recursion: \n" ++ (show prog)) prog)
  letLevelRemoved <- removeRecursionLetY environment.types topLevelRemoved
  pure letLevelRemoved

----------------------------
-- Recursion without Y
----------------------------

||| Removes recursion by doubling the argument
export
removeRecursionDouble : TypeEnv -> Program -> Program -> Either CompilerError Program
removeRecursionDouble tenv prog _ = do
  environment <- addFreshVariables01 tenv
  (environment, prog) <- removeTopMutual environment prog
  case removeRecursionTop tenv prog of
        Left e => Left e
        Right p => removeRecursionLet tenv p
