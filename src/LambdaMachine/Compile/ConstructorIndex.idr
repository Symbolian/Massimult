module LambdaMachine.Compile.ConstructorIndex

import LambdaMachine.Compile.Errors

import Data.List

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id
import Lib.Other

%default covering

builtinIndexes : List (Id, Nat, Nat)
builtinIndexes = [
    ("Internal.Async.Bind", 0, 2)
  , ("Internal.Async.Join", 1, 3)
  , ("Internal.Async.Map", 2, 2)
  , ("Internal.Async.Pure", 3, 1)
  ]

getConstructorIndexes : Program -> Either CompilerError (List (Id, Nat, Nat))
getConstructorIndexes prg =
    case getCompModule prg of
    Nothing => Left (NotFound emptyAnn (MkId (show compModuleNamespace)))
    Just compModule =>
        let dataDecls = concatMap keepData compModule.decls
        in pure $ builtinIndexes ++ concatMap getConstrIndexesFromDataDecl dataDecls
  where
    keepData : Decl -> List DataDecl
    keepData (MkData _ dd) = [dd]
    keepData (MkMutual _ decls) = concatMap keepData decls
    keepData _ = []

    getConstrIndexesFromDataDecl : DataDecl -> (List (Id, Nat, Nat))
    getConstrIndexesFromDataDecl (MkDataDecl _ _ _ constrs) =
        let orderedConstructors = constructorsInCanonicalOrder constrs
            res = zip3 (map getConstrId orderedConstructors)
                            [0 .. (length orderedConstructors)]
                            (map (\ (MkConstr ann id tl) => length tl) orderedConstructors)
        in res
mutual
    assignIndexToBranches : List (Id, Nat, Nat) -> List CaseExpression -> Either CompilerError (List CaseExpression)
    assignIndexToBranches idxList branches =
        traverse (\(MkCase ann pat tm) => do
                    tm' <- assignIndexToTerm idxList tm
                    pure (MkCase ann pat tm')) branches

    assignIndexToBinding : List (Id, Nat, Nat) -> Binding -> Either CompilerError Binding
    assignIndexToBinding idxList b@(MkBind ann varId patterns tm) = do
        tm' <- assignIndexToTerm idxList tm
        pure (MkBind ann varId patterns tm')

    assignIndexToBindings : List (Id, Nat, Nat) -> List Binding -> Either CompilerError (List Binding)
    assignIndexToBindings idxList bindings =
        traverse (assignIndexToBinding idxList) bindings

    assignIndexToTerm : List (Id, Nat, Nat) -> Tm -> Either CompilerError Tm
    assignIndexToTerm idxList t@(TmAmbiguous _ _) = pure t
    assignIndexToTerm idxList (TmUsing {}) = error "assignIndexToTerm(TmUsing)"
    assignIndexToTerm idxList (TmDo {}) = error "assignIndexToTerm(TmDo)"
    assignIndexToTerm idxList (TmIdiom {}) = error "assignIndexToTerm(TmIdiom)"
    assignIndexToTerm idxList (TmBang {}) = error "assignIndexToTerm(TmBang)"
    assignIndexToTerm idxList o@(TmConstr ann constrId mbIdx mbArity) =
        case lookup constrId idxList of
            Just (i, arity) => pure (TmConstr ann constrId (Just i) (Just arity))
            Nothing => Left (ConstructorIndexMissing ann o)
    assignIndexToTerm idxList (TmApp ann t1 t2) = do
        t1' <- assignIndexToTerm idxList t1
        t2' <- assignIndexToTerm idxList t2
        pure $ TmApp ann t1' t2'
    assignIndexToTerm idxList (TmAbs ann pattern tm) = do
        tm' <- assignIndexToTerm idxList tm
        pure $ TmAbs ann pattern tm'
    assignIndexToTerm idxList (TmLet ann bindings tm) = do
        bindings' <- assignIndexToBindings idxList bindings
        tm' <- assignIndexToTerm idxList tm
        pure $ TmLet ann bindings' tm'
    assignIndexToTerm idxList (TmIf ann tmc tmp tmn) = do
        tmc' <- assignIndexToTerm idxList tmc
        tmp' <- assignIndexToTerm idxList tmp
        tmn' <- assignIndexToTerm idxList tmn
        pure $ TmIf ann tmc' tmp' tmn'
    assignIndexToTerm idxList (TmCase ann scrutinee branches) = do
        scrutinee' <- assignIndexToTerm idxList scrutinee
        branches' <- assignIndexToBranches idxList branches
        pure $ TmCase ann scrutinee' branches'
    assignIndexToTerm idxList (TmTuple ann tuple) = do
        tuple' <- assignIndexToTuple idxList tuple
        pure $ TmTuple ann tuple'
    assignIndexToTerm idxList (TmArray ann array) = do
        array' <- assignIndexToArray idxList array
        pure $ TmArray ann array'
    assignIndexToTerm idxList (TmSelect ann n) = do
        pure $ TmSelect ann n
    assignIndexToTerm idxList (TmPick ann idx) = do
            pure (TmPick ann idx)
    assignIndexToTerm idxList t@(TmLiteral _ _ _) = pure t
    assignIndexToTerm idxList t@(TmPrim _ _) = pure t
    assignIndexToTerm idxList t@(TmVar _ _) = pure t
    assignIndexToTerm idxList t@(TmHole _ _) = pure t

    assignIndexToTuple : List (Id, Nat, Nat) -> LMTuple -> Either CompilerError LMTuple
    assignIndexToTuple idxList MkLMUnit = pure MkLMUnit
    assignIndexToTuple idxList (MkLMTuple tm rest) = do
        tm' <- assignIndexToTerm idxList tm
        rest' <- assignIndexToTuple idxList rest
        pure (MkLMTuple tm' rest')

    assignIndexToArray : List (Id, Nat, Nat) -> LMArray -> Either CompilerError LMArray
    assignIndexToArray idxList MkLMEmpty = pure MkLMEmpty
    assignIndexToArray idxList (MkLMArray tm rest) = do
        tm' <- assignIndexToTerm idxList tm
        rest' <- assignIndexToArray idxList rest
        pure (MkLMArray tm' rest')

assignIndexToFunc : List (Id, Nat, Nat) -> Decl -> Either CompilerError Decl
assignIndexToFunc idxList fu@(MkFunc ann arity mbType b@(MkBind ann2 varId patterns tm)) = do
    tm' <- assignIndexToTerm idxList tm
    pure (MkFunc ann arity mbType (MkBind ann2 varId patterns tm'))
assignIndexToFunc idxList t = Left $ OtherError emptyAnn "impossible"

mutual
    assignIndexToDecls : List (Id, Nat, Nat) -> List Decl -> Either CompilerError (List Decl)
    assignIndexToDecls idxList decls = traverse (assignIndexToDecl idxList) decls

    assignIndexToMutual : List (Id, Nat, Nat) -> Decl -> Either CompilerError Decl
    assignIndexToMutual idxList mu@(MkMutual ann decls) = do
        decls' <- assignIndexToDecls idxList decls
        pure (MkMutual ann decls')
    assignIndexToMutual idxList t = Left $ OtherError emptyAnn "impossible"

    assignIndexToDecl : List (Id, Nat, Nat) -> Decl -> Either CompilerError Decl
    assignIndexToDecl idxList (MkUsing {}) = error "assignIndexToDecl(MkUsing)"
    assignIndexToDecl idxList ft@(MkFuncType {}) = pure ft
    assignIndexToDecl idxList dd@(MkData {}) = pure dd
    assignIndexToDecl idxList fu@(MkFunc {}) = assignIndexToFunc idxList fu
    assignIndexToDecl idxList mu@(MkMutual {}) = assignIndexToMutual idxList mu

assignIndexToConstructors : Program -> List (Id, Nat, Nat) -> Either CompilerError Program
assignIndexToConstructors prg idxList =
    case getCompModule prg of
      Nothing => Left (NotFound emptyAnn (MkId (show compModuleNamespace)))
      Just _ => do
        modules' <- traverse updateModule prg.modules
        pure (MkProgram prg.annotation prg.mainModuleName modules')
  where
    updateModule : Module -> Either CompilerError Module
    updateModule mod =
      if mod.name == compModuleNamespace
        then do
          decls' <- traverse (assignIndexToDecl idxList) mod.decls
          pure (MkModule mod.annotation mod.name mod.imports decls')
        else pure mod

export
setConstructorIndex : TypeEnv -> Program -> Program -> Either CompilerError Program
setConstructorIndex tenv prog origProg = do
    constructorToIndexMap <- getConstructorIndexes origProg
    assignIndexToConstructors prog constructorToIndexMap

