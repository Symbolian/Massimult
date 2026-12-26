module LambdaMachine.Transform.EliminateUnderscore

import Lib.Names

import LambdaMachine.Lang
import LambdaMachine.Common
import LambdaMachine.Annotation
import LambdaMachine.Transform.EliminateIf

import LambdaMachine.Compile.Errors

import Lib.Id
import Lib.Other
import Lib.Control.St

eliminateUnderscorePattern : Pattern -> St (Stream Id) Pattern
eliminateUnderscorePattern (PatternConstr ann constrId patterns) = do
  patterns' <- traverse eliminateUnderscorePattern patterns
  pure (PatternConstr ann constrId patterns')
eliminateUnderscorePattern (PatternVar ann varId) =
  if getUnqualified varId == "_"
    then \ (svar :: svars) => (svars, PatternVar ann svar)
    else pure $ PatternVar ann varId
eliminateUnderscorePattern (PatternTuple ann patterns) = do
  patterns' <- traverse eliminateUnderscorePattern patterns
  pure (PatternTuple ann patterns')
eliminateUnderscorePattern (PatternArray ann patterns) = do
  patterns' <- traverse eliminateUnderscorePattern patterns
  pure (PatternArray ann patterns')

mutual
  export
  eliminateUnderscoreTm : Tm ->  St (Stream Id) Tm
  eliminateUnderscoreTm (TmAbs ann pttn tm) = do
    tm' <- eliminateUnderscoreTm tm
    pttn' <- eliminateUnderscorePattern pttn
    pure $ TmAbs ann pttn' tm'
  eliminateUnderscoreTm (TmApp ann tm1 tm2) = do
    tm1' <- eliminateUnderscoreTm tm1
    tm2' <- eliminateUnderscoreTm tm2
    pure $ TmApp ann tm1' tm2'
  eliminateUnderscoreTm (TmLet ann bindings tm) = do
    tm' <- eliminateUnderscoreTm tm
    bindings' <- traverse eliminateUnderscoreBinding bindings
    pure $ TmLet ann bindings' tm'
  eliminateUnderscoreTm (TmIf ann tm0 tm1 tm2) = do
    tm0' <- eliminateUnderscoreTm tm0
    tm1' <- eliminateUnderscoreTm tm1
    tm2' <- eliminateUnderscoreTm tm2
    pure $ TmIf ann tm0' tm1' tm2'
  eliminateUnderscoreTm (TmCase ann tm casexprs) = do
    tm' <- eliminateUnderscoreTm tm
    casexprs' <- traverse eliminateUnderscoreCase casexprs
    pure $ TmCase ann tm' casexprs'
  eliminateUnderscoreTm (TmTuple ann tpl) = do
    tpl' <- eliminateUnderscoreTuple tpl
    pure $ TmTuple ann tpl'
  eliminateUnderscoreTm (TmArray ann arr) = do
    arr' <- eliminateUnderscoreArray arr
    pure $ TmArray ann arr'
  eliminateUnderscoreTm (TmUsing ann ids nums tm) = do
    tm' <- eliminateUnderscoreTm tm
    pure $ TmUsing ann ids nums tm'
  eliminateUnderscoreTm (TmDo ann dobk) = do
    dobk' <-eliminateUnderscoreDo dobk
    pure $ TmDo ann dobk'
  eliminateUnderscoreTm (TmBang {}) = error "eliminateUnderscoreTm(TmBang): must not occur here"
  eliminateUnderscoreTm tm = pure tm

  eliminateUnderscoreArray : LMArray ->  St (Stream Id) LMArray
  eliminateUnderscoreArray (MkLMArray tm arr) = do
    tm' <- eliminateUnderscoreTm tm
    arr' <- eliminateUnderscoreArray arr
    pure $ MkLMArray tm' arr'
  eliminateUnderscoreArray MkLMEmpty = pure MkLMEmpty

  eliminateUnderscoreTuple : LMTuple -> St (Stream Id) LMTuple
  eliminateUnderscoreTuple (MkLMTuple tm tpl) = do
    tm' <- eliminateUnderscoreTm tm
    tpl' <- eliminateUnderscoreTuple tpl
    pure $ MkLMTuple tm' tpl'
  eliminateUnderscoreTuple MkLMUnit = pure $ MkLMUnit

  eliminateUnderscoreCase : CaseExpression -> St (Stream Id) CaseExpression
  eliminateUnderscoreCase (MkCase ann pattern tm) = do
    pattern' <- eliminateUnderscorePattern pattern
    tm' <- eliminateUnderscoreTm tm
    pure $ MkCase ann pattern' tm'

  eliminateUnderscoreDo : DoBlock -> St (Stream Id) DoBlock
  eliminateUnderscoreDo (MkDoBlock ann init (annLast, lastTm)) = do
    lastTm' <- eliminateUnderscoreTm lastTm
    init' <- traverse eliminateUnderscoreDoClause init
    pure $ MkDoBlock ann init' (annLast, lastTm')

  eliminateUnderscoreDoClause : DoClause -> St (Stream Id) DoClause
  eliminateUnderscoreDoClause (DoBinder ann varid tm) = do
    tm' <- eliminateUnderscoreTm tm
    if getUnqualified varid == "_"
      then (\(svar :: svars) => (svars, DoBinder ann svar tm'))
      else pure $ DoBinder ann varid tm'
  eliminateUnderscoreDoClause (DoLet ann varid tm) = do
    tm' <- eliminateUnderscoreTm tm
    if getUnqualified varid == "_"
      then (\(svar :: svars) => (svars, DoLet ann svar tm'))
      else pure $ DoLet ann varid tm'
  eliminateUnderscoreDoClause (DoExpr ann tm) = do
    tm' <- eliminateUnderscoreTm tm
    pure $ DoExpr ann tm'

  eliminateUnderscoreBinding : Binding -> St (Stream Id) Binding
  eliminateUnderscoreBinding (MkBind ann varId patterns tm) = do
    patterns' <- traverse eliminateUnderscorePattern patterns
    tm' <- eliminateUnderscoreTm tm
    pure $ MkBind ann varId patterns' tm'

  eliminateUnderscoreDecl : Decl -> St (Stream Id) Decl
  eliminateUnderscoreDecl ft@(MkFuncType _ _ _) = St.pure ft
  eliminateUnderscoreDecl (MkFunc ann arity mbType binding) = do
    binding' <- eliminateUnderscoreBinding binding
    pure $ MkFunc ann arity mbType binding'
  eliminateUnderscoreDecl (MkData ann dataDecl) = pure $ MkData ann dataDecl
  eliminateUnderscoreDecl (MkMutual ann decls) = do
    decls' <- traverse eliminateUnderscoreDecl decls
    pure $ MkMutual ann decls'
  eliminateUnderscoreDecl (MkUsing ann names nums) = St.pure (MkUsing ann names nums)

eliminateUnderscoreModule : Module -> St (Stream Id) Module
eliminateUnderscoreModule (MkModule ann name imports decls) = do
  decls' <- traverse eliminateUnderscoreDecl decls
  pure $ MkModule ann name imports decls'

eliminateUnderscoreModules : List Module -> St (Stream Id) (List Module)
eliminateUnderscoreModules = traverse eliminateUnderscoreModule

export
eliminateUnderscoreProgram : Program -> Program
eliminateUnderscoreProgram (MkProgram ann mainModuleName modules) =
  MkProgram ann mainModuleName (snd (eliminateUnderscoreModules modules mvarIds02))
