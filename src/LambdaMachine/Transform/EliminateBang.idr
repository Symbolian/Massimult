module LambdaMachine.Transform.EliminateBang

import Lib.Names
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import Lib.Control.St
import Lib.Control.StWriter
import Lib.Id
import Lib.Other

||| Pop a fresh Id from the stream.
freshId : St (Stream Id) Id
freshId (v :: vs) = (vs, v)

mutual
  ||| Collect all TmBang sub-terms from a term, replacing each with a fresh TmVar
  ||| and emitting the corresponding DoBinder clauses via the writer.
  ||| Does NOT recurse into TmDo (new do scope), TmAbs bodies, or TmCase branches.
  extractBangs : Tm -> StWriter (Stream Id) (List DoClause) Tm
  extractBangs (TmBang ann tm) = StWriter.do
    tm' <- extractBangs tm
    v   <- liftSt freshId
    write [DoBinder ann v tm']
    pure (TmVar ann v)
  extractBangs (TmApp ann l r) = StWriter.do
    l' <- extractBangs l
    r' <- extractBangs r
    pure (TmApp ann l' r')
  extractBangs (TmLet ann bindings tm) = StWriter.do
    bindings' <- extractBangsBindings bindings
    tm'       <- extractBangs tm
    pure (TmLet ann bindings' tm')
  extractBangs (TmIf ann c t e) = StWriter.do
    c' <- extractBangs c
    t' <- extractBangs t
    e' <- extractBangs e
    pure (TmIf ann c' t' e')
  extractBangs (TmTuple ann tpl) = StWriter.do
    tpl' <- extractBangsTuple tpl
    pure (TmTuple ann tpl')
  extractBangs (TmArray ann arr) = StWriter.do
    arr' <- extractBangsArray arr
    pure (TmArray ann arr')
  extractBangs (TmUsing ann ids nums scope) = StWriter.do
    scope' <- extractBangs scope
    pure (TmUsing ann ids nums scope')
  -- TmDo: new do scope — process it fully but emit no binders from it
  extractBangs (TmDo ann block) = StWriter.do
    block' <- liftSt (processDoBlock block)
    pure (TmDo ann block')
  -- TmAbs and TmCase branches are scope boundaries — don't extract bangs from them
  extractBangs (TmAbs ann p tm) = StWriter.do
    tm' <- liftSt (eliminateBangTm tm)
    pure (TmAbs ann p tm')
  extractBangs (TmCase ann tm cases) = StWriter.do
    tm'    <- extractBangs tm
    cases' <- liftSt (St.List.traverse eliminateBangCase cases)
    pure (TmCase ann tm' cases')
  -- Base cases: no bangs to extract
  extractBangs tm@(TmVar {})     = pure tm
  extractBangs tm@(TmHole {})    = pure tm
  extractBangs tm@(TmConstr {})  = pure tm
  extractBangs tm@(TmLiteral {}) = pure tm
  extractBangs tm@(TmPrim {})    = pure tm
  extractBangs tm@(TmSelect {})  = pure tm
  extractBangs tm@(TmPick {})    = pure tm
  extractBangs tm@(TmIdiom {})    = pure tm
  extractBangs tm@(TmAmbiguous {}) = pure tm

  extractBangsBindings : List Binding -> StWriter (Stream Id) (List DoClause) (List Binding)
  extractBangsBindings [] = pure []
  extractBangsBindings (MkBind ann v ps tm :: rest) = StWriter.do
    tm'   <- extractBangs tm
    rest' <- extractBangsBindings rest
    pure (MkBind ann v ps tm' :: rest')

  extractBangsTuple : LMTuple -> StWriter (Stream Id) (List DoClause) LMTuple
  extractBangsTuple MkLMUnit = pure MkLMUnit
  extractBangsTuple (MkLMTuple tm rest) = StWriter.do
    tm'   <- extractBangs tm
    rest' <- extractBangsTuple rest
    pure (MkLMTuple tm' rest')

  extractBangsArray : LMArray -> StWriter (Stream Id) (List DoClause) LMArray
  extractBangsArray MkLMEmpty = pure MkLMEmpty
  extractBangsArray (MkLMArray tm rest) = StWriter.do
    tm'   <- extractBangs tm
    rest' <- extractBangsArray rest
    pure (MkLMArray tm' rest')

  ||| Process a single do clause: extract bangs from its expression and emit binders first.
  processDoClause : DoClause -> St (Stream Id) (List DoClause)
  processDoClause (DoExpr ann tm) = St.do
    (binders, tm') <- runWriter (extractBangs tm)
    pure (binders ++ [DoExpr ann tm'])
  processDoClause (DoBinder ann x tm) = St.do
    (binders, tm') <- runWriter (extractBangs tm)
    pure (binders ++ [DoBinder ann x tm'])
  processDoClause (DoLet ann x tm) = St.do
    (binders, tm') <- runWriter (extractBangs tm)
    pure (binders ++ [DoLet ann x tm'])

  ||| Process a full do block: expand each clause's bangs and handle the final expression.
  processDoBlock : DoBlock -> St (Stream Id) DoBlock
  processDoBlock (MkDoBlock ann init (annLast, lastTm)) = St.do
    expandedInit        <- St.List.traverse processDoClause init
    (lastBinders, lastTm') <- runWriter (extractBangs lastTm)
    pure (MkDoBlock ann (concat expandedInit ++ lastBinders) (annLast, lastTm'))

  ||| Top-level traversal: recurse into all sub-terms, process TmDo blocks,
  ||| error on TmBang outside a do block.
  export
  eliminateBangTm : Tm -> St (Stream Id) Tm
  eliminateBangTm tm@(TmVar {}) = pure tm
  eliminateBangTm tm@(TmHole {}) = pure tm
  eliminateBangTm (TmAbs ann p tm) = do
    tm' <- eliminateBangTm tm
    pure (TmAbs ann p tm')
  eliminateBangTm (TmApp ann l r) = do
    l' <- eliminateBangTm l
    r' <- eliminateBangTm r
    pure (TmApp ann l' r')
  eliminateBangTm (TmLet ann bindings tm) = do
    bindings' <- St.List.traverse eliminateBangBinding bindings
    tm'       <- eliminateBangTm tm
    pure (TmLet ann bindings' tm')
  eliminateBangTm (TmIf ann c t e) = do
    c' <- eliminateBangTm c
    t' <- eliminateBangTm t
    e' <- eliminateBangTm e
    pure (TmIf ann c' t' e')
  eliminateBangTm tm@(TmConstr {}) = pure tm
  eliminateBangTm (TmCase ann tm cases) = do
    tm'    <- eliminateBangTm tm
    cases' <- St.List.traverse eliminateBangCase cases
    pure (TmCase ann tm' cases')
  eliminateBangTm tm@(TmLiteral {}) = pure tm
  eliminateBangTm tm@(TmPrim {}) = pure tm
  eliminateBangTm (TmTuple ann tpl) = do
    tpl' <- eliminateBangLMTuple tpl
    pure (TmTuple ann tpl')
  eliminateBangTm tm@(TmSelect {}) = pure tm
  eliminateBangTm (TmArray ann arr) = do
    arr' <- eliminateBangLMArray arr
    pure (TmArray ann arr')
  eliminateBangTm tm@(TmPick {}) = pure tm
  eliminateBangTm tm@(TmAmbiguous {}) = pure tm
  eliminateBangTm (TmUsing ann ids nums scope) = do
    scope' <- eliminateBangTm scope
    pure (TmUsing ann ids nums scope')
  eliminateBangTm (TmDo ann block) = do
    block' <- processDoBlock block
    pure (TmDo ann block')
  eliminateBangTm (TmIdiom ann tm) = do
    tm' <- eliminateBangTm tm
    pure (TmIdiom ann tm')
  eliminateBangTm (TmBang {}) = error "EliminateBang: TmBang outside a do block"

  export
  eliminateBangLMArray : LMArray -> St (Stream Id) LMArray
  eliminateBangLMArray MkLMEmpty = pure MkLMEmpty
  eliminateBangLMArray (MkLMArray tm rest) = do
    tm'   <- eliminateBangTm tm
    rest' <- eliminateBangLMArray rest
    pure (MkLMArray tm' rest')

  export
  eliminateBangLMTuple : LMTuple -> St (Stream Id) LMTuple
  eliminateBangLMTuple MkLMUnit = pure MkLMUnit
  eliminateBangLMTuple (MkLMTuple tm rest) = do
    tm'   <- eliminateBangTm tm
    rest' <- eliminateBangLMTuple rest
    pure (MkLMTuple tm' rest')

  export
  eliminateBangCase : CaseExpression -> St (Stream Id) CaseExpression
  eliminateBangCase (MkCase ann p tm) = do
    tm' <- eliminateBangTm tm
    pure (MkCase ann p tm')

  export
  eliminateBangBinding : Binding -> St (Stream Id) Binding
  eliminateBangBinding (MkBind ann v ps tm) = do
    tm' <- eliminateBangTm tm
    pure (MkBind ann v ps tm')

eliminateBangDecl : Decl -> St (Stream Id) Decl
eliminateBangDecl ft@(MkFuncType _ _ _) = pure ft
eliminateBangDecl (MkFunc ann arity mbType binding) = do
  binding' <- eliminateBangBinding binding
  pure (MkFunc ann arity mbType binding')
eliminateBangDecl d@(MkData {}) = pure d
eliminateBangDecl (MkMutual ann decls) = do
  decls' <- St.List.traverse eliminateBangDecl decls
  pure (MkMutual ann decls')
eliminateBangDecl (MkUsing ann ids nums) = pure (MkUsing ann ids nums)

eliminateBangModule : Module -> St (Stream Id) Module
eliminateBangModule (MkModule ann name imports decls) = do
  decls' <- St.List.traverse eliminateBangDecl decls
  pure (MkModule ann name imports decls')

export
eliminateBangProgram : Program -> Program
eliminateBangProgram (MkProgram ann mainModuleName modules) =
  MkProgram ann mainModuleName (snd (St.List.traverse eliminateBangModule modules mvarIds03))
