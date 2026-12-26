module LambdaMachine.Compile.LetExpr

import LambdaBase.Prim

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables
import LambdaMachine.Compile.Substitute

import Data.List
import Data.List1

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Types

import Lib.Id
import Lib.Other
%default covering


bindingsToLambda : List Binding -> Tm -> Tm
bindingsToLambda bindings tm =
    foldr btl tm bindings
  where btl : Binding -> Tm -> Tm
        btl (MkBind ann varId [] tm) accTm = TmApp emptyAnn (TmAbs ann (PatternVar emptyAnn varId) accTm) tm
        btl (MkBind ann varId patterns tm) accTm = error ("LetExpr>>bindingsToLambda: Bind with patterns encountered " ++ show ann)

listToLMTuple : List Tm -> LMTuple
listToLMTuple [] = MkLMUnit
listToLMTuple (x :: xs) = MkLMTuple x (listToLMTuple xs)

mkIndices : Nat -> List Nat
mkIndices Z = []
mkIndices (S k) = Z :: map S (mkIndices k)

applyTupleSubst : Tm -> List VarId -> Tm -> Tm
applyTupleSubst tupleExpr vars body =
  let indexed = zip (mkIndices (length vars)) vars in
  foldl (\acc, (i, v) =>
           substitute v (TmApp emptyAnn (TmSelect emptyAnn (S i)) tupleExpr) acc)
        body
        indexed

freshTupleVar : List VarId -> VarId
freshTupleVar used = go 0
  where
    go : Nat -> VarId
    go k =
      let candidate = MkId ("_tuple" ++ show k) in
      if elem candidate used then go (S k) else candidate

allVarsTm : Tm -> List VarId
allVarsTm tm = go [] tm
  where
    insertUnique : VarId -> List VarId -> List VarId
    insertUnique v vs = if elem v vs then vs else v :: vs

    mutual
      go : List VarId -> Tm -> List VarId
      go acc (TmVar _ v) = insertUnique v acc
      go acc (TmHole _ _) = acc
      go acc (TmAbs _ pat t) = go (goPat acc pat) t
      go acc (TmApp _ l r) = go (go acc l) r
      go acc (TmLet _ bs t) = go (goBindings acc bs) t
      go acc (TmIf _ c t e) = go (go (go acc c) t) e
      go acc (TmConstr _ _ _ _) = acc
      go acc (TmCase _ t cases) = goCases (go acc t) cases
      go acc (TmLiteral _ _ _) = acc
      go acc (TmPrim _ _) = acc
      go acc (TmTuple _ tpl) = goTuple acc tpl
      go acc (TmSelect _ _) = acc
      go acc (TmArray _ arr) = goArray acc arr
      go acc (TmPick _ _) = acc
      go acc (TmAmbiguous {}) = acc
      go acc (TmUsing {}) = error "allVarsTm.go(TmUsing)"
      go acc (TmDo {}) = error "allVarsTm.go(TmDo)"
      go acc (TmIdiom {}) = error "allVarsTm.go(TmIdiom)"
      go acc (TmBang {}) = error "allVarsTm.go(TmBang)"

      goPat : List VarId -> Pattern -> List VarId
      goPat acc (PatternVar _ v) = insertUnique v acc
      goPat acc (PatternConstr _ _ pats) = foldl goPat acc pats
      goPat acc (PatternTuple _ pats) = foldl goPat acc pats
      goPat acc (PatternArray _ pats) = foldl goPat acc pats

      goBindings : List VarId -> List Binding -> List VarId
      goBindings acc [] = acc
      goBindings acc (MkBind _ v _ t :: bs) =
        goBindings (go (insertUnique v acc) t) bs

      goCases : List VarId -> List CaseExpression -> List VarId
      goCases acc [] = acc
      goCases acc (MkCase _ pat t :: cs) =
        goCases (go (goPat acc pat) t) cs

      goTuple : List VarId -> LMTuple -> List VarId
      goTuple acc MkLMUnit = acc
      goTuple acc (MkLMTuple t rest) = goTuple (go acc t) rest

      goArray : List VarId -> LMArray -> List VarId
      goArray acc MkLMEmpty = acc
      goArray acc (MkLMArray t rest) = goArray (go acc t) rest

allVarsBindings : List Binding -> List VarId
allVarsBindings [] = []
allVarsBindings (MkBind _ v _ t :: bs) =
  let vars = allVarsTm t in
  if elem v vars then vars ++ allVarsBindings bs else v :: vars ++ allVarsBindings bs

-- Orders bindings so each one's term only references bindings earlier in the
-- result. Safe/always-terminating because genuine mutual recursion between
-- top-level bindings is already collapsed into single self-recursive
-- functions upstream by the recursion step before this pass ever runs — the
-- remaining cross-references here are guaranteed acyclic.
topoSortBindings : List Binding -> List Binding
topoSortBindings bindings = reverse (go bindings [])
  where
    bindingVar : Binding -> VarId
    bindingVar (MkBind _ varId _ _) = varId

    ready : List VarId -> Binding -> Bool
    ready remainingNames (MkBind _ v _ tm) =
      let others = filter (/= v) remainingNames
      in not (any (\ref => elem ref others) (allVarsTm tm))

    extractReady : List VarId -> List Binding -> Maybe (Binding, List Binding)
    extractReady remainingNames [] = Nothing
    extractReady remainingNames (b :: bs) =
      if ready remainingNames b
        then Just (b, bs)
        else case extractReady remainingNames bs of
               Nothing => Nothing
               Just (b', bs') => Just (b', b :: bs')

    go : List Binding -> List Binding -> List Binding
    go [] acc = acc
    go remaining acc =
      let remainingNames = map bindingVar remaining in
      case extractReady remainingNames remaining of
        Just (b, rest) => go rest (b :: acc)
        Nothing => reverse remaining ++ acc -- acyclicity invariant violated; fail safe rather than loop

bindingsToTupleLambda : List Binding -> Tm -> Tm
bindingsToTupleLambda bindings tm =
    let vars = map (\(MkBind _ varId _ _) => varId) bindings
        tupleVar = freshTupleVar (vars ++ allVarsTm tm)
        tupleExpr = TmTuple emptyAnn (listToLMTuple (map (\v => TmVar emptyAnn v) vars))
        substBody = applyTupleSubst (TmVar emptyAnn tupleVar) vars tm
        tupledBody = TmApp emptyAnn
                       (TmAbs emptyAnn (PatternVar emptyAnn tupleVar) substBody)
                       tupleExpr
    in foldr btl tupledBody bindings
  where
    btl : Binding -> Tm -> Tm
    btl (MkBind ann varId [] tm) accTm =
      TmApp emptyAnn (TmAbs ann (PatternVar emptyAnn varId) accTm) tm
    btl (MkBind ann _ patterns _) _ =
      error ("LetExpr>>bindingsToTupleLambda: Bind with patterns encountered " ++ show ann)

mutual
  removeLetTmWith : Bool -> Tm -> Tm
    --should be removed at this stage
  removeLetTmWith useTuple t@(TmLiteral _ _ _) = t
  removeLetTmWith useTuple t@(TmPrim _ _) = t
  removeLetTmWith useTuple t@(TmVar ann varId) = t
  removeLetTmWith useTuple t@(TmSelect ann n) = t
  removeLetTmWith useTuple t@(TmPick ann n) = t
  removeLetTmWith useTuple t@(TmHole ann holeId) = t
  removeLetTmWith useTuple t@(TmAmbiguous {}) = t
  removeLetTmWith useTuple (TmUsing {}) = error "TmUsing: Not supposed to be here"
  removeLetTmWith useTuple (TmDo {}) = error "TmDo: Not supposed to be here"
  removeLetTmWith useTuple (TmIdiom {}) = error "TmIdiom: Not supposed to be here"
  removeLetTmWith useTuple (TmBang {}) = error "TmBang: Not supposed to be here"
  removeLetTmWith useTuple t@(TmAbs ann (PatternVar ann2 varId) tm) =
      let tm' = removeLetTmWith useTuple tm
      in TmAbs ann (PatternVar ann2 varId) tm'
  removeLetTmWith useTuple (TmAbs ann (PatternConstr ann2 constrId patterns) tm) =
      let tm' = removeLetTmWith useTuple tm
      in (TmAbs ann (PatternConstr ann2 constrId patterns) tm')
  removeLetTmWith useTuple (TmAbs ann p@(PatternTuple _ _) tm) =
      TmAbs ann p (removeLetTmWith useTuple tm)
  removeLetTmWith useTuple (TmAbs ann p@(PatternArray _ _) tm) =
      TmAbs ann p (removeLetTmWith useTuple tm)
  removeLetTmWith useTuple (TmApp ann tml tmr) =
      let tml' = removeLetTmWith useTuple tml
          tmr' = removeLetTmWith useTuple tmr
      in (TmApp ann tml' tmr')
  removeLetTmWith useTuple t@(TmTuple ann tuple) =
      let tuple' = removeLetTupleWith useTuple tuple
      in TmTuple ann tuple'
  removeLetTmWith useTuple t@(TmArray ann array) =
      let array' = removeLetArrayWith useTuple array
      in TmArray ann array'
  removeLetTmWith useTuple (TmIf ann tmc tmp tmn) =
      let tmc' = removeLetTmWith useTuple tmc
          tmp' = removeLetTmWith useTuple tmp
          tmn' = removeLetTmWith useTuple tmn
      in TmIf ann tmc' tmp' tmn'
  removeLetTmWith useTuple t@(TmConstr _ _ _ _) = t
  removeLetTmWith useTuple (TmCase ann tm caseExpressions) =
      let tm' = removeLetTmWith useTuple tm
          caseExpressions' = map (removeLetCaseWith useTuple) caseExpressions
      in TmCase ann tm' caseExpressions'
  removeLetTmWith useTuple (TmLet ann bindings tm) =
      let bindings' = map (removeLetBindingWith useTuple) bindings
          tm' = removeLetTmWith useTuple tm
          newTerm = if useTuple
                       then bindingsToTupleLambda bindings' tm'
                       else bindingsToLambda bindings' tm'
      in newTerm

  removeLetTupleWith : Bool -> LMTuple -> LMTuple
  removeLetTupleWith useTuple MkLMUnit = MkLMUnit
  removeLetTupleWith useTuple (MkLMTuple tm rest) =
    MkLMTuple (removeLetTmWith useTuple tm) (removeLetTupleWith useTuple rest)

  removeLetArrayWith : Bool -> LMArray -> LMArray
  removeLetArrayWith useTuple MkLMEmpty = MkLMEmpty
  removeLetArrayWith useTuple (MkLMArray tm rest) =
    MkLMArray (removeLetTmWith useTuple tm) (removeLetArrayWith useTuple rest)

  removeLetCaseWith : Bool -> CaseExpression -> CaseExpression
  removeLetCaseWith useTuple (MkCase ann (PatternConstr ann2 constrId patterns) tm) = assert_total $
    let tm' = removeLetTmWith useTuple tm
    in  (MkCase ann (PatternConstr ann2 constrId patterns) tm')
  removeLetCaseWith useTuple (MkCase ann (PatternVar ann2 varId) tm) = assert_total $
    let tm' = removeLetTmWith useTuple tm
    in  MkCase ann (PatternVar ann2 varId) tm'
  removeLetCaseWith useTuple (MkCase ann p@(PatternTuple _ _) tm) = assert_total $
    MkCase ann p (removeLetTmWith useTuple tm)
  removeLetCaseWith useTuple (MkCase ann p@(PatternArray _ _) tm) = assert_total $
    MkCase ann p (removeLetTmWith useTuple tm)

  removeLetBindingWith : Bool -> Binding -> Binding
  removeLetBindingWith useTuple (MkBind ann2 varId patterns tm) = assert_total $
    let tm' = removeLetTmWith useTuple tm
    in  MkBind ann2 varId patterns tm'


removeLetInnerModule : Bool -> TypeEnv -> Module -> Either CompilerError Module
removeLetInnerModule useTuple tenv (MkModule ann name imports decls) =
  let decls' = map removeLetDecl decls
  in Right (MkModule ann name imports decls')
    where
      removeLetDecl : Decl -> Decl
      removeLetDecl d@(MkData _ _) = d
      removeLetDecl d@(MkMutual _ _) = d
      removeLetDecl d@(MkFuncType _ _ _) = d
      removeLetDecl (MkUsing _ _ _) = error "removeLetDecl(MkUsing)"
      removeLetDecl (MkFunc ann arity mbType (MkBind ann2 varId patterns tm)) =
        let tm' = removeLetTmWith useTuple tm
        in (MkFunc ann arity mbType (MkBind ann2 varId patterns tm'))


export
removeLetInner : Bool -> TypeEnv -> Program -> Either CompilerError Program
removeLetInner useTuple tenv (MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                                  then removeLetInnerModule useTuple tenv mod
                                  else pure mod) modules
    pure $  (MkProgram ann mainModuleName modules')



removeLetTopModule : Bool -> TypeEnv -> Program -> Module -> Either CompilerError Module
removeLetTopModule useTuple tenv prog mod@(MkModule ann name imports decls) = do

      decls' <- declFunc decls
      pure (MkModule ann name imports decls')
  where bindingsFromDecl : Id -> Decl -> List Binding
        bindingsFromDecl _ (MkUsing {}) = error "bindingsFromDecl(MkUsing)"
        bindingsFromDecl _ (MkFuncType _ _ _) = []
        bindingsFromDecl _ (MkData _ _) = []
        bindingsFromDecl mainId (MkFunc _ _ _ b@(MkBind _ varId _ _)) =
          if varId /= mainId then [b] else []
        bindingsFromDecl mainId (MkMutual _ decls) =
          concatMap (bindingsFromDecl mainId) decls

        declFunc : List Decl -> Either CompilerError (List Decl)
        declFunc decls =
          let mainId = withQualifiers prog.mainModuleName (MkId "main")
              bindings = concatMap (bindingsFromDecl mainId) decls
            in do
              mainTm <- case findFuncInDecls mainId mod.decls of
                          [(MkBind ann2 varId patterns tm)] => pure tm
                          _ => Left MainMissing
              let finalDecls =
                    case useTuple of
                      True =>
                        -- let x = t1 in
                        -- let y = t2 in      x ∉ FV(t2)
                        -- e
                        --
                        -- Cross-references among top-level bindings are always
                        -- acyclic here (genuine mutual recursion is already
                        -- collapsed upstream by the recursion step), so this is
                        -- exactly the shape bindingsToTupleLambda already
                        -- handles correctly for local lets: nest bindings as
                        -- ordinary lambda applications (ordinary lexical scope
                        -- resolves cross-references, no substitution or
                        -- fixpoint needed) and bundle the result into one
                        -- tuple for `e` (here mainTm) to select out of.
                        let bindings' = map (removeLetBindingWith False) bindings
                            sortedBindings = topoSortBindings bindings'
                            finalTerm = bindingsToTupleLambda sortedBindings mainTm
                        in [MkFunc emptyAnn Nothing Nothing (MkBind emptyAnn mainId [] finalTerm)]
                      False =>
                        let finalTerm = bindingsToLambda bindings mainTm
                        in [MkFunc emptyAnn Nothing Nothing (MkBind emptyAnn mainId [] finalTerm)]
              pure finalDecls


removeLetTop : Bool -> TypeEnv -> Program -> Either CompilerError Program
removeLetTop useTuple tenv prog@(MkProgram ann mainModuleName modules) = do
    modules' <- traverse (\mod => if mod.name == compModuleNamespace
                                  then removeLetTopModule useTuple tenv prog mod
                                  else pure mod) modules
    pure (MkProgram ann mainModuleName modules')

export
removeLetAll : Bool -> TypeEnv -> Program -> Program -> Either CompilerError Program
removeLetAll useTuple tenv prog _ =
  case removeLetInner useTuple tenv prog of
        Left e => Left e
        Right p => removeLetTop useTuple tenv p
