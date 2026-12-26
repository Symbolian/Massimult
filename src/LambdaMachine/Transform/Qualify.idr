module LambdaMachine.Transform.Qualify

import Data.List
import Data.List1
import Data.SortedSet
import Data.String

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.SemanticToken

import LambdaMachine.Compile.Errors
import LambdaMachine.Compile.FreeVariables

import Lib.Id
import Lib.Other
import Lib.Control.EitherReaderSt
import Lib.Control.EitherSt

-- A name resolves to a `using` name on whole components (`e` is not `pure`; `PrimIO.pure` is
-- `Control.PrimIO.pure`), not by string suffix.
usingMatches : Id -> Id -> Bool
usingMatches varId explicitName = varId == explicitName || isSuffixOf ("." ++ varId.str) explicitName.str

mutual
  qualifyCase : Program
             -> Module
             -> List Id
             -> CaseExpression
             -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) CaseExpression
  qualifyCase prog mod boundVars (MkCase ann pattern tm) = EitherReaderSt.do
    (pattern', boundVars2) <- qualifyPattern prog mod pattern
    tm' <- qualifyTm prog mod (boundVars ++ boundVars2) tm
    pure $ MkCase ann pattern' tm'

  -- Returns a list of bound vars with the pattern
  qualifyPattern : Program
                -> Module
                -> Pattern
                -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) (Pattern, List Id)
  qualifyPattern prog mod (PatternConstr ann constrId patterns) = EitherReaderSt.do
    constrId' <- if isQualified constrId
      then
        case findConstrInImports prog mod constrId of
          []       => throw (NotFound ann constrId)
          hd :: _ => pure constrId
      else
        case findConstrInImports prog mod constrId of
          []       => throw (NotFound ann constrId)
          hd :: _ => pure $ withQualifiers (fst hd).name constrId
    patternBoundVariableList <- traverse (qualifyPattern prog mod) patterns
    pure $ (PatternConstr ann constrId' (map fst patternBoundVariableList), concatMap snd patternBoundVariableList)
  qualifyPattern prog mod (PatternVar ann varId) =
    if isQualified varId
      then throw (IllegalQualified ann varId)
      else pure $ (PatternVar ann varId, [varId])
  qualifyPattern prog mod (PatternTuple ann patterns) = EitherReaderSt.do
    patternBoundVariableList <- traverse (qualifyPattern prog mod) patterns
    pure (PatternTuple ann (map fst patternBoundVariableList), concatMap snd patternBoundVariableList)
  qualifyPattern prog mod (PatternArray ann patterns) = EitherReaderSt.do
    patternBoundVariableList <- traverse (qualifyPattern prog mod) patterns
    pure (PatternArray ann (map fst patternBoundVariableList), concatMap snd patternBoundVariableList)

  ||| Handles qualification of:
  |||   — local term-level names
  |||   — global term-level names (function, data-constructor)
  |||   — global type-level names (type-constructor)
  export
  qualifyVarId : Program
              -> Module
              -> List Id
              -> Ann
              -> VarId
              -> Bool
              -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) VarId
  qualifyVarId prog mod boundVars ann varId typelevel = EitherReaderSt.do
    let bare = MkId $ getUnqualified varId
    if isLowercaseId varId && elem varId boundVars
      -- Local variable case
      then EitherReaderSt.do
        update (:< tag ann Local)
        pure varId
      -- Must be a global (function, data constructor or type constructor)
      else EitherReaderSt.do
        ctx <- read
        when (isLowercaseId varId) $
          -- Must be a function reference
          update (:< tag ann Function)
        case find (usingMatches varId) (Prelude.toList ctx.names) of
          -- Disambiguated via the context
          Just qualified => EitherReaderSt.pure qualified
          Nothing =>
            -- Not in the disambiguation context, find which namespaces this name is defined in, make sure there is exactly one
            case inNamespaces of
              []           => throw (NotFound ann varId)
              can@(_ :: _ :: _)  => throw (Ambiguous ann varId (map (\ns => qualify ns bare) can))
              [ns]         => pure (qualify ns bare)
            where
              inNamespaces : List Namespace
              inNamespaces = nub $
                if isLowercaseId varId
                then
                  [MkNamespace ("Internal" ::: ["Async"]) | contains varId (fromList ["await"])]
                    ++ map ((.name) . fst) (findFuncInImports prog mod varId)
                else
                  if typelevel
                    then
                      [MkNamespace ("Internal" ::: []) | contains varId (fromList ["Unit", "Tuple", "Empty", "Array", "IOArray", "IORef", "STWorld", "STArray", "STRef", "Chan", "Async", "Lazy"])]
                        -- Builtin primitive types: declared in Types.idr's primKinds,
                        -- with no .lm module to find them in.
                        ++ [MkNamespace ("Num" ::: ["Int"]) | contains varId (fromList ["Int"])]
                        ++ [MkNamespace ("Num" ::: ["Double"]) | contains varId (fromList ["Double"])]
                        ++ [MkNamespace ("Data" ::: ["String"]) | contains varId (fromList ["String"])]
                        ++ [MkNamespace ("Control" ::: ["PrimIO"]) | contains varId (fromList ["World", "Port"])]
                        ++ [MkNamespace ("Control" ::: ["Socket"]) | contains varId (fromList ["Socket"])]
                        ++ map ((.name) . fst) (findTypeInImports prog mod varId)
                    else
                      [MkNamespace ("Internal" ::: ["Async"]) | contains varId (fromList ["Pure", "Map", "Join", "Bind"])]
                        -- `Delay`/`Force` of the abstract `Lazy` (Types.idr's primSchemes)
                        ++ [MkNamespace ("Internal" ::: ["Lazy"]) | contains varId (fromList ["Delay", "Force"])]
                        -- the IORef coercions (Data.IORef's own)
                        ++ [MkNamespace ("Internal" ::: ["IORef"]) | contains varId (fromList ["RefOfArray", "ArrayOfRef"])]
                        ++ [MkNamespace ("Internal" ::: ["STRef"]) | contains varId (fromList ["STRefOfArray", "STArrayOfRef"])]
                        ++ map ((.name) . fst) (findConstrInImports prog mod varId)

  ||| Newer entries overwrite old with the matching unqualified name.
  modifyContext : List VarId -> DisambiguationContext -> DisambiguationContext
  modifyContext [] ctx = ctx
  modifyContext (x :: xs) ctx = modifyContext xs (go x ctx) where
    go : VarId -> DisambiguationContext -> DisambiguationContext
    go x = {names $= insert x . foldl (\ctx, q => if getUnqualified x == getUnqualified q then ctx else insert q ctx) SortedSet.empty}

  export
  qualifyTm : Program
             -> Module
             -> List Id
             -> Tm
             -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) Tm
  qualifyTm prog mod boundVars (TmAmbiguous ann names) =
    pure (TmAmbiguous ann names)
  qualifyTm prog mod boundVars term@(TmVar ann varId) = EitherReaderSt.do
    let bare = MkId $ getUnqualified varId
    if isLowercaseId varId && elem varId boundVars
      then EitherReaderSt.do
        update (:< tag ann Local)
        pure (TmVar ann varId)
      else EitherReaderSt.do
        ctx <- read
        when (isLowercaseId varId) $
          update (:< tag ann Function)
        case find (usingMatches varId) (Prelude.toList ctx.names) of
          Just qualified => pure (TmVar ann qualified)
          Nothing =>
            let nss = nub $
                  if isLowercaseId varId
                  then [MkNamespace ("Internal" ::: ["Async"]) | contains varId (fromList ["await"])]
                         ++ map ((.name) . fst) (findFuncInImports prog mod varId)
                  else [MkNamespace ("Internal" ::: ["Async"]) | contains varId (fromList ["Pure", "Map", "Join", "Bind"])]
                         ++ map ((.name) . fst) (findConstrInImports prog mod varId)
            in case nss of
                 []   => throw (NotFound ann varId)
                 [ns] => pure (TmVar ann (qualify ns bare))
                 many => if isLowercaseId varId
                           then pure (TmAmbiguous ann (map (\ns => qualify ns bare) many))
                           else throw (Ambiguous ann varId (map (\ns => qualify ns bare) many))
  qualifyTm prog mod boundVars term@(TmConstr ann constrId condIndex condArity) = EitherReaderSt.do
    [| TmConstr (pure ann) (qualifyVarId prog mod boundVars ann constrId False) (pure condIndex) (pure condArity) |]
  qualifyTm prog mod boundVars (TmHole ann holeId) =
    pure $ TmHole ann holeId
  qualifyTm prog mod boundVars (TmAbs ann pattern tm) = EitherReaderSt.do
    (pattern', boundVars2) <- qualifyPattern prog mod pattern
    tm' <- qualifyTm prog mod (boundVars ++ boundVars2) tm
    pure $ TmAbs ann pattern' tm'
  qualifyTm prog mod boundVars (TmApp ann tml tmr) = EitherReaderSt.do
    tml' <- qualifyTm prog mod boundVars tml
    tmr' <- qualifyTm prog mod boundVars tmr
    pure $ TmApp ann tml' tmr'
  qualifyTm prog mod boundVars (TmTuple ann tuple) = EitherReaderSt.do
    tuple' <- qualifyTuple prog mod boundVars tuple
    pure $ TmTuple ann tuple'
  qualifyTm prog mod boundVars (TmArray ann arr) = EitherReaderSt.do
    array' <- qualifyArray prog mod boundVars arr
    pure $ TmArray ann array'
  qualifyTm prog mod boundVars (TmLet ann bindings tm) = EitherReaderSt.do
    let letBoundNames = map (.x) bindings
    bindingsBoundVars <- traverse (qualifyBinding prog mod (boundVars ++ letBoundNames) False) bindings
    let (bindings', boundVars2) =  unzip bindingsBoundVars
    tm' <- qualifyTm prog mod (boundVars ++ concat boundVars2) tm
    pure (TmLet ann bindings' tm')
  qualifyTm prog mod boundVars (TmIf ann tmc tmt tmf) = EitherReaderSt.do
    tmc' <- qualifyTm prog mod boundVars tmc
    tmt' <- qualifyTm prog mod boundVars tmt
    tmf' <- qualifyTm prog mod boundVars tmf
    pure $ TmIf ann tmc' tmt' tmf'
  qualifyTm prog mod boundVars (TmCase ann term cases) = EitherReaderSt.do
    term' <- qualifyTm prog mod boundVars term
    cases' <- traverse (qualifyCase prog mod boundVars) cases
    pure $ TmCase ann term' cases'
  qualifyTm prog mod boundVars term@(TmLiteral ann literal intlit) =
    pure $ TmLiteral ann literal intlit
  qualifyTm prog mod boundVars term@(TmPrim ann prim) =
    pure $ TmPrim ann prim
  qualifyTm prog mod boundVars term@(TmSelect ann n) =
    pure $ TmSelect ann n
  qualifyTm prog mod boundVars term@(TmPick ann n) =
    pure $ TmPick ann n
  qualifyTm prog mod boundVars (TmUsing _ names nums scope) = EitherReaderSt.do
    qualified <- for names $ \(ann, name) =>
      qualifyVarId prog mod [] ann name False
    contramap (modifyContext qualified) $ EitherReaderSt.do
      qualifyTm prog mod boundVars scope

  qualifyTm prog mod boundVars (TmDo {}) = error "qualifyTm(TmDo): Not supposed to be here"
  qualifyTm prog mod boundVars (TmIdiom {}) = error "qualifyTm(TmIdiom): Not supposed to be here"
  qualifyTm prog mod boundVars (TmBang {}) = error "qualifyTm(TmBang): Not supposed to be here"

  qualifyTuple : Program -> Module -> List Id -> LMTuple -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) LMTuple
  qualifyTuple  prog mod boundVars MkLMUnit = pure MkLMUnit
  qualifyTuple  prog mod boundVars (MkLMTuple tm rest) = EitherReaderSt.do
    tm' <- qualifyTm  prog mod boundVars tm
    rest' <- qualifyTuple  prog mod boundVars rest
    pure (MkLMTuple tm' rest')

  qualifyArray : Program -> Module -> List Id -> LMArray -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) LMArray
  qualifyArray  prog mod boundVars MkLMEmpty = pure MkLMEmpty
  qualifyArray  prog mod boundVars (MkLMArray tm rest) = EitherReaderSt.do
    tm' <- qualifyTm  prog mod boundVars tm
    rest' <- qualifyArray  prog mod boundVars rest
    pure (MkLMArray tm' rest')

  qualifyTypeExpr : Program -> Module -> Ty -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) Ty
  qualifyTypeExpr prog mod (TVar ann typeVarId r) =
    pure $ TVar ann typeVarId r
  qualifyTypeExpr prog mod (TArrow ann typeExprL typeExprR) = EitherReaderSt.do
    typeExprL' <- qualifyTypeExpr prog mod typeExprL
    typeExprR' <- qualifyTypeExpr prog mod typeExprR
    pure $ TArrow ann typeExprL' typeExprR'
  qualifyTypeExpr prog mod term@(TCon ann typeId typeExprs) = EitherReaderSt.do
    typeExprs' <- traverse (qualifyTypeExpr prog mod) typeExprs
    pure $ TCon ann !(qualifyVarId prog mod [] ann typeId True) typeExprs'
  qualifyConstr : Program -> Module -> Constr -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) Constr
  qualifyConstr prog mod (MkConstr ann constrId typeExprs) =
   if isQualified constrId
    then throw (IllegalQualified ann constrId)
    else EitherReaderSt.do
      typeExprs' <- traverse (qualifyTypeExpr prog mod) typeExprs
      pure $ MkConstr ann (withQualifiers mod.name constrId) typeExprs'

  qualifyDataDecl : Program -> Module -> DataDecl -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) DataDecl
  qualifyDataDecl prog mod (MkDataDecl ann typeId typeVarIds constrs) =
    if isQualified typeId
      then throw (IllegalQualified ann typeId)
      else EitherReaderSt.do
        constrs' <- traverse (qualifyConstr prog mod) constrs
        pure $ MkDataDecl ann (withQualifiers mod.name typeId) typeVarIds constrs'

  qualifyBinding: Program -> Module -> List Id -> Bool -> Binding -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) (Binding, List VarId)
  qualifyBinding prog mod boundVars isTopLevel (MkBind ann varId patterns tm) = EitherReaderSt.do
    if isQualified varId
      then throw (IllegalQualified ann varId)
      else EitherReaderSt.do
        patternBoundVariableList <- traverse (qualifyPattern prog mod) patterns
        tm' <- qualifyTm prog mod (boundVars ++ concatMap snd patternBoundVariableList) tm
        if isTopLevel
          then pure
            (
              MkBind
                ann
                (withQualifiers mod.name varId)
                (map fst patternBoundVariableList)
                tm'
            , concatMap snd patternBoundVariableList
            )
          else pure
            (
              MkBind
                ann
                varId
                (map fst patternBoundVariableList)
                tm'
            , varId :: concatMap snd patternBoundVariableList
            )

export
qualifyDecl : Program
           -> Module
           -> Decl
           -> EitherReaderSt CompilerError DisambiguationContext (SnocList SemanticToken) (DisambiguationContext, List Decl)
qualifyDecl prog mod (MkFunc ann arity mbType binding) = EitherReaderSt.do
  (binding', _) <- qualifyBinding prog mod [] True binding
  case mbType of
    Nothing => pure (!read, [MkFunc ann arity Nothing binding'])
    Just ty => EitherReaderSt.do
      ty' <- qualifyTypeExpr prog mod ty
      pure (!read, [MkFunc ann arity (Just ty') binding'])
qualifyDecl prog mod (MkFuncType ann varId ty) = EitherReaderSt.do
  when (isQualified varId) $ throw (IllegalQualified ann varId)
  ty' <- qualifyTypeExpr prog mod ty
  pure (!read, [MkFuncType ann (withQualifiers mod.name varId) ty'])
qualifyDecl prog mod (MkData ann dataDecl) = EitherReaderSt.do
  dataDecl' <- qualifyDataDecl prog mod dataDecl
  pure (!read, [MkData ann dataDecl'])
qualifyDecl prog mod (MkMutual ann decls) = with [EitherReaderSt.(<$>), EitherReaderSt.List.traverse] EitherReaderSt.do
  when (not (all noUsing decls)) $
    throw (BadMutual ann)
  [| (read, singleton . MkMutual ann . concat . Prelude.map snd <$> traverse (qualifyDecl prog mod) decls) |]
  where
    noUsing : Decl -> Bool
    noUsing (MkUsing {}) = False
    noUsing (MkMutual _ decls) = all noUsing decls
    noUsing _ = True
qualifyDecl prog mod (MkUsing ann names nums) = EitherReaderSt.do
  qualified <- for names $ \(ann, name) =>
    qualifyVarId prog mod [] ann name False
  contramap (modifyContext qualified) $ EitherReaderSt.do
    pure (!read, [])

export
qualifyDecls : Program
            -> Module
            -> DisambiguationContext
            -> List Decl
            -> EitherSt CompilerError (SnocList SemanticToken) (List Decl)
qualifyDecls prog mod ctx [] = EitherSt.pure []
qualifyDecls prog mod ctx (decl :: decls) = EitherSt.do
  (ctx, decl) <- qualifyDecl prog mod decl ctx
  (decl ++) <$> qualifyDecls prog mod ctx decls

qualifyModule : Program -> Module -> EitherSt CompilerError (SnocList SemanticToken) Module
qualifyModule prog mod = EitherSt.do
  decls' <- qualifyDecls prog mod empty mod.decls  -- the empty here is a DisambiguationContext
  pure $ {decls := decls'} mod

combineQualifiedModules : List Module -> Module
combineQualifiedModules moduleList =
  let combinedDecls   = concatMap (.decls) moduleList in
  let moduleNamespace = compModuleNamespace in
  MkModule emptyAnn moduleNamespace [] combinedDecls

export
qualify : Program -> EitherSt CompilerError (SnocList SemanticToken) Program
qualify prog = EitherSt.do
  modules' <- traverse (qualifyModule prog) prog.modules
  let compModule = combineQualifiedModules modules'
  let newModules = compModule :: prog.modules
  pure $ {modules := newModules} prog
