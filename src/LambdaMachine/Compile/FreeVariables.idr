module LambdaMachine.Compile.FreeVariables

import Data.List
import Data.List1
import Data.Maybe
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import Lib.Id
import Lib.Other
import Lib.Pretty
import Text.PrettyPrint.Prettyprinter

-- finds the Bindings of a Func even when 'hidden' in a MkMutual block.
-- Assume Func occurs only in one mutual block
export
findFuncInDecls : Id -> List Decl -> List Binding
findFuncInDecls id [] =  []
findFuncInDecls id ((MkFunc _ _ _ binding@(MkBind _ varId _ _)) :: xs) = case varId == id of
                     True =>  binding :: findFuncInDecls id xs
                     False => findFuncInDecls id xs
findFuncInDecls id (MkFuncType {} :: xs) = findFuncInDecls id xs
findFuncInDecls id ((MkData _ _) :: xs) = findFuncInDecls id xs
findFuncInDecls id ((MkMutual _ decls) :: xs) = findFuncInDecls id decls ++ findFuncInDecls id xs
findFuncInDecls id (MkUsing {} :: xs) = findFuncInDecls id xs

findFuncInImportsRec :
     Id
  -> Program
  -> (toSearch: List Import)
  -> (alreadySearched: List Import)
  -> (accu: List (Module, Binding))
  -> List (Module, Binding)
findFuncInImportsRec id program [] _ accu = accu
findFuncInImportsRec id program (currentSearch::rest) alreadySearched accu =
  if elem currentSearch alreadySearched
      then findFuncInImportsRec id program rest alreadySearched accu
      else
        case getModule program (getNamespace currentSearch) of
          Nothing => findFuncInImportsRec id program rest (currentSearch :: alreadySearched) accu
          Just mod =>
            let modDecls = map (\d => (mod, d)) $ findFuncInDecls id mod.decls
            in findFuncInImportsRec id program (mod.imports ++ rest) (currentSearch :: alreadySearched) (modDecls ++ accu)

-- Find a fuction or a constructor in a decl, where you might need to path through
export
findFuncInImports : Program -> Module -> Id -> List (Module, Binding)
findFuncInImports program mod id =
    case splitQualified id of
      ([],id) => -- find an unqualified id
              case findFuncInDecls (MkId id) mod.decls of
                []       => reverse $ findFuncInImportsRec (MkId id) program mod.imports [] []
                binds    => map (\d => (mod,d)) binds
      (hd::tl,id) => -- find an qualified id
                case getModule program (MkNamespace (fromJust (fromList (hd::tl)))) of
                  Nothing   => []
                  Just mod' => map (\d => (mod',d)) $ findFuncInDecls (MkId id) mod'.decls

-----------------------

findConstrInDecls : Id -> List Decl -> List DataDecl
findConstrInDecls id [] =  []
findConstrInDecls id (MkFunc _ _ _ binding@(MkBind _ varId _ _) :: xs) = findConstrInDecls id xs
findConstrInDecls id (MkData _ dd@(MkDataDecl ann typeId typeVarIds constrs) :: xs) = case or (map findInConstr constrs) of
                             True => dd :: findConstrInDecls id xs
                             False => findConstrInDecls id xs
                  where findInConstr : Constr -> Lazy Bool
                        findInConstr (MkConstr ann constrId typeExprs) = constrId == id
findConstrInDecls id (MkFuncType {} :: xs) = findConstrInDecls id xs
findConstrInDecls id (MkMutual _ inner :: more) = findConstrInDecls id inner ++ findConstrInDecls id more
findConstrInDecls id (MkUsing {} :: xs) = findConstrInDecls id xs

findConstrInImportsRec :
     Id
  -> Program
  -> (toSearch: List Import)
  -> (alreadySearched: List Import)
  -> (accu: List (Module, DataDecl))
  -> List (Module, DataDecl)
findConstrInImportsRec id program [] _ accu = accu
findConstrInImportsRec id program (currentSearch::rest) alreadySearched accu =
    if elem currentSearch alreadySearched
        then findConstrInImportsRec id program rest alreadySearched accu
        else
          case getModule program (getNamespace currentSearch) of
            Nothing => findConstrInImportsRec id program rest (currentSearch :: alreadySearched) accu
            Just mod =>
              let modDecls = map (\d => (mod, d)) $ findConstrInDecls id mod.decls
              in findConstrInImportsRec id program (mod.imports ++ rest) (currentSearch :: alreadySearched)  (modDecls ++ accu)

-- Find a fuction or a constructor in a decl, where you mightfindConstrInDecls need to path through
export
findConstrInImports : Program -> Module -> Id -> List (Module, DataDecl)
findConstrInImports program mod id =
    case splitQualified id of
      ([],id) => -- find an unqualified id
              case findConstrInDecls (MkId id) mod.decls of
                []       => let res = findConstrInImportsRec (MkId id) program mod.imports [] []
                            in res
                binds    => map (\d => (mod,d)) binds
      (hd::tl,id) => -- find an qualified id
                case getModule program (MkNamespace (fromJust (fromList (hd::tl)))) of
                  Nothing   => []
                  Just mod' => map (\d => (mod',d)) $ findConstrInDecls (MkId id) mod'.decls

-----------------------

findTypeInDecls : Id -> List Decl -> List DataDecl
findTypeInDecls id [] =  []
findTypeInDecls id (MkFunc _ _ _ binding@(MkBind _ varId _ _) :: xs) = findTypeInDecls id xs
findTypeInDecls id (MkData _ dd@(MkDataDecl ann typeId typeVarIds constrs) :: xs) = case typeId == id of
                         True => dd :: findTypeInDecls id xs
                         False => findTypeInDecls id xs
findTypeInDecls id (MkFuncType {} :: xs) = findTypeInDecls id xs
findTypeInDecls id (MkMutual _ inner :: more) =
  findTypeInDecls id inner ++ findTypeInDecls id more
findTypeInDecls id (MkUsing {} :: xs) = findTypeInDecls id xs


findTypeInImportsRec :
     Id
  -> Program
  -> (toSearch: List Import)
  -> (alreadySearched: List Import)
  -> (accu: List (Module, DataDecl))
  -> List (Module, DataDecl)
findTypeInImportsRec id program [] _ accu = accu
findTypeInImportsRec id program (currentSearch::rest) alreadySearched accu =
    if elem currentSearch alreadySearched
        then findTypeInImportsRec id program rest alreadySearched accu
        else
          case getModule program (getNamespace currentSearch) of
            Nothing => findTypeInImportsRec id program rest (currentSearch :: alreadySearched) accu
            Just mod =>
              let modDecls = map (\d => (mod, d)) $ findTypeInDecls id mod.decls
              in findTypeInImportsRec id program (mod.imports ++ rest) (currentSearch :: alreadySearched)  (modDecls ++ accu)


export
findTypeInImports : Program -> Module -> Id -> List (Module, DataDecl)
findTypeInImports program mod id =
    case splitQualified id of
      ([],id) => -- find an unqualified id
              case findTypeInDecls (MkId id) mod.decls of
                []       => let res = findTypeInImportsRec (MkId id) program mod.imports [] []
                            in res
                binds    => map (\d => (mod,d)) binds
      (hd::tl,id) => -- find an qualified id
                case getModule program (MkNamespace (fromJust (fromList (hd::tl)))) of
                  Nothing   => []
                  Just mod' => map (\d => (mod',d)) $ findTypeInDecls (MkId id) mod'.decls

export
getMainModule : Program -> Maybe Module
getMainModule prog =
    case filter (\mod => mod.name == prog.mainModuleName) prog.modules of
      [mainModule] => Just mainModule
      _ => Nothing

export
showPrettyCompModule : Program -> String
showPrettyCompModule prog =
   case getCompModule prog of
      Nothing => "Missing compiler module"
      Just m  => showPretty m

mutual
  export
  freeVariables : List Id -> Tm -> List Id
  freeVariables bound (TmVar _ varId) =
     if elem varId bound
     || varId == "Internal.Async.await" -- Builtin construct
     then
       []
     else [varId]
  freeVariables bound (TmHole _ holeId) = []
  freeVariables bound (TmAbs _ pattern tm) =
    let vars = allPatternVars pattern
        newBounds = vars \\ bound
    in freeVariables (bound ++ newBounds) tm
  freeVariables bound (TmApp _ tml tmr) = freeVariables bound tml ++ freeVariables bound tmr
  freeVariables bound (TmLet _ bindings tm) =
    let (bound', fv) = foldl freeVariablesBinding (bound, []) bindings
    in fv ++ freeVariables bound' tm
  freeVariables bound (TmIf _ tmc tmp tmn) =
    freeVariables bound tmc ++ freeVariables bound tmp ++ freeVariables bound tmn
  freeVariables bound (TmConstr _ _ _ _) = []
  freeVariables bound (TmCase _ tm caseExpressions) =
    let fv1 = freeVariables bound tm
        fv2 = concatMap (freeVariablesCase bound) caseExpressions
    in fv1 ++ fv2
  freeVariables bound (TmLiteral _ _ _) = []
  freeVariables bound (TmPrim _ _) = []
  freeVariables bound (TmTuple _ tuple) = freeVariablesTuple bound tuple
  freeVariables bound (TmSelect _ _) = []
  freeVariables bound (TmArray _ array) = freeVariablesArray bound array
  freeVariables bound (TmPick _ _) = []
  freeVariables bound (TmAmbiguous _ _) = []
  freeVariables bound (TmUsing _ _ _ scope) = freeVariables bound scope
  freeVariables bound (TmDo _ block) = freeVariablesDoBlock bound block
  freeVariables bound (TmIdiom _ tm) = freeVariables bound tm
  freeVariables bound (TmBang _ tm) = freeVariables bound tm

  freeVariablesDoClause : List Id -> DoClause -> List Id
  freeVariablesDoClause bound (DoBinder ann x t) = freeVariables bound (TmAbs ann (PatternVar ann x) t)
  freeVariablesDoClause bound (DoLet ann x t) = freeVariables bound (TmAbs ann (PatternVar ann x) t)
  freeVariablesDoClause bound (DoExpr _ t) = freeVariables bound t

  freeVariablesDoClauses : List Id -> List DoClause -> List Id
  freeVariablesDoClauses bound [] = []
  freeVariablesDoClauses bound (clause :: clauses) =
    freeVariablesDoClause bound clause ++ freeVariablesDoClauses (bound ++ boundVariablesDoClause clause) clauses

  boundVariablesDoClause : DoClause -> List Id
  boundVariablesDoClause (DoExpr {}) = []
  boundVariablesDoClause (DoBinder _ x _) = [x]
  boundVariablesDoClause (DoLet _ x _) = [x]

  boundVariablesDoClauses : List DoClause -> List Id
  boundVariablesDoClauses init = concat (map boundVariablesDoClause init)

  freeVariablesDoBlock : List Id -> DoBlock -> List Id
  freeVariablesDoBlock bound block@(MkDoBlock _ init (_, last)) =
    freeVariablesDoClauses bound init ++ freeVariables (bound ++ boundVariablesDoClauses init) last

  freeVariablesTuple : List Id -> LMTuple -> List Id
  freeVariablesTuple bound MkLMUnit = []
  freeVariablesTuple bound (MkLMTuple tm rest) = freeVariables bound tm ++ freeVariablesTuple bound rest

  freeVariablesArray : List Id -> LMArray -> List Id
  freeVariablesArray bound MkLMEmpty = []
  freeVariablesArray bound (MkLMArray tm rest) = freeVariables bound tm ++ freeVariablesArray bound rest

  export
  freeVariablesCase : List Id -> CaseExpression -> List Id
  freeVariablesCase bound (MkCase _ pattern tm) = assert_total $
    let vars = allPatternVars pattern
        newBounds = vars \\ bound
    in freeVariables (bound ++ newBounds) tm

  export
  freeVariablesBinding : (List Id, List Id) -> Binding -> (List Id, List Id)
  freeVariablesBinding (bound, freeVars) (MkBind _ varId patterns tm) = assert_total $
    let vars = varId :: concatMap allPatternVars patterns
        newBounds = vars \\ bound
        newFree = freeVariables (bound ++ newBounds) tm
    in (varId :: bound, freeVars ++ newFree)

export
freeVariablesModule : Program -> Module -> List Id
freeVariablesModule prog mod =
    let (bound', fv) = foldl freeVariablesDecls ([], []) mod.decls
    in case fv of
         [] => []
         (hd :: tl) => filter filterImported (hd :: tl)
  where
    filterImported : Id -> Bool
    filterImported id =
      if isUppercaseId id
          then null (findConstrInImports prog mod id)
          else null (findFuncInImports prog mod id)

    freeVariablesDecls : (List Id, List Id) -> Decl -> (List Id, List Id)
    freeVariablesDecls (bound, freeVars) (MkData _ (MkDataDecl _ _ _ constrs)) =
      let cids = map getConstrId constrs
      in (bound ++ cids, freeVars)
    freeVariablesDecls (bound, freeVars) (MkFunc _ _ _ (MkBind _ varId patterns tm)) =
      let vars = varId :: concatMap allPatternVars patterns
          newBounds = vars \\ bound
          newFree = freeVariables (bound ++ newBounds) tm
      in (varId :: bound, freeVars ++ newFree)
    freeVariablesDecls (bound, freeVars) (MkFuncType _ varId _) = (varId :: bound, freeVars)
    freeVariablesDecls (bound, freeVars) (MkUsing {}) = (bound, freeVars)
    freeVariablesDecls (bound, freeVars) (MkMutual ann [] ) = (bound, freeVars)
    freeVariablesDecls (bound, freeVars) (MkMutual ann (decl :: decls) ) =
      let (bound, freeVars) = freeVariablesDecls (bound, freeVars) decl
      in  freeVariablesDecls (bound, freeVars) (MkMutual ann decls)

export
freeVariablesProg : Program -> List Id
freeVariablesProg prog = freeVariablesModule prog (fromMaybe (error "No COMP module") $ getCompModule prog)
