module NamedDump

import Compiler.Common
import Core.CompileExpr
import Core.FC
import Core.Name
import Core.TT
import Data.List
import Data.Vect

%default covering

pad : Nat -> String
pad depth = pack (replicate (depth * 2) ' ')

line : Nat -> String -> String
line depth text = pad depth ++ text ++ "\n"

maybeValue : Show a => Maybe a -> String
maybeValue Nothing = "Nothing"
maybeValue (Just value) = "Just " ++ show value

mapIndexed : (Nat -> a -> b) -> List a -> List b
mapIndexed function = go 0
  where
  go : Nat -> List a -> List b
  go index [] = []
  go index (value :: values) =
    function index value :: go (S index) values

mutual
  expressionReferences : NamedCExp -> List Name
  expressionReferences (NmLocal _ _) = []
  expressionReferences (NmRef _ name) = [name]
  expressionReferences (NmLam _ _ body) = expressionReferences body
  expressionReferences (NmLet _ _ value body) =
    expressionReferences value ++ expressionReferences body
  expressionReferences (NmApp _ function arguments) =
    expressionReferences function ++ concatMap expressionReferences arguments
  expressionReferences (NmCon _ name _ _ arguments) =
    name :: concatMap expressionReferences arguments
  expressionReferences (NmOp _ _ arguments) =
    concatMap expressionReferences (toList arguments)
  expressionReferences (NmExtPrim _ name arguments) =
    name :: concatMap expressionReferences arguments
  expressionReferences (NmForce _ _ body) = expressionReferences body
  expressionReferences (NmDelay _ _ body) = expressionReferences body
  expressionReferences (NmConCase _ scrutinee alternatives defaultCase) =
    expressionReferences scrutinee ++
    concatMap conAlternativeReferences alternatives ++
    maybeExpressionReferences defaultCase
  expressionReferences (NmConstCase _ scrutinee alternatives defaultCase) =
    expressionReferences scrutinee ++
    concatMap constAlternativeReferences alternatives ++
    maybeExpressionReferences defaultCase
  expressionReferences (NmPrimVal _ _) = []
  expressionReferences (NmErased _) = []
  expressionReferences (NmCrash _ _) = []

  conAlternativeReferences : NamedConAlt -> List Name
  conAlternativeReferences (MkNConAlt name _ _ _ body) =
    name :: expressionReferences body

  constAlternativeReferences : NamedConstAlt -> List Name
  constAlternativeReferences (MkNConstAlt _ body) =
    expressionReferences body

  maybeExpressionReferences : Maybe NamedCExp -> List Name
  maybeExpressionReferences Nothing = []
  maybeExpressionReferences (Just body) = expressionReferences body

definitionReferences : NamedDef -> List Name
definitionReferences (MkNmFun _ body) = expressionReferences body
definitionReferences (MkNmCon _ _ _) = []
definitionReferences (MkNmForeign _ _ _) = []
definitionReferences (MkNmError body) = expressionReferences body

findDefinition : Name -> List (Name, FC, NamedDef) -> Maybe NamedDef
findDefinition target [] = Nothing
findDefinition target ((name, _, definition) :: definitions) =
  if target == name
     then Just definition
     else findDefinition target definitions

-- Keep the transitive closure of definitions referenced by the entry
-- expression. Constructor names in values and case alternatives participate
-- in the same closure as function references.
export
reachableDefinitions : NamedCExp -> List (Name, FC, NamedDef) ->
                       List (Name, FC, NamedDef)
reachableDefinitions entry definitions =
  filter (\(name, _, _) => elem name reachable) definitions
  where
  visit : List Name -> List Name -> List Name
  visit [] visited = visited
  visit (name :: pending) visited =
    if elem name visited
       then visit pending visited
       else case findDefinition name definitions of
              Nothing => visit pending (name :: visited)
              Just definition =>
                visit (definitionReferences definition ++ pending)
                      (name :: visited)

  reachable : List Name
  reachable = visit (expressionReferences entry) []

mutual
  dumpExpressions : Nat -> List NamedCExp -> String
  dumpExpressions depth expressions = concat $ mapIndexed dump expressions
    where
    dump : Nat -> NamedCExp -> String
    dump index expression = line depth ("[" ++ show index ++ "]") ++
                            dumpExpression (S depth) expression

  export
  dumpExpression : Nat -> NamedCExp -> String
  dumpExpression depth (NmLocal _ name) =
    line depth ("NmLocal " ++ show name)
  dumpExpression depth (NmRef _ name) =
    line depth ("NmRef " ++ show name)
  dumpExpression depth (NmLam _ name body) =
    line depth ("NmLam " ++ show name) ++
    line (S depth) "body:" ++
    dumpExpression (depth + 2) body
  dumpExpression depth (NmLet _ name value body) =
    line depth ("NmLet " ++ show name) ++
    line (S depth) "value:" ++
    dumpExpression (depth + 2) value ++
    line (S depth) "body:" ++
    dumpExpression (depth + 2) body
  dumpExpression depth (NmApp _ function arguments) =
    line depth "NmApp" ++
    line (S depth) "function:" ++
    dumpExpression (depth + 2) function ++
    line (S depth) ("arguments (" ++ show (length arguments) ++ "):") ++
    dumpExpressions (depth + 2) arguments
  dumpExpression depth (NmCon _ name info tag arguments) =
    line depth ("NmCon " ++ show name ++
      " info=" ++ show info ++ " tag=" ++ maybeValue tag) ++
    line (S depth) ("arguments (" ++ show (length arguments) ++ "):") ++
    dumpExpressions (depth + 2) arguments
  dumpExpression depth (NmOp _ operation arguments) =
    line depth ("NmOp " ++ show operation) ++
    line (S depth) ("arguments (" ++ show (length arguments) ++ "):") ++
    dumpExpressions (depth + 2) (toList arguments)
  dumpExpression depth (NmExtPrim _ name arguments) =
    line depth ("NmExtPrim " ++ show name) ++
    line (S depth) ("arguments (" ++ show (length arguments) ++ "):") ++
    dumpExpressions (depth + 2) arguments
  dumpExpression depth (NmForce _ reason body) =
    line depth ("NmForce " ++ show reason) ++
    dumpExpression (S depth) body
  dumpExpression depth (NmDelay _ reason body) =
    line depth ("NmDelay " ++ show reason) ++
    dumpExpression (S depth) body
  dumpExpression depth (NmConCase _ scrutinee alternatives defaultCase) =
    line depth "NmConCase" ++
    line (S depth) "scrutinee:" ++
    dumpExpression (depth + 2) scrutinee ++
    line (S depth) ("alternatives (" ++ show (length alternatives) ++ "):") ++
    concat (mapIndexed (dumpConAlternative (depth + 2)) alternatives) ++
    dumpDefault (S depth) defaultCase
  dumpExpression depth (NmConstCase _ scrutinee alternatives defaultCase) =
    line depth "NmConstCase" ++
    line (S depth) "scrutinee:" ++
    dumpExpression (depth + 2) scrutinee ++
    line (S depth) ("alternatives (" ++ show (length alternatives) ++ "):") ++
    concat (mapIndexed (dumpConstAlternative (depth + 2)) alternatives) ++
    dumpDefault (S depth) defaultCase
  dumpExpression depth (NmPrimVal _ constant) =
    line depth ("NmPrimVal " ++ show constant)
  dumpExpression depth (NmErased _) =
    line depth "NmErased"
  dumpExpression depth (NmCrash _ message) =
    line depth ("NmCrash " ++ show message)

  dumpConAlternative : Nat -> Nat -> NamedConAlt -> String
  dumpConAlternative depth index (MkNConAlt name info tag arguments body) =
    line depth ("[" ++ show index ++ "] MkNConAlt " ++ show name ++
      " info=" ++ show info ++ " tag=" ++ maybeValue tag) ++
    line (S depth) ("binders: " ++ show arguments) ++
    line (S depth) "body:" ++
    dumpExpression (depth + 2) body

  dumpConstAlternative : Nat -> Nat -> NamedConstAlt -> String
  dumpConstAlternative depth index (MkNConstAlt constant body) =
    line depth ("[" ++ show index ++ "] MkNConstAlt " ++ show constant) ++
    line (S depth) "body:" ++
    dumpExpression (depth + 2) body

  dumpDefault : Nat -> Maybe NamedCExp -> String
  dumpDefault depth Nothing = line depth "default: Nothing"
  dumpDefault depth (Just body) =
    line depth "default: Just" ++ dumpExpression (S depth) body

dumpDefinition : Nat -> (Name, FC, NamedDef) -> String
dumpDefinition index (name, location, MkNmFun arguments body) =
  line 0 ("[" ++ show index ++ "] " ++ show name) ++
  line 1 ("source: " ++ show location) ++
  line 1 ("MkNmFun binders=" ++ show arguments) ++
  line 1 "body:" ++
  dumpExpression 2 body ++ "\n"
dumpDefinition index (name, location, MkNmCon tag arity newtypePosition) =
  line 0 ("[" ++ show index ++ "] " ++ show name) ++
  line 1 ("source: " ++ show location) ++
  line 1 ("MkNmCon tag=" ++ maybeValue tag ++
          " arity=" ++ show arity ++
          " newtypePosition=" ++ maybeValue newtypePosition) ++ "\n"
dumpDefinition index (name, location, MkNmForeign conventions arguments result) =
  line 0 ("[" ++ show index ++ "] " ++ show name) ++
  line 1 ("source: " ++ show location) ++
  line 1 ("MkNmForeign conventions=" ++ show conventions) ++
  line 2 ("arguments: " ++ show arguments) ++
  line 2 ("result: " ++ show result) ++ "\n"
dumpDefinition index (name, location, MkNmError body) =
  line 0 ("[" ++ show index ++ "] " ++ show name) ++
  line 1 ("source: " ++ show location) ++
  line 1 "MkNmError" ++
  line 1 "body:" ++
  dumpExpression 2 body ++ "\n"

export
dumpDefinitions : List (Name, FC, NamedDef) -> String
dumpDefinitions = concat . mapIndexed dumpDefinition

dumpExport : (Name, String) -> String
dumpExport (name, foreignName) = line 1 (show name ++ " => " ++ show foreignName)

export
sortDefinitions : List (Name, FC, NamedDef) -> List (Name, FC, NamedDef)
sortDefinitions =
  sortBy (\(left, _, _), (right, _, _) => compare left right)

export
dumpCompileDataParts : String -> CompileData ->
                       List (Name, FC, NamedDef) -> String
dumpCompileDataParts preamble compiled definitions =
  preamble ++
  "NamedCExp entry expression\n" ++
  "==========================\n" ++
  dumpExpression 0 (forget compiled.mainExpr) ++ "\n" ++
  "Exports (" ++ show (length compiled.exported) ++ ")\n" ++
  "=======\n" ++
  concat (map dumpExport compiled.exported) ++ "\n" ++
  "NamedDef definitions (" ++ show (length definitions) ++ ")\n" ++
  "====================\n" ++
  dumpDefinitions definitions

export
dumpCompileDataWith : (reachableOnly : Bool) -> CompileData -> String
dumpCompileDataWith reachableOnly compiled =
  dumpCompileDataParts "" compiled definitions
  where
  definitions : List (Name, FC, NamedDef)
  definitions = sortDefinitions
                  (if reachableOnly
                      then reachableDefinitions (forget compiled.mainExpr)
                                                compiled.namedDefs
                      else compiled.namedDefs)

export
dumpCompileData : CompileData -> String
dumpCompileData = dumpCompileDataWith True

export
dumpCompileDataAll : CompileData -> String
dumpCompileDataAll = dumpCompileDataWith False
