
module LambdaMachine.Check

import LambdaMachine.Compile.Errors
import Data.List
import Data.List1
import Data.SortedSet
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import Lib.Id
import Lib.Other

%default covering

record CheckState where
  constructor MkCheckState
  checkTypes : SortedSet Id
  checkFunctions : SortedSet Id

export
emptyCheckState : CheckState
emptyCheckState = MkCheckState empty empty

mutual
  partial
  checkLetBinding : (CheckState, List CompilerWarning, Maybe Id) -> Binding ->  (CheckState, List CompilerWarning, Maybe Id)
  checkLetBinding (check,warnings, last) (MkBind ann varId _ term) =
    let warnings' = if last == Just varId
                      then warnings
                      else if contains varId check.checkFunctions
                                then (ShadowLocal ann varId) :: warnings
                                else warnings
        check' = {checkFunctions $= insert varId} check
        (check'',warnings'',_) = checkTerm (check',warnings', Nothing) term
    in (check'',warnings'', Just varId)

  partial
  checkTerm : (CheckState, List CompilerWarning, Maybe Id) -> Tm ->  (CheckState, List CompilerWarning, Maybe Id)
  checkTerm acc (TmAbs _ _ tm) = checkTerm acc tm
  checkTerm acc (TmApp _ tm1 tm2) =
    let acc' = checkTerm acc tm1
    in  checkTerm acc' tm2
  checkTerm (check,warnings, last) (TmLet _ bindings tm) =
    let acc = foldl checkLetBinding (check,warnings, last) bindings
        (check',warnings', _) = checkTerm acc tm
    in  (check, warnings', Nothing)
  checkTerm acc (TmIf _ t1 t2 t3) =
    let acc' = checkTerm acc t1
        acc'' = checkTerm acc' t2
    in  checkTerm acc'' t3
  checkTerm acc (TmCase _ tm cases) =
    let acc' = checkTerm acc tm
    in  foldl (\accI, (MkCase ann pattern tm) => checkTerm accI tm) acc' cases
  checkTerm acc _ = acc

partial
checkDecl : (CheckState, List CompilerWarning, Maybe Id) -> Decl -> (CheckState, List CompilerWarning, Maybe Id)
checkDecl (check,warnings, _) (MkUsing {}) = error "checkDecl(MkUsing)"
checkDecl (check, warnings, _) (MkFuncType _ varId _) =
  (check, warnings, Just varId)
checkDecl (check,warnings, _) (MkData _ (MkDataDecl ann typeId _ constrs)) =
    let condW = if contains typeId (checkTypes check)
              then Just (ShadowGlobal ann typeId)
              else Nothing
        cws = mapMaybe (\(MkConstr _ cid _) => if contains cid check.checkFunctions
                                                  then Just (ShadowGlobal ann cid)
                                                  else Nothing) constrs
        check' =  {checkTypes $= insert typeId} check
        check'' = foldl foldFunc check' constrs
    in case condW of
          Just w => (check'', w :: (cws ++ warnings), Nothing)
          Nothing => (check'', cws ++ warnings, Nothing)
  where
    foldFunc : CheckState -> Constr -> CheckState
    foldFunc ch (MkConstr _ cid _) =   {checkFunctions $= insert cid} ch
checkDecl (check,warnings, last) (MkFunc _ _ _ (MkBind ann varId lhs term)) =
  let warnings' = if last == Just varId
                    then warnings
                    else if contains varId check.checkFunctions
                              then (ShadowGlobal ann varId) :: warnings
                              else warnings
      check' =   {checkFunctions $= insert varId} check
      (check'',warnings'',_) = checkTerm (check',warnings', Nothing) term
  in (check'',warnings'', Just varId)
checkDecl (check, warnings, last) (MkMutual _ []) = (check, warnings, last)
checkDecl (check, warnings, last) (MkMutual ann (decl :: decls)) =
  let (check, warnings, last) = checkDecl (check, warnings, last) decl
    in checkDecl (check, warnings, last) (MkMutual ann decls)

hasFuncDecl : Id -> List Decl -> Bool
hasFuncDecl varId [] = False
hasFuncDecl varId (MkFunc _ _ _ (MkBind _ x _ _) :: xs) = x == varId || hasFuncDecl varId xs
hasFuncDecl varId (MkMutual _ ds :: xs) = hasFuncDecl varId ds || hasFuncDecl varId xs
hasFuncDecl varId (_ :: xs) = hasFuncDecl varId xs

partial
checkModule : Module -> Namespace -> List CompilerWarning
checkModule mod mainModuleName =
  let (check, res, _) = foldl checkDecl (emptyCheckState, [], Nothing) mod.decls
      mainId          = withQualifiers mainModuleName (MkId "main")
      mainMissing     = not $ contains mainId check.checkFunctions
      orphans         = mapMaybe (\case
                          MkFuncType ann varId _ =>
                            if hasFuncDecl varId mod.decls
                              then Nothing
                              else Just (UnmatchedForwardDecl ann varId)
                          _ => Nothing) mod.decls
      allWarnings     = reverse res ++ orphans
  in if mainMissing then NoMain :: allWarnings else allWarnings

export partial
check : Program -> List CompilerWarning
check prog = concatMap (\mod => if mod.name == compModuleNamespace
                                  then checkModule mod prog.mainModuleName
                                  else []) prog.modules
