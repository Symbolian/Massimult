
module LambdaMachine.Compile.Reliteral

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap

import LambdaMachine.Annotation
import LambdaMachine.Check
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types

import Lib.Id
import Lib.Other
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default covering

replaceFunc : List (TypeVarId, Ty) -> Ty -> Ty
replaceFunc replacements (TVar ann2 vid r) =
    case filter (\(varIdI,t2) => varIdI == vid) replacements of
        [(_,replace)] => replace
        _ => (TVar ann2 vid r)
replaceFunc replacements ty = ty

||| Replace typeVars with Types in a type expression
export
replaceTypevars : (replacements : List (TypeVarId, Ty)) -> (typeExpression: Ty) -> Ty
replaceTypevars replacements (TCon ann tid vars) =
    let vars' = map (replaceFunc replacements) vars
    in (TCon ann tid vars')
replaceTypevars replacements (TVar ann tid r) = replaceFunc replacements (TVar ann tid r)
replaceTypevars replacements t@(TArrow ann l r) = t

hasConstrIndex : Nat -> Maybe Nat -> Bool
hasConstrIndex expected (Just actual) = expected == actual
hasConstrIndex _ Nothing = False

isConstructorId : Id -> Bool
isConstructorId ident =
  case unpack (getUnqualified ident) of
    [] => False
    (c :: _) => isUpper c

||| Constructors per result type in canonical (sorted) order, built once per
||| recovery instead of once per constructor node of the result.
ConstructorTable : Type
ConstructorTable = SortedMap TypeId (List ConstrId)

constructorTable : TypeEnv -> ConstructorTable
constructorTable env = map sort (foldl add SortedMap.empty (keys (schemes env)))
  where
    add : ConstructorTable -> ConstrId -> ConstructorTable
    add acc cid =
      if isConstructorId cid
        then case findType env cid of
               Just ty => case getResultType ty of
                            TCon _ tid _ => SortedMap.insert tid (cid :: fromMaybe [] (SortedMap.lookup tid acc)) acc
                            _ => acc
               Nothing => acc
        else acc

constructorIdForTypeIndex : ConstructorTable -> TypeId -> Nat -> Maybe ConstrId
constructorIdForTypeIndex tbl tid idx = nth idx (fromMaybe [] (SortedMap.lookup tid tbl))
  where
    nth : Nat -> List a -> Maybe a
    nth Z (x :: xs) = Just x
    nth (S k) (x :: xs) = nth k xs
    nth _ [] = Nothing

intFromNatTerm : Tm -> Either CompilerError Integer
intFromNatTerm o@(TmConstr _ id idx _) =
                                    if hasConstrIndex 1 idx || getUnqualified id == "Z"
                                    then pure 0
                                    else Left (MalformedNat o)
intFromNatTerm o@(TmApp _ (TmConstr _ id idx _) rest) = if hasConstrIndex 0 idx || getUnqualified id == "S"
                                                      then do
                                                        rest' <- intFromNatTerm rest
                                                        pure $ 1 + rest'
                                                      else Left (MalformedNat o)
intFromNatTerm other = Left (MalformedNat other)

intFromBinPosTerm : Tm -> Either CompilerError Integer
intFromBinPosTerm o@(TmConstr _ id idx _) =
  if hasConstrIndex 2 idx || getUnqualified id == "U"
    then  pure 1
    else Left (MalformedNat o)
intFromBinPosTerm o@(TmApp _ (TmConstr _ id idx _) rest) = do
    rest' <- intFromBinPosTerm rest
    if hasConstrIndex 1 idx || getUnqualified id == "O"
      then pure $ shiftL rest' 1
      else if hasConstrIndex 0 idx || getUnqualified id == "I"
        then pure $ shiftL rest' 1 .|. 1
        else Left (MalformedNat o)
intFromBinPosTerm other = Left (MalformedNat other)

intFromBinNatTerm : Tm -> Either CompilerError Integer
intFromBinNatTerm o@(TmConstr _ id idx _) =
  if hasConstrIndex 1 idx || getUnqualified id == "Zero'"
    then  pure 0
    else Left (MalformedNat o)
intFromBinNatTerm o@(TmApp _ (TmConstr _ id idx _) rest) = do
    num <- intFromBinPosTerm rest
    if hasConstrIndex 0 idx || getUnqualified id == "Pos'"
      then pure num
      else Left (MalformedNat o)
intFromBinNatTerm other = Left (MalformedNat other)

intFromBinIntTerm : Tm -> Either CompilerError Integer
intFromBinIntTerm o@(TmConstr _ id idx _) =
  if hasConstrIndex 2 idx || getUnqualified id == "Zero"
    then  pure 0
    else Left (MalformedNat o)
intFromBinIntTerm o@(TmApp _ (TmConstr _ id idx _) rest) = do
    num <- intFromBinPosTerm rest
    if hasConstrIndex 1 idx || getUnqualified id == "Pos"
      then pure num
      else if hasConstrIndex 0 idx || getUnqualified id == "Neg"
        then pure (- num)
        else Left (MalformedNat o)
intFromBinIntTerm other = Left (MalformedNat other)

intFromTernaryTerm : Tm -> Either CompilerError Integer
intFromTernaryTerm o@(TmConstr _ id idx _) =
  if hasConstrIndex 3 idx || getUnqualified id == "X"
    then pure 0
    else Left (MalformedNat o)
intFromTernaryTerm o@(TmApp _ (TmConstr _ id idx _) rest) = do
  rest' <- intFromTernaryTerm rest
  if hasConstrIndex 0 idx || getUnqualified id == "N"
    then pure (3 * rest' - 1)
    else if hasConstrIndex 1 idx || getUnqualified id == "O"
      then pure (3 * rest')
      else if hasConstrIndex 2 idx || getUnqualified id == "P"
        then pure (3 * rest' + 1)
        else Left (MalformedNat o)
intFromTernaryTerm other = Left (MalformedNat other)

getLeftConstAndArgs : List Tm -> Tm -> Either CompilerError (Maybe (ConstrId, Maybe Nat, List Tm))
getLeftConstAndArgs acc (TmApp _ l r) = getLeftConstAndArgs (r :: acc) l
getLeftConstAndArgs acc (TmTuple _ tuple) = pure Nothing
getLeftConstAndArgs acc (TmArray _ array) = pure Nothing
getLeftConstAndArgs acc (TmConstr _ constrId idx _) = pure $ Just (constrId, idx, acc)
getLeftConstAndArgs acc tm = Left (LiteralReconstructionError tm)

mutual
  reliterateWith : ConstructorTable -> TypeEnv -> Tm -> Ty -> Either CompilerError Tm
  reliterateWith tbl tenv (TmTuple ann tuple) (TCon _ (MkId "Internal.Array") [t]) = do
      res <- reliterateArray tbl tenv (LMTupleToLMArray tuple) t
      pure (TmArray ann res)
  reliterateWith tbl tenv (TmTuple ann tuple) ty = do
      res <- reliterateTuple tbl tenv tuple ty
      pure (TmTuple ann res)
  reliterateWith tbl tenv (TmArray ann array) (TCon _ (MkId "Internal.Array") [t]) = do
      res <- reliterateArray tbl tenv array t
      pure (TmArray ann res)
  reliterateWith tbl tenv (TmArray ann array) ty = do
      res <- reliterateArray tbl tenv array ty
      pure (TmArray ann res)
  -- Machine primitives are already the value; just show them as a literal.
  reliterateWith tbl tenv (TmPrim ann (MkPrimInt i)) _ =
      pure (TmLiteral emptyAnn (MkInt i) emptyLid)
  reliterateWith tbl tenv (TmPrim ann (MkPrimDouble d)) _ =
      pure (TmLiteral emptyAnn (MkDouble d) emptyLid)
  reliterateWith tbl tenv (TmPrim ann (MkPrimStr s)) _ =
      pure (TmLiteral emptyAnn (MkStr s) emptyLid)
  reliterateWith tbl tenv tm@(TmPrim ann MkPrimWorld) _ = pure tm
  -- A port, socket or IOArray handle is meaningless outside the evaluating process.
  reliterateWith tbl tenv tm@(TmPrim ann (MkPrimPort _)) _ = Left (LiteralReconstructionError tm)
  reliterateWith tbl tenv tm@(TmPrim ann (MkPrimSocket _)) _ = Left (LiteralReconstructionError tm)
  reliterateWith tbl tenv tm@(TmPrim ann (MkPrimIOArray _ _)) _ = Left (LiteralReconstructionError tm)
  reliterateWith tbl tenv tm@(TmPrim ann (MkPrimSTWorld _)) _ = Left (LiteralReconstructionError tm)
  reliterateWith tbl tenv tm (TCon _ tid typeArgs) =
    case tm of
      _ =>  case getUnqualified tid of
              "Nat" => do
                i <- intFromNatTerm tm
                pure (TmLiteral emptyAnn (MkInt i) emptyLid)
              "BinPos" => do
                i <- intFromBinPosTerm tm
                pure (TmLiteral emptyAnn (MkInt i) emptyLid)
              "BinNat" => do
                i <- intFromBinNatTerm tm
                pure (TmLiteral emptyAnn (MkInt i) emptyLid)
              "BinInt" => do
                i <- intFromBinIntTerm tm
                pure (TmLiteral emptyAnn (MkInt i) emptyLid)
              "Ternary" => do
                i <- intFromTernaryTerm tm
                pure (TmLiteral emptyAnn (MkInt i) emptyLid)
          -- ... insert other literals here
              other => do -- Recursive case
                    case getLeftConstAndArgs [] tm of
                      Right (Just (constrId, mbIdx, argList)) => do
                        let resolvedConstrId =
                              case mbIdx of
                                Just idx =>
                                  case constructorIdForTypeIndex tbl tid idx of
                                    Just cid => cid
                                    Nothing => constrId
                                Nothing => constrId
                        constructorType <- case findType tenv resolvedConstrId of
                                              Just ty => pure ty
                                              Nothing => Left (TypeMissing resolvedConstrId)
                        typeVars <- case typeVarsFor tenv tid of
                                      Just tv => pure tv
                                      Nothing => Left (KindMissing tid)
                        let replacements = zip typeVars typeArgs
                        let constrArgTypes = getArgTypeList constructorType
                        let constrArgTypes' = map (replaceTypevars replacements) constrArgTypes
                        if length constrArgTypes' == length argList
                          then do
                            argList' <- traverse (\(tmi,tyi) => assert_total (reliterateWith tbl tenv tmi tyi)) (zip argList constrArgTypes')
                            pure (foldl (TmApp emptyAnn) (TmConstr emptyAnn resolvedConstrId Nothing Nothing) argList')
                          else Left (OtherError emptyAnn ("Reliteral arity mismatch for "
                                        ++ show resolvedConstrId ++ " at type " ++ show tid
                                        ++ ": expected " ++ show (length constrArgTypes')
                                        ++ " args but got " ++ show (length argList)))
                      Right _ => pure tm
                      Left _ =>  Left (LiteralReconstructionError tm)
  reliterateWith tbl tenv tm other = pure tm

  reliterateTuple : ConstructorTable -> TypeEnv -> LMTuple -> Ty -> Either CompilerError LMTuple
  reliterateTuple tbl tenv MkLMUnit _ = pure MkLMUnit
           --reliterateTuple tbl tenv lmt ty =   --pure lmt --assert_total $ trace (show lmt) $ pure lmt   reliterateTuple tbl tenv MkLMUnit _ = pure MkLMUnit
  reliterateTuple tbl tenv lmt@(MkLMTuple tm rest) (TCon ann (MkId "Internal.Tuple") [t1, t2]) = do
            --assert_total $ trace (show lmt) $
            --do
      tm' <- reliterateWith tbl tenv tm t1
      rest' <- reliterateTuple tbl tenv rest t2
      pure (MkLMTuple tm' rest')
  --reliterateTuple tbl tenv lmt@(MkLMTuple tm rest) ty = assert_total $ reliterateTuple tbl tenv lmt (TCon ann (MkId "Data.Tuple.Tuple") [t1, t2])
  reliterateTuple tbl tenv tm ty = assert_total $ error ("Reliteral>>reliterateTuple: impossible \n" ++ ("show ty") ++ "\n" ++ ("show tm") )


  -- every element of an Array a has the one type a
  reliterateArray : ConstructorTable -> TypeEnv -> LMArray -> Ty -> Either CompilerError LMArray
  reliterateArray tbl tenv MkLMEmpty _ = pure MkLMEmpty
  reliterateArray tbl tenv (MkLMArray tm rest) (TCon ann (MkId "Internal.Array") [t1]) = do
      tm' <- reliterateWith tbl tenv tm t1
      rest' <- reliterateArray tbl tenv rest (TCon ann (MkId "Internal.Array") [t1])
      pure (MkLMArray tm' rest')
  reliterateArray tbl tenv (MkLMArray tm rest) t1 = do
      tm' <- reliterateWith tbl tenv tm t1
      rest' <- reliterateArray tbl tenv rest t1
      pure (MkLMArray tm' rest')

export
reliterate : TypeEnv -> Tm -> Ty -> Either CompilerError Tm
reliterate tenv = reliterateWith (constructorTable tenv) tenv
