-- LambdaMachine.Types: Type inference for LambdaMachine

module LambdaMachine.InferTypes

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors

import LambdaBase.Prim
import Lib.Names
import LambdaMachine.Compile.Errors
import Data.Fin
import Data.List
import Data.SortedMap
import Data.SortedSet
import Data.Stream
import Data.String
import Data.Vect
import LambdaMachine.Compile.FreeVariables
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types
import LambdaMachine.Transform.NumberLiterals
import Lib.Control.EitherSt
import Lib.Id
import Lib.Other
import Lib.Pretty
import Lib.Directory
import Me.Russoul.Text.Range

import Text.PrettyPrint.Prettyprinter

%default covering

-- *** Infer types of terms

freshTy : InferM Ty
freshTy = EitherSt.do
  v <- fresh
  EitherSt.pure (TVar emptyAnn v False)

inferSelect : TypeEnv -> Nat -> InferM (Ty, Ty)
inferSelect env n = EitherSt.do
    [y, y'] <- fresh 2
    ty' <- inferSelectRec env n (TVar emptyAnn y False) (TVar emptyAnn y' False)
    pure (ty', TVar emptyAnn y False)
  where
    inferSelectRec : TypeEnv -> Nat -> Ty -> Ty -> InferM Ty
    inferSelectRec env 1 tyl tyr =
      EitherSt.pure (TCon emptyAnn (MkId "Internal.Tuple") [tyl, tyr])
    inferSelectRec env n tyl tyr = EitherSt.do
      v <- fresh
      inferSelectRec env (n `minus` 1) (TVar emptyAnn v False) (TCon emptyAnn (MkId "Internal.Tuple") [tyl, tyr])

correlate : LiteralId -> TypeVarId -> InferM ()
correlate lid ty = EitherSt.do
  st <- get
  put ({literalTypes $= insert lid ty } st)
  pure ()

recordType : Ann -> Ty -> InferM Ty
recordType ann ty = EitherSt.do
  ty <$ update {symbolTypes $= ((ann.file, toRange ann, ty) ::)}

||| `Control.ST.runST` is typed by a rule of its own: applied, its region is a
||| rigid variable made after the action is inferred, which may escape neither into the result
||| nor into a binder outside; bare or ambiguous it is refused; its rank-1 scheme is removed
||| once its own declaration is inferred, so no overload can pick it.
runSTId : Id
runSTId = MkId "Control.ST.runST"

-- runSTArray: runST's rule with the array's element type as the result
runSTArrayId : Id
runSTArrayId = MkId "Control.ST.runSTArray"

isRunST : Id -> Bool
isRunST x = x == runSTId || x == runSTArrayId

-- runST applied somewhere in the program: `freeVariablesProg` filters imported names, so it
-- never names runST once Control.ST is loaded; the occurrence in a comp declaration counts
usesRunST : Program -> Bool
usesRunST prog = case getCompModule prog of
  Just m => any usesIn m.decls
  Nothing => False
  where
    usesIn : Decl -> Bool
    usesIn (MkFunc _ _ _ (MkBind _ x _ tm)) = not (isRunST x) && any isRunST (freeVariables [] tm)
    usesIn (MkMutual _ ds) = any usesIn ds
    usesIn _ = False

stTypeId : Id
stTypeId = MkId "Control.ST.ST"

mutual
  ||| Infer the type of the term in the environment
  export
  infer : TypeEnv -> Tm -> InferM Ty
  infer env (TmVar ann x) =
    if isRunST x then throw (OtherError ann (getUnqualified x ++ " must be applied to its action"))
    else EitherSt.do lookupEnvScheme ann env x >>= recordType ann
  infer env (TmConstr ann x _ _) = EitherSt.do
    lookupEnvScheme ann env x >>= recordType ann
  infer env (TmHole ann x) = EitherSt.do
    recordType ann (TVar ann !fresh False)
  infer env (TmApp ann (TmSelect ann' 0) t) =
    throw (OtherError ann "'0: tuple positions count from 1")
  infer env (TmApp ann (TmSelect ann' n) t)  = do
    (expectedTupleTy, expectedProjTy) <- inferSelect env n
    actualTupleTy <- infer env t
    unify ann expectedTupleTy actualTupleTy
    recordType ann expectedProjTy
  infer env (TmApp ann (TmPick ann' n) t) =
    throw (OtherError ann "#k is retired: an array is indexed by tupleGet with a 0-based Int")
  infer env (TmSelect ann n) =
    throw (OtherError ann "TmSelect outside of application")
  infer env (TmPick ann n) =
    throw (OtherError ann "#k is retired: an array is indexed by tupleGet with a 0-based Int")
  infer env (TmLiteral ann literal litIdx) =
    case literal of
      MkInt _ => EitherSt.do
        freshTyIdx <- fresh
        correlate litIdx freshTyIdx
        setCandidates freshTyIdx numericLiteralTypes
        recordType ann (TVar ann freshTyIdx False)
      -- A Double literal is self-identifying (the dot), but still runs through
      -- the candidate machinery with a singleton set so `3.14 : Int` fails
      -- with a proper type error and unliterate finds it in literalTys.
      MkDouble _ => EitherSt.do
        freshTyIdx <- fresh
        correlate litIdx freshTyIdx
        setCandidates freshTyIdx [doubleType]
        recordType ann (TVar ann freshTyIdx False)
      -- Same singleton-candidate treatment as Double: `"x" : Int` fails with
      -- a proper type error and unliterate finds the literal in literalTys.
      MkStr _ => EitherSt.do
        freshTyIdx <- fresh
        correlate litIdx freshTyIdx
        setCandidates freshTyIdx [stringType]
        recordType ann (TVar ann freshTyIdx False)
      MkCrash _ => EitherSt.do
        freshTyIdx <- fresh
        correlate litIdx freshTyIdx
        recordType ann (TVar ann freshTyIdx False)
      MkUnitLit  => EitherSt.do
        recordType ann unitType
  infer env (TmAbs ann (PatternVar varann varId) tm) = EitherSt.do
    v <- fresh
    ty1 <- infer (extendSchemes env (varId, Forall [] !(recordType varann $ TVar ann v False))) tm
    recordType ann $ TArrow ann (TVar ann v False) ty1
  infer env t@(TmAbs ann p@(PatternConstr pann constr list) tm) = EitherSt.do
    let vars = allPatternVars p
    env' <- foldM
      (\env, vi => EitherSt.do
         pure $ extendSchemes env (vi, Forall [] (TVar ann !fresh False))
      )
      env
      vars
    ty1 <- inferPattern ann env' constr list
    ty2 <- infer env' tm
    recordType ann $ TArrow ann !(recordType pann ty1) ty2
  infer env (TmAbs ann (PatternTuple pann ps) tm) = EitherSt.do
    (env', patTy) <- inferPatternFull ann env (PatternTuple pann ps)
    ty2 <- infer env' tm
    recordType ann $ TArrow ann !(recordType pann patTy) ty2
  infer env (TmAbs ann (PatternArray pann ps) tm) = EitherSt.do
    (env', patTy) <- inferPatternFull ann env (PatternArray pann ps)
    ty2 <- infer env' tm
    recordType ann $ TArrow ann !(recordType pann patTy) ty2
  infer env (TmLet ann [] tm) = infer env tm
  infer env (TmLet ann (binding@(MkBind _ var _ _) :: bindings) tm) = EitherSt.do
    -- a local function's clauses are consecutive bindings of one name (Parser.letPartsToTm)
    let (clauses, rest) = span (\(MkBind _ v _ _) => v == var) bindings
    env' <- inferLet env var (binding :: clauses)
    infer env' (TmLet ann rest tm)
  infer env (TmApp ann f@(TmVar _ v) e) =
    if not (isRunST v) then inferApp env ann f e else EitherSt.do
      ty <- infer env e
      -- the skolem is made after e: no let inside e can generalise it; its name is outside
      -- the stream, since the substitution looks names up whatever their rigidity
      skName <- fresh
      let skId = MkId ("%" ++ skName.str)
          sk = TVar ann skId True
      a <- fresh
      let aTy = TVar ann a False
          who = getUnqualified v
      -- runSTArray: the action yields the region's array, the result is its frozen copy, so
      -- only the element type is checked
      unify ann ty (TCon ann stTypeId [sk, if v == runSTArrayId then stArrayTy sk aTy else aTy])
      subst <- get <&> subst
      if contains skId (ftvTy (applySubstTy subst aTy))
        then throw (OtherError ann (who ++ ": the result type mentions this " ++ who ++ "'s region; a reference or array cannot leave it"))
        else case find (\(_, sc) => contains skId (ftvScheme (applySubstScheme subst sc))) (Data.SortedMap.toList (schemes env)) of
          Just (b, _) => throw (OtherError ann (who ++ ": the region escapes into `" ++ getUnqualified b
                                                 ++ "` (bound outside this " ++ who ++ "); if `" ++ getUnqualified b
                                                 ++ "` is a recursive function without a type signature, give it one"))
          Nothing => recordType ann (if v == runSTArrayId then arrayTy aTy else aTy)
  infer env (TmApp ann tml tmr) = inferApp env ann tml tmr
  infer env (TmCase ann tm cases) = EitherSt.do
    v <- fresh
    t1 <- infer env tm
    tyc' <- foldM
      (\typeI, elem => inferCase env typeI elem)
      (TArrow ann t1 (TVar ann v False))
      cases
    recordType ann (TVar ann v False)
  infer env (TmTuple ann tuple) = EitherSt.do inferTuple env tuple >>= recordType ann
  infer env (TmArray ann array) = EitherSt.do inferArray env array >>= recordType ann
  infer env (TmAmbiguous ann names) =
    if any isRunST names
      then throw (OtherError ann ("runST is also defined in "
                   ++ concat (intersperse ", " (map (\n => concat (intersperse "." (fst (splitQualified n)))) (filter (/= runSTId) names)))
                   ++ "; write Control.ST.runST"))
    else EitherSt.do
    tv <- fresh
    update {overloadedSites $= insert ann tv}
    update {overloadedCands $= insert tv (ann, names)}
    recordType ann (TVar ann tv False)
  infer env (TmIf ann cond pos neg) = assert_total $ idris_crash "InferTypes.idr - ifs have been removed!"
  -- Primitive data carries its own type; no candidate set, so no ambiguity.
  infer env (TmPrim ann (MkPrimInt _)) = recordType ann intType
  infer env (TmPrim ann (MkPrimDouble _)) = recordType ann doubleType
  infer env (TmPrim ann MkPrimPlusDouble) = recordType ann (doubleType :=> doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimSubDouble) = recordType ann (doubleType :=> doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimMulDouble) = recordType ann (doubleType :=> doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimDivDouble) = recordType ann (doubleType :=> doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimEqDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimNeDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimLtDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimLeDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimGtDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimGeDouble) = recordType ann (doubleType :=> doubleType :=> boolType)
  infer env (TmPrim ann MkPrimIntToDouble) = recordType ann (intType :=> doubleType)
  infer env (TmPrim ann MkPrimDoubleToInt) = recordType ann (doubleType :=> intType)
  infer env (TmPrim ann MkPrimPlusInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimSubInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimMulInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimEqInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimNeInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimLtInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimLeInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimGtInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimGeInt) = recordType ann (intType :=> intType :=> boolType)
  infer env (TmPrim ann MkPrimQuotInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimRemInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimModInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimAndInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimOrInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimXorInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimShiftLInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimShiftRInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann MkPrimUShiftRInt) = recordType ann (intType :=> intType :=> intType)
  infer env (TmPrim ann (MkPrimStr _)) = recordType ann stringType
  -- the tuple operations, typed on the homogeneous Array a
  infer env (TmPrim ann MkPrimTupleLength) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType)
  infer env (TmPrim ann MkPrimTupleGet) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> a)
  infer env (TmPrim ann MkPrimTupleSlice) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> intType :=> arrayTy a)
  infer env (TmPrim ann MkPrimTupleSet) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> a :=> arrayTy a)
  infer env (TmPrim ann MkPrimTupleSetRange) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> arrayTy a :=> intType :=> intType :=> arrayTy a)
  infer env (TmPrim ann MkPrimTupleNew) = EitherSt.do
    a <- freshTy
    recordType ann (intType :=> a :=> arrayTy a)
  -- the IOArray store (Data.IOArray): World last, as the file primitives
  infer env (TmPrim ann (MkPrimIOArray _ _)) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a)
  infer env (TmPrim ann MkPrimIOArrayNew) = EitherSt.do
    a <- freshTy
    recordType ann (intType :=> a :=> worldType :=> tupleTy [ioArrayTy a, worldType])
  infer env (TmPrim ann MkPrimIOArrayRead) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType :=> worldType :=> tupleTy [a, worldType])
  infer env (TmPrim ann MkPrimIOArrayWrite) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType :=> a :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimIOArrayFreeze) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> worldType :=> tupleTy [arrayTy a, worldType])
  infer env (TmPrim ann MkPrimIOArrayThaw) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> worldType :=> tupleTy [ioArrayTy a, worldType])
  infer env (TmPrim ann MkPrimIOArrayCopy) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType :=> ioArrayTy a :=> intType :=> intType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimIOArrayLength) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType)
  infer env (TmPrim ann MkPrimIOArrayFree) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimIOArraySame) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> ioArrayTy a :=> boolType)
  -- the ST region (Control.ST): the token last, as the World is
  infer env (TmPrim ann (MkPrimSTWorld _)) = EitherSt.do
    s <- freshTy
    recordType ann (stWorldTy s)
  infer env (TmPrim ann MkPrimSTArrayNew) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (intType :=> a :=> stWorldTy s :=> tupleTy [stArrayTy s a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayRead) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType :=> stWorldTy s :=> tupleTy [a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayWrite) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType :=> a :=> stWorldTy s :=> stWorldTy s)
  infer env (TmPrim ann MkPrimSTArrayFreeze) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> stWorldTy s :=> tupleTy [arrayTy a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayThaw) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (arrayTy a :=> stWorldTy s :=> tupleTy [stArrayTy s a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayCopy) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType :=> stArrayTy s a :=> intType :=> intType :=> stWorldTy s :=> stWorldTy s)
  infer env (TmPrim ann MkPrimSTArrayLength) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType)
  infer env (TmPrim ann MkPrimSTArrayFree) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> stWorldTy s :=> stWorldTy s)
  infer env (TmPrim ann MkPrimSTClose) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stWorldTy s :=> a :=> a)
  -- processes and channels (Control.Process)
  infer env (TmPrim ann (MkPrimChan _)) = EitherSt.do
    a <- freshTy
    recordType ann (chanTy a)
  infer env (TmPrim ann MkPrimSpawn) = recordType ann ((worldType :=> worldType) :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimChanNew) = EitherSt.do
    a <- freshTy
    recordType ann (worldType :=> tupleTy [chanTy a, worldType])
  infer env (TmPrim ann MkPrimChanSend) = EitherSt.do
    a <- freshTy
    recordType ann (chanTy a :=> a :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimChanRecv) = EitherSt.do
    a <- freshTy
    recordType ann (chanTy a :=> worldType :=> tupleTy [a, worldType])
  infer env (TmPrim ann MkPrimChanTryRecv) = EitherSt.do
    a <- freshTy
    recordType ann (chanTy a :=> worldType :=> tupleTy [intType, a, worldType])
  -- the clock and the sleep: World-threaded effects
  infer env (TmPrim ann MkPrimClock) = recordType ann (worldType :=> tupleTy [intType, worldType])
  infer env (TmPrim ann MkPrimSleep) = recordType ann (intType :=> worldType :=> worldType)
  -- the second-version store primitives
  infer env (TmPrim ann MkPrimIOArrayExchange) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType :=> a :=> worldType :=> tupleTy [a, worldType])
  infer env (TmPrim ann MkPrimIOArrayFreezeRange) = EitherSt.do
    a <- freshTy
    recordType ann (ioArrayTy a :=> intType :=> intType :=> worldType :=> tupleTy [arrayTy a, worldType])
  infer env (TmPrim ann MkPrimIOArrayThawRange) = EitherSt.do
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> intType :=> worldType :=> tupleTy [ioArrayTy a, worldType])
  infer env (TmPrim ann MkPrimSTArrayExchange) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType :=> a :=> stWorldTy s :=> tupleTy [a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayFreezeRange) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> intType :=> intType :=> stWorldTy s :=> tupleTy [arrayTy a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArrayThawRange) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (arrayTy a :=> intType :=> intType :=> stWorldTy s :=> tupleTy [stArrayTy s a, stWorldTy s])
  infer env (TmPrim ann MkPrimSTArraySame) = EitherSt.do
    s <- freshTy
    a <- freshTy
    recordType ann (stArrayTy s a :=> stArrayTy s a :=> boolType)
  infer env (TmPrim ann MkPrimStrLength) = recordType ann (stringType :=> intType)
  infer env (TmPrim ann MkPrimCodePointAt) = recordType ann (intType :=> stringType :=> intType)
  infer env (TmPrim ann MkPrimStrFromCodePoint) = recordType ann (intType :=> stringType)
  infer env (TmPrim ann MkPrimStrTake) = recordType ann (intType :=> stringType :=> stringType)
  infer env (TmPrim ann MkPrimStrDrop) = recordType ann (intType :=> stringType :=> stringType)
  infer env (TmPrim ann MkPrimStrAppend) = recordType ann (stringType :=> stringType :=> stringType)
  infer env (TmPrim ann MkPrimEqStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimNeStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimLtStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimLeStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimGtStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimGeStr) = recordType ann (stringType :=> stringType :=> boolType)
  infer env (TmPrim ann MkPrimIntToStr) = recordType ann (intType :=> stringType)
  infer env (TmPrim ann MkPrimStrToInt) = recordType ann (stringType :=> intType)
  infer env (TmPrim ann MkPrimSqrtDouble) = recordType ann (doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimFloorDouble) = recordType ann (doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimCeilDouble) = recordType ann (doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimRoundDouble) = recordType ann (doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimTruncDouble) = recordType ann (doubleType :=> doubleType)
  infer env (TmPrim ann MkPrimDoubleToStr) = recordType ann (doubleType :=> stringType)
  infer env (TmPrim ann MkPrimStrToDouble) = recordType ann (stringType :=> doubleType)
  -- error : String -> a, generalized per occurrence (the MkCrash precedent).
  infer env (TmPrim ann MkPrimError) = EitherSt.do
    freshTyIdx <- fresh
    recordType ann (stringType :=> TVar ann freshTyIdx False)
  -- File IO (Control.PrimIO): World is always the last argument; results
  -- that carry a payload are Internal.Tuple pairs/triples with a Unit tail.
  infer env (TmPrim ann MkPrimWorld) = recordType ann worldType
  infer env (TmPrim ann (MkPrimPort _)) = recordType ann portType
  infer env (TmPrim ann MkPrimOpenFileIn) =
    recordType ann (stringType :=> worldType :=> tupleTy [portType, worldType])
  infer env (TmPrim ann MkPrimOpenFileOut) =
    recordType ann (stringType :=> worldType :=> tupleTy [portType, worldType])
  infer env (TmPrim ann MkPrimCloseFile) = recordType ann (portType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimReadLine) =
    recordType ann (portType :=> worldType :=> tupleTy [intType, stringType, worldType])
  infer env (TmPrim ann MkPrimReadAll) =
    recordType ann (portType :=> worldType :=> tupleTy [stringType, worldType])
  infer env (TmPrim ann MkPrimWriteString) =
    recordType ann (portType :=> stringType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimFileExists) =
    recordType ann (stringType :=> worldType :=> tupleTy [intType, worldType])
  infer env (TmPrim ann MkPrimDeleteFile) = recordType ann (stringType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimPutStr) = recordType ann (stringType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimGetLine) =
    recordType ann (worldType :=> tupleTy [intType, stringType, worldType])
  infer env (TmPrim ann MkPrimPutErr) = recordType ann (stringType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimGetChar) = recordType ann (worldType :=> tupleTy [intType, worldType])
  infer env (TmPrim ann MkPrimStdinEof) = recordType ann (worldType :=> tupleTy [intType, worldType])
  infer env (TmPrim ann MkPrimReadChar) =
    recordType ann (portType :=> worldType :=> tupleTy [intType, worldType])
  infer env (TmPrim ann MkPrimFileEof) =
    recordType ann (portType :=> worldType :=> tupleTy [intType, worldType])
  -- Sockets (Control.Socket): same World discipline. listen takes a port
  -- (0 = ephemeral) and returns the socket plus the actually bound port.
  infer env (TmPrim ann (MkPrimSocket _)) = recordType ann socketType
  infer env (TmPrim ann MkPrimSockListen) =
    recordType ann (intType :=> worldType :=> tupleTy [socketType, intType, worldType])
  infer env (TmPrim ann MkPrimSockAccept) =
    recordType ann (socketType :=> worldType :=> tupleTy [socketType, worldType])
  infer env (TmPrim ann MkPrimSockConnect) =
    recordType ann (stringType :=> intType :=> worldType :=> tupleTy [socketType, worldType])
  infer env (TmPrim ann MkPrimSockSend) =
    recordType ann (socketType :=> stringType :=> worldType :=> worldType)
  infer env (TmPrim ann MkPrimSockRecvLine) =
    recordType ann (socketType :=> worldType :=> tupleTy [intType, stringType, worldType])
  infer env (TmPrim ann MkPrimSockRecvAll) =
    recordType ann (socketType :=> worldType :=> tupleTy [stringType, worldType])
  infer env (TmPrim ann MkPrimSockClose) = recordType ann (socketType :=> worldType :=> worldType)
  infer env (TmPrim {}) = assert_total $ idris_crash "InferTypes.idr - Prims have been removed!"
  infer env (TmUsing {}) = assert_total $ idris_crash "InferTypes.idr - Usings have been removed!"
  infer env (TmDo {}) = assert_total $ idris_crash "InferTypes.idr - Dos have been removed!"
  infer env (TmIdiom {}) = assert_total $ idris_crash "InferTypes.idr - Idioms have been removed!"
  infer env (TmBang {}) = assert_total $ idris_crash "InferTypes.idr - Bangs have been removed!"

  inferTuple : TypeEnv -> LMTuple -> InferM Ty
  inferTuple env MkLMUnit = EitherSt.[| unitType |]
  inferTuple env (MkLMTuple tm rest) = EitherSt.do
    t1 <- infer env tm
    t2 <- inferTuple env rest
    pure (TCon emptyAnn (MkId "Internal.Tuple") [t1, t2])

  -- #[e..] : Array a, every element unified with one a
  inferArray : TypeEnv -> LMArray -> InferM Ty
  inferArray env arr = EitherSt.do
    a <- fresh
    let elem = TVar emptyAnn a False
    go elem arr
    pure (arrayTy elem)
    where
      go : Ty -> LMArray -> InferM ()
      go elem MkLMEmpty = EitherSt.pure ()
      go elem (MkLMArray tm rest) = EitherSt.do
        t1 <- infer env tm
        unify emptyAnn elem t1
        go elem rest

  ||| An application: the head, the argument, a fresh result.
  inferApp : TypeEnv -> Ann -> Tm -> Tm -> InferM Ty
  inferApp env ann tml tmr = EitherSt.do
    v <- fresh
    tyl <- infer env tml
    tyr <- infer env tmr
    unify ann tyl (TArrow ann tyr (TVar ann v False))
    recordType ann $ TVar ann v False

  inferCase : TypeEnv -> Ty -> CaseExpression -> InferM Ty
  inferCase env ty (MkCase ann pattern term) = EitherSt.do
    ty' <- infer env (TmAbs ann pattern term)
    ty <$ unify ann ty ty'

  inferList : TypeEnv -> List Tm -> Ty -> InferM Ty
  inferList env [] ty = EitherSt.pure ty
  inferList env (t :: ts) (TArrow _ dom cod) = EitherSt.do
    v <- fresh
    let ann = annotationTm t
    tyActual <- infer env t
    unify ann !(recordType ann tyActual) dom
    inferList env ts (applySubstTy !(get <&> subst) cod)
  inferList env (t :: ts) other =
    EitherSt.do throw (OtherError (annotationTm t) "Too many arguments to the constructor")

  ||| Infer a local binding, all its clauses, and add it to the environment. A let is recursive
  ||| (Qualify scopes its name over its own bodies): as in inferBinding, the name is monomorphic
  ||| in them, tied to their types, and generalised over the environment without it.
  inferLet : TypeEnv -> VarId -> List Binding -> InferM TypeEnv
  inferLet env var clauses = EitherSt.do
    let self = TVar emptyAnn !fresh False
    againstSelf (extendSchemes env (var, Forall [] self)) self clauses
    -- the solved type: generalize quantifies its variables, which the bare self does not show
    let solved = applySubstTy !(get <&> subst) self
    let scheme = generalize env !(get <&> literalTypes) !(get <&> subst) solved
    -- the value restriction (shared with the stores): a type variable
    -- under a handle type in the type of a non-value right-hand side is not generalised, or
    -- one channel, array or ref would be read at two types
    let scheme' = if all isValue clauses then scheme else restrictHandles scheme
    pure $ extendSchemes env (var, scheme')
    where
      againstSelf : TypeEnv -> Ty -> List Binding -> InferM ()
      againstSelf envRhs self [] = EitherSt.pure ()
      againstSelf envRhs self (MkBind ann _ patterns term :: cs) = EitherSt.do
        tau <- infer envRhs (foldr (TmAbs ann) term patterns)
        unify ann self tau
        againstSelf envRhs self cs
      isValue : Binding -> Bool
      isValue (MkBind _ _ (_ :: _) _) = True
      isValue (MkBind _ _ [] t) = case t of
        TmAbs {} => True
        TmVar {} => True
        TmLiteral {} => True
        TmConstr {} => True
        TmPrim {} => True
        _ => False
      handleTy : TypeId -> Bool
      handleTy c = elem c.str (the (List String) ["Internal.Chan", "Internal.IOArray", "Internal.IORef", "Internal.STArray", "Internal.STRef"])
      underHandle : Bool -> Ty -> SortedSet TypeVarId
      underHandle inside (TVar _ v _) = if inside then insert v empty else empty
      underHandle inside (TArrow _ a b) = union (underHandle inside a) (underHandle inside b)
      underHandle inside (TCon _ c args) = foldr union empty (map (underHandle (inside || handleTy c)) args)
      restrictHandles : Scheme -> Scheme
      restrictHandles (Forall as t) = Forall (filter (\v => not (contains v (underHandle False t))) as) t

  ||| Infer the type of a top level binding and add it to the environment
  inferBinding : TypeEnv -> Binding -> InferM TypeEnv
  inferBinding env (MkBind ann var patterns term) =
    case lookup var (schemes env) of
      Nothing => EitherSt.do
        -- a recursive use is monomorphic: tied to the body's type, and generalised over
        -- the environment without it
        let self = TVar ann !fresh False
        let envRhs = extendSchemes env (var, Forall [] self)
        let term' = foldr (TmAbs ann) term patterns
        tau <- infer envRhs term'
        unify ann self tau
        let scheme'' = generalize env !(get <&> literalTypes) !(get <&> subst) tau
        pure $ extendSchemes env (var, scheme'')
      Just (Forall _ ty) => EitherSt.do
        let term' = foldr (TmAbs ann) term patterns
        ty' <- infer env term'
        unify ann ty ty'
        let scheme = generalize env !(get <&> literalTypes) !(get <&> subst) ty
        pure $ extendSchemes env (var, scheme)


  inferMutualBindingMkEnv : TypeEnv -> List (Ann, Maybe Nat, Maybe Ty, Binding) -> InferM TypeEnv
  inferMutualBindingMkEnv env bs = EitherSt.List.foldM go env bs where
    go : TypeEnv -> (Ann, Maybe Nat, Maybe Ty, Binding) -> InferM TypeEnv
    go env (ann0, _, mbTy, MkBind ann var patterns term) = EitherSt.do
      scheme <- case lookup var (schemes env) of
        Nothing => EitherSt.do
          pure $ Forall [] (fromMaybe (TVar ann !fresh False) mbTy)
        Just scheme => EitherSt.do
          Maybe.for_ mbTy (unify ann0 scheme.type)
          pure scheme
      pure $ extendSchemes env (var, scheme)

  inferMutualBinding : TypeEnv -> List (Ann, Maybe Nat, Maybe Ty, Binding) -> InferM TypeEnv
  inferMutualBinding env0 bs = EitherSt.do
    env <- inferMutualBindingMkEnv env0 bs
    foldM go env bs
    where
    go : TypeEnv -> (Ann, Maybe Nat, Maybe Ty, Binding) -> InferM TypeEnv
    go env (_, _, _, MkBind ann var patterns term) = EitherSt.do
      let Just (Forall vars ty) = lookup var (schemes env)
        | Nothing => error "inferMutualBinding'(Nothing)"
      let term' = foldr (TmAbs ann) term patterns
      ty' <- infer env term'
      unify ann ty ty'
      pure $ extendSchemes env (var, generalize env0 !(get <&> literalTypes) !(get <&> subst) ty)

  inferPattern : Ann
              -> TypeEnv
              -> ConstrId
              -> List Pattern
              -> InferM Ty
  inferPattern ann env constrId list = EitherSt.do
    ty1 <- lookupEnvScheme ann env constrId
    inferList env (map patternToTerm list) (applySubstTy !(get <&> subst) ty1)

  inferPatternFull : Ann -> TypeEnv -> Pattern -> InferM (TypeEnv, Ty)
  inferPatternFull ann env (PatternVar vann varId) = EitherSt.do
    v <- fresh
    let ty = TVar ann v False
    let env' = extendSchemes env (varId, Forall [] !(recordType vann ty))
    EitherSt.pure (env', ty)
  inferPatternFull ann env (PatternConstr pann constrId ps) = EitherSt.do
    let vars = allPatternVars (PatternConstr pann constrId ps)
    env' <- foldM (\e, vi => EitherSt.pure $ extendSchemes e (vi, Forall [] (TVar ann !fresh False))) env vars
    ty <- inferPattern ann env' constrId ps
    EitherSt.pure (env', ty)
  inferPatternFull ann env (PatternTuple pann ps) = EitherSt.do
    (env', tys) <- inferPatternList ann env ps
    let tupleType = foldr (\t, acc => TCon emptyAnn (MkId "Internal.Tuple") [t, acc]) unitType tys
    EitherSt.pure (env', tupleType)
  inferPatternFull ann env (PatternArray pann ps) =
    throw (OtherError pann "array patterns are retired: an array has no length in its type; use tupleGet")

  inferPatternList : Ann -> TypeEnv -> List Pattern -> InferM (TypeEnv, List Ty)
  inferPatternList ann env [] = EitherSt.pure (env, [])
  inferPatternList ann env (p :: ps) = EitherSt.do
    (env', ty) <- inferPatternFull ann env p
    (env'', tys) <- inferPatternList ann env' ps
    EitherSt.pure (env'', ty :: tys)


checkTypeExpr : TypeEnv -> SortedSet TypeVarId -> Ty -> InferM ()
checkTypeExpr env tyvars (TVar ann typeVarId r) = EitherSt.do
  unless (contains typeVarId tyvars) $
    throw (UnboundVariable ann typeVarId)
checkTypeExpr env tyvars (TCon ann typeId args) = EitherSt.do
  let Just ltv = lookup typeId (kinds env)
    | Nothing => throw (UnboundType ann typeId)
  unless (length ltv == length args) $
    throw (TypeArityMismatch ann typeId)
  traverse_ (checkTypeExpr env tyvars) args
checkTypeExpr env tyvars (TArrow ann a b) = EitherSt.do
  checkTypeExpr env tyvars a
  checkTypeExpr env tyvars b

checkConstr : TypeEnv -> TypeId -> List (Ann, TypeVarId) -> Constr -> InferM TypeEnv
checkConstr env typeId tyvars (MkConstr ann constrId args) = EitherSt.do
  traverse_ (checkTypeExpr env (fromList (map snd tyvars))) args
  let result = foldr (TArrow ann) (TCon ann typeId (map (\(ann, id) => TVar ann id True) tyvars)) args
  pure $ extendSchemes env (constrId, generalize env empty nullSubst result)

inferMutualData : TypeEnv -> List (Ann, DataDecl) -> InferM TypeEnv
inferMutualData env decls = EitherSt.do
  let env' = envExtendedWithTCons
  foldM go env' decls
  where
  envExtendedWithTCons : TypeEnv
  envExtendedWithTCons = foldl go env decls where
    go : TypeEnv -> (Ann, DataDecl) -> TypeEnv
    go env (_, MkDataDecl _ typeId typeVarIds _) =
      extendKinds env (typeId, typeVarIds)

  go : TypeEnv -> (Ann, DataDecl) -> InferM TypeEnv
  go env (_, MkDataDecl ann typeId typeVarIds constructors) =
    let types = map (ann,) typeVarIds
    in foldM (\env, constr => checkConstr env typeId types constr) env constructors

replaceTy : TypeVarId -> TypeVarId -> Ty -> Ty
replaceTy from to (TVar ann typeVarId r) =
    if typeVarId == from
        then TVar ann to r
        else TVar ann typeVarId r
replaceTy from to ty@(TArrow ann ty1 ty2) =
    let ty1' = replaceTy from to ty1
        ty2' = replaceTy from to ty2
    in TArrow ann ty1' ty2'
replaceTy from to ty@(TCon ann tyId types) =
    let types' = map (replaceTy from to) types
    in  TCon ann tyId types'

normalizeScheme : Pair Id Scheme -> Pair Id Scheme
normalizeScheme (id , Forall typevars type) =
  if isUppercaseId id
    then (id , Forall typevars type)
    else
      let typevars' = take (length typevars) typeVarProvider
          type' = foldl (\ acc ,(from, to) => replaceTy from to acc) type (zip typevars typevars')
      in (id, Forall typevars' type')

normalizeTypeEnv : TypeEnv -> TypeEnv
normalizeTypeEnv typeEnv =  {schemes := fromList $ map normalizeScheme $ toList typeEnv.schemes} typeEnv

onlyFunc : Decl -> InferM (Ann, Maybe Nat, Maybe Ty, Binding)
onlyFunc (MkFunc x y z w) = pure (x, y, z, w)
onlyFunc (MkUsing ann {}) = throw (BadMutual ann)
onlyFunc (MkFuncType ann _ _) = throw (BadMutual ann)
onlyFunc (MkMutual ann _) = throw (BadMutual ann)
onlyFunc (MkData ann _) = throw (BadMutual ann)

onlyData : Decl -> InferM (Ann, DataDecl)
onlyData (MkData ann d) = pure (ann, d)
onlyData (MkUsing ann {}) = throw (BadMutual ann)
onlyData (MkFuncType ann _ _) = throw (BadMutual ann)
onlyData (MkFunc ann _ _ _) = throw (BadMutual ann)
onlyData (MkMutual ann _) = throw (BadMutual ann)

mutual
  inferDecl : TypeEnv -> Decl -> InferM TypeEnv
  inferDecl env (MkFunc ann arity mbType b) = EitherSt.do
    let env' = maybe env (\type => extendSchemes env (b.x, typeToScheme type)) mbType
    env'' <- inferBinding env' b
    -- runST's rank-1 scheme is for its own declaration only: every use goes through the rule
    let env3 = if isRunST b.x then { schemes $= delete b.x } env'' else env''
    pure $ applySubstEnv !(get <&> subst) env3
  inferDecl env (MkFuncType _ varId ty) =
    pure $ extendSchemes env (varId, typeToScheme ty)
  inferDecl env (MkData ann1 (MkDataDecl ann typeId typeVarIds constructors)) =
    let kind = typeVarIds
        env' = extendKinds env (typeId, typeVarIds)
        types = map (ann,) typeVarIds
    in foldM (\en, constr => checkConstr en typeId types constr) env' constructors
  inferDecl env (MkMutual ann decls) = EitherSt.do
    let allFuncs = all (\case MkFunc {} => True; _ => False) decls
        allData  = all (\case MkData {} => True; _ => False) decls
    if allFuncs
      then EitherSt.do
        env <- traverse onlyFunc decls >>= inferMutualBinding env
        pure $ applySubstEnv !(get <&> subst) env
      else if allData
        then traverse onlyData decls >>= inferMutualData env
        else throw (BadMutual ann)
  inferDecl env (MkUsing {}) = error "inferDecl(MkUsing): Not supposed to be here"

record InferProgSt where
  constructor MkInferProgSt
  errors : List CompilerError
  env : TypeEnv
  stv : Stream Id
  subst : Subst
  symbolTypes : List (FileName, Range, Ty)
  literalTypes : SortedMap LiteralId TypeVarId
  candidates : SortedMap TypeVarId (List Ty)
  overloadedSites : SortedMap Ann TypeVarId
  overloadedCands : SortedMap TypeVarId (Ann, List VarId)

public export
record InferProgRes where
  constructor MkInferProgRes
  env : TypeEnv
  stv : Stream Id
  subst : Subst
  symbolTypes : List (FileName, Range, Ty)
  literalTypes : SortedMap LiteralId TypeVarId
  candidates : SortedMap TypeVarId (List Ty)
  literalTys : SortedMap LiteralId Ty
  compModule : Module
  overloadedSites : SortedMap Ann TypeVarId
  overloadedCands : SortedMap TypeVarId (Ann, List VarId)

public export
substituteComp : Module -> List Module -> List Module
substituteComp m' = map (\m => if m.name == compModuleNamespace then m' else m)

public export
inferProg : Program -> Either (List CompilerError) InferProgRes
inferProg prog =
  case filter (\m => m.name == compModuleNamespace) prog.modules of
    [compMod] =>
      let decls = compMod.decls
          MkInferProgSt errs env stv subst symbolTypes litTypes cands ovSites ovCands =
            foldl
              (\(MkInferProgSt errors te stv subst symbolTypes litTypes' cands' ovSites' ovCands'), ele =>
                 case inferDecl te ele (MkInferSt subst stv symbolTypes litTypes' cands' ovSites' ovCands') of
                   Left err => MkInferProgSt (errors ++ [err]) te stv subst symbolTypes litTypes' cands' ovSites' ovCands'
                   Right (MkInferSt subst stv' symbolTypes litTypesNew candsNew ovSitesNew ovCandsNew, te') =>
                     MkInferProgSt errors te' stv' subst symbolTypes litTypesNew candsNew ovSitesNew ovCandsNew
              )
              (MkInferProgSt [] primEnv typeVarProvider nullSubst [] empty empty empty empty)
              decls
      in case errs of
        hd :: tl => Left (explainUnbound prog compMod (hd :: tl))
        _ => Right $ MkInferProgRes (normalizeTypeEnv env) stv subst symbolTypes litTypes cands empty compMod ovSites ovCands
    _ => Left [NotFound emptyAnn (MkId (show compModuleNamespace))]
  where
    -- An unbound name that the same file defines: a use before its definition (language
    -- manual 6.2), or, defined earlier, a definition that failed: its own error stands.
    explainUnbound : Program -> Module -> List CompilerError -> List CompilerError
    explainUnbound prog compMod errs =
      case mapMaybe explain errs of
        [] => errs
        es => es
      where
        shadowed : Id -> List String
        shadowed v = case splitQualified v of
          (q :: qs, bare) => case getModule prog (MkNamespace (q ::: qs)) of
            Just m => map (\(im, _) => show (qualify im.name (MkId bare))) (findFuncInImports prog ({decls := []} m) (MkId bare))
            Nothing => []
          _ => []

        explain : CompilerError -> Maybe CompilerError
        explain e@(UnboundVariable use v) = case head' (findFuncInDecls v compMod.decls) of
          Just def =>
            if def.ann.file /= use.file then Just e
            else if def.ann.startPos <= use.startPos then Nothing
            else Just (OtherError use (show v ++ " is used before its definition at line "
                         ++ show (fst def.ann.startPos + 1) ++ ": that needs a forward declaration `"
                         ++ snd (splitQualified v) ++ " : type` above the first use, or a mutual block (manual 6.2)"
                         ++ concatMap (\i => "; the module's own " ++ show v ++ " shadows the imported " ++ i) (shadowed v)))
          Nothing => Just e
        explain e = Just e

||| The unifier of a candidate's instance with the site's type, and the stream after the
||| instantiation: every site draws its own temporaries (a shared head let one site's leaked
||| name make a false link at another).
tryUnifyScheme : Subst -> Stream TypeVarId -> Ty -> Scheme -> Maybe (Subst, Stream TypeVarId)
tryUnifyScheme initSubst vars inferredTy scheme =
  case EitherSt.run
    (EitherSt.do instTy <- instantiate scheme
                 unify emptyAnn inferredTy instTy)
    (MkInferSt initSubst vars [] empty empty empty empty) of
    Right (MkInferSt newSubst vars' _ _ _ _ _, ()) => Just (newSubst, vars')
    Left _ => Nothing

resolveOverloaded : Subst
                 -> TypeEnv
                 -> Stream TypeVarId
                 -> SortedMap TypeVarId (Ann, List VarId)
                 -> Either (List CompilerError) (Subst, SortedMap TypeVarId VarId)
resolveOverloaded initSubst env vars0 ovCands =
  go initSubst vars0 empty (toList ovCands)
  where
    tryCandidate : Subst -> Stream TypeVarId -> Ty -> VarId -> Maybe (Subst, Stream TypeVarId)
    tryCandidate subst vars inferredTy name =
      case lookup name (schemes env) of
        Nothing => Nothing
        Just scheme => tryUnifyScheme subst vars inferredTy scheme

    -- Try to resolve one site. Returns:
    --   Right (Just (name, subst, vars)) -- uniquely resolved: the whole unifier is committed
    --                                       (its temporaries are this site's own) and the stream
    --                                       moves past them
    --   Right Nothing                    -- still ambiguous (multiple match, defer)
    --   Left err                         -- error (zero matches)
    tryOne : Subst -> Stream TypeVarId -> (TypeVarId, (Ann, List VarId))
           -> Either CompilerError (Maybe (VarId, Subst, Stream TypeVarId))
    tryOne subst vars (tv, (ann, candidates)) =
      let inferredTy = applySubstTy subst (TVar emptyAnn tv False)
          matches = mapMaybe (\name => map (name,) (tryCandidate subst vars inferredTy name)) candidates
      in case matches of
           [(name, (newSubst, vars'))] => Right (Just (name, newSubst, vars'))
           [] => Left (UnificationFail ann (TVar ann tv False) (TVar ann tv False))
           _ => Right Nothing  -- multiple match: defer, may resolve after others propagate

    -- One pass through pending sites; returns (madeProgress, newSubst, vars, newResolved, deferred, errors)
    onePass : Subst -> Stream TypeVarId -> SortedMap TypeVarId VarId
            -> List (TypeVarId, (Ann, List VarId))
            -> List (TypeVarId, (Ann, List VarId))
            -> List CompilerError
            -> Bool
            -> (Bool, Subst, Stream TypeVarId, SortedMap TypeVarId VarId, List (TypeVarId, (Ann, List VarId)), List CompilerError)
    onePass subst vars resolved [] deferred errs progress =
      (progress, subst, vars, resolved, deferred, errs)
    onePass subst vars resolved ((tv, (ann, cands)) :: rest) deferred errs progress =
      case tryOne subst vars (tv, (ann, cands)) of
        Left err  => onePass subst vars resolved rest ((tv, (ann, cands)) :: deferred) errs progress
        Right (Just (name, subst', vars')) =>
          onePass subst' vars' (insert tv name resolved) rest deferred errs True
        Right Nothing =>
          onePass subst vars resolved rest ((tv, (ann, cands)) :: deferred) errs progress

    -- Fixpoint iteration: keep resolving until no progress or all done.
    go : Subst -> Stream TypeVarId -> SortedMap TypeVarId VarId -> List (TypeVarId, (Ann, List VarId))
       -> Either (List CompilerError) (Subst, SortedMap TypeVarId VarId)
    go subst vars resolved [] = Right (subst, resolved)
    go subst vars resolved pending =
      let (progress, subst', vars', resolved', deferred, errs) = onePass subst vars resolved pending [] [] False
      in if not (null errs)
           then Left errs
           else if progress
             then go subst' vars' resolved' deferred
             else
               -- No progress: classify each deferred site and report errors
               let errs = map (\(tv, (ann, cands)) =>
                     let inferredTy = applySubstTy subst' (TVar emptyAnn tv False)
                         matches = mapMaybe (\name => map (name,) (tryCandidate subst' vars' inferredTy name)) cands
                     in case matches of
                          many@(_ :: _ :: _) => AmbiguousFunction ann (map fst many)
                          _                  => UnificationFail ann (TVar ann tv False) (TVar ann tv False))
                     deferred
               in Left errs

mutual
  resolveAmbiguousTm : SortedMap Ann VarId -> Tm -> Tm
  resolveAmbiguousTm res (TmAmbiguous ann _) =
    case lookup ann res of
      Just name => TmVar ann name
      Nothing   => assert_total $ idris_crash "resolveAmbiguousTm: unresolved TmAmbiguous"
  resolveAmbiguousTm res (TmVar ann v) = TmVar ann v
  resolveAmbiguousTm res (TmHole ann h) = TmHole ann h
  resolveAmbiguousTm res (TmAbs ann p t) = TmAbs ann p (resolveAmbiguousTm res t)
  resolveAmbiguousTm res (TmApp ann f x) = TmApp ann (resolveAmbiguousTm res f) (resolveAmbiguousTm res x)
  resolveAmbiguousTm res (TmLet ann bs t) = TmLet ann (map (resolveAmbiguousBinding res) bs) (resolveAmbiguousTm res t)
  resolveAmbiguousTm res (TmIf ann c p n) = TmIf ann (resolveAmbiguousTm res c) (resolveAmbiguousTm res p) (resolveAmbiguousTm res n)
  resolveAmbiguousTm res (TmConstr ann c ci ca) = TmConstr ann c ci ca
  resolveAmbiguousTm res (TmCase ann t cs) = TmCase ann (resolveAmbiguousTm res t) (map (resolveAmbiguousCase res) cs)
  resolveAmbiguousTm res (TmLiteral ann l i) = TmLiteral ann l i
  resolveAmbiguousTm res (TmPrim ann p) = TmPrim ann p
  resolveAmbiguousTm res (TmTuple ann tup) = TmTuple ann (resolveAmbiguousTuple res tup)
  resolveAmbiguousTm res (TmSelect ann n) = TmSelect ann n
  resolveAmbiguousTm res (TmArray ann arr) = TmArray ann (resolveAmbiguousArray res arr)
  resolveAmbiguousTm res (TmPick ann n) = TmPick ann n
  resolveAmbiguousTm res (TmUsing ann ns num t) = TmUsing ann ns num (resolveAmbiguousTm res t)
  resolveAmbiguousTm res (TmDo ann db) = TmDo ann db
  resolveAmbiguousTm res (TmIdiom ann t) = TmIdiom ann t
  resolveAmbiguousTm res (TmBang ann t) = TmBang ann t

  resolveAmbiguousBinding : SortedMap Ann VarId -> Binding -> Binding
  resolveAmbiguousBinding res (MkBind ann v ps t) = MkBind ann v ps (resolveAmbiguousTm res t)

  resolveAmbiguousCase : SortedMap Ann VarId -> CaseExpression -> CaseExpression
  resolveAmbiguousCase res (MkCase ann p t) = MkCase ann p (resolveAmbiguousTm res t)

  resolveAmbiguousTuple : SortedMap Ann VarId -> LMTuple -> LMTuple
  resolveAmbiguousTuple res MkLMUnit = MkLMUnit
  resolveAmbiguousTuple res (MkLMTuple t rest) = MkLMTuple (resolveAmbiguousTm res t) (resolveAmbiguousTuple res rest)

  resolveAmbiguousArray : SortedMap Ann VarId -> LMArray -> LMArray
  resolveAmbiguousArray res MkLMEmpty = MkLMEmpty
  resolveAmbiguousArray res (MkLMArray t rest) = MkLMArray (resolveAmbiguousTm res t) (resolveAmbiguousArray res rest)

resolveAmbiguousDecl : SortedMap Ann VarId -> Decl -> Decl
resolveAmbiguousDecl res (MkFunc ann arity mbTy b) = MkFunc ann arity mbTy (resolveAmbiguousBinding res b)
resolveAmbiguousDecl res (MkFuncType ann v ty) = MkFuncType ann v ty
resolveAmbiguousDecl res (MkData ann d) = MkData ann d
resolveAmbiguousDecl res (MkMutual ann ds) = MkMutual ann (map (resolveAmbiguousDecl res) ds)
resolveAmbiguousDecl res (MkUsing ann ns num) = MkUsing ann ns num

resolveAmbiguousModule : SortedMap Ann VarId -> Module -> Module
resolveAmbiguousModule res mod = {decls $= map (resolveAmbiguousDecl res)} mod

export
literalTypesToTys : Subst
                 -> SortedMap LiteralId TypeVarId
                 -> SortedMap TypeVarId (List Ty)
                 -> Either (List CompilerError) (SortedMap LiteralId Ty)
literalTypesToTys subst literalTypes candidates =
  foldl step (Right empty) (toList literalTypes)
  where
    showTy : Ty -> String
    showTy ty = show (prettyTy {ann = ()} 0 ty)

    resolveOne : LiteralId -> TypeVarId -> Either (List CompilerError) Ty
    resolveOne lid tv =
      let candidateCheck =
            case lookup tv candidates of
              Just [single] => Right single
              Just multi    => Left [AmbiguousTypes lid.ann multi]
              _             => Left [UnresolvedLiteralId lid.ann]
          -- bindH defers the check while the literal's variable is bound to another one, and
          -- nothing checks again when that one is solved: a "s" could become an Int
          fitting : Ty -> Either (List CompilerError) Ty
          fitting ty = case lookup tv candidates of
            Just [c] => if c == ty then Right ty
                        else Left [OtherError lid.ann ("this literal is a " ++ showTy c ++ ", but is used as " ++ showTy ty)]
            Just cs => if any (== ty) cs then Right ty
                       else Left [OtherError lid.ann ("a number literal cannot be a " ++ showTy ty)]
            Nothing => Right ty
      in case applySubstTypeVarId subst tv of
           Just (TVar _ _ _) => candidateCheck
           Just ty           => fitting ty
           Nothing           => candidateCheck

    step : Either (List CompilerError) (SortedMap LiteralId Ty)
        -> (LiteralId, TypeVarId)
        -> Either (List CompilerError) (SortedMap LiteralId Ty)
    step (Left err) _ = Left err
    step (Right acc) (lid, tv) =
      case resolveOne lid tv of
        Left err => Left err
        Right ty => Right (insert lid ty acc)

public export
inferProgControl : Program -> Either (List CompilerError) InferProgRes
inferProgControl prog =
  let prog = numberLiteralsProg prog
  in Prelude.do
       res <- inferProg prog
       (subst', resolvedNames) <- resolveOverloaded res.subst res.env res.stv res.overloadedCands
       let resolvedAnnMap : SortedMap Ann VarId
           resolvedAnnMap = fromList $ mapMaybe
             (\(ann, tv) => map (ann,) (lookup tv resolvedNames))
             (Data.SortedMap.toList res.overloadedSites)
           compMod' = resolveAmbiguousModule resolvedAnnMap res.compModule
       literalTys <- literalTypesToTys subst' res.literalTypes res.candidates
       -- pass 2: with every `bind` resolved the schemes are exact, so the
       -- region check of runST catches an escape through a binding generalised over an
       -- unresolved site; only its errors count
       let prog' = { modules := substituteComp compMod' prog.modules } prog
       when (usesRunST prog') (ignore (inferProg prog'))
       pure ({literalTys := literalTys, subst := subst', compModule := compMod'} res)
