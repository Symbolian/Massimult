-- LambdaMachine.Types: Type inference for LambdaMachine

module LambdaMachine.Transform.PreUnliterate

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
import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types
import Lib.Control.EitherSt
import Lib.Id
import Lib.Other
import Lib.Pretty
import Lib.Ternary
import Lib.Directory
import Me.Russoul.Text.Range

import Text.PrettyPrint.Prettyprinter


-- %access public export
%default covering

public export
natTermFromNat : Nat -> Tm
natTermFromNat Z = TmConstr emptyAnn (MkId "Num.Nat.Z") Nothing Nothing
natTermFromNat (S n) = assert_total (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.Nat.S") Nothing Nothing) (natTermFromNat n))

mutual
  public export
  fromIntegerBinPosHelp : Integer -> Bool -> Tm
  fromIntegerBinPosHelp x isEven =
    if isEven
      then (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinPos.O") Nothing Nothing) (binPosTermFromIntegerNonZero x))
      else (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinPos.I") Nothing Nothing) (binPosTermFromIntegerNonZero x))

  public export
  binPosTermFromIntegerNonZero : Integer -> Tm
  binPosTermFromIntegerNonZero n =
      if n > 1
        -- quotient' is < n because fastHalf n floors
        then let quotient = div n 2
             in  fromIntegerBinPosHelp (assert_smaller n quotient) (mod n 2 == 0)
        else  (TmConstr emptyAnn (MkId "Num.BinPos.U") Nothing Nothing)

public export
binPosTermFromInteger : Integer -> Tm
binPosTermFromInteger n =
  if n > 0
    then binPosTermFromIntegerNonZero n
    else assert_total $ idris_crash "0 cannot be a BinPos"

public export
binNatTermFromInteger : Integer -> Tm
binNatTermFromInteger 0 = TmConstr emptyAnn (MkId "Num.BinNat.Zero'") Nothing Nothing
binNatTermFromInteger n = TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinNat.Pos'") Nothing Nothing) (binPosTermFromInteger n)

public export
binIntTermFromInteger : Integer -> Tm
binIntTermFromInteger 0 = TmConstr emptyAnn (MkId "Num.BinInt.Zero") Nothing Nothing
binIntTermFromInteger n =
    if n < 0
      then TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinInt.Neg") Nothing Nothing) (binPosTermFromInteger (- n))
      else TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinInt.Pos") Nothing Nothing) (binPosTermFromInteger n)


binPos1 : Tm
binPos1 = binPosTermFromInteger 1

public export
binRatTermFromInteger : Integer -> Tm
binRatTermFromInteger i = TmApp emptyAnn
  (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.BinRat.Q") Nothing Nothing) (binIntTermFromInteger i)) binPos1

export
integerToNatError : Integer -> Nat
integerToNatError x =
  if x < 0 then
    error "Nat less than 0/make this a compiler error"  -- compiler **
  else
    cast x

export
ternaryToTm : Ternary -> Tm
ternaryToTm (N x) = assert_total (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.Ternary.N") Nothing Nothing) (ternaryToTm x))
ternaryToTm (O x) = assert_total (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.Ternary.O") Nothing Nothing) (ternaryToTm x))
ternaryToTm (P x) = assert_total (TmApp emptyAnn (TmConstr emptyAnn (MkId "Num.Ternary.P") Nothing Nothing) (ternaryToTm x))
ternaryToTm X = TmConstr emptyAnn (MkId "Num.Ternary.X") Nothing Nothing

export
ternaryTmFromInteger : Integer -> Tm
ternaryTmFromInteger x =
  let x' = integerToTernary x
  in ternaryToTm x'

public export
literalIntToNum : Integer -> PreferredNum -> Tm
literalIntToNum i Nat = natTermFromNat (integerToNatError i)
literalIntToNum i BinNat = binNatTermFromInteger i
literalIntToNum i BinInt = binIntTermFromInteger i
literalIntToNum i BinPos = binPosTermFromInteger i
literalIntToNum i BinRat = binRatTermFromInteger i
literalIntToNum i Ternary = ternaryTmFromInteger i
-- Machine 64-bit int: no constructor spine, the literal itself is the value.
literalIntToNum i PrimInt = TmPrim emptyAnn (mkPrimInt i)

-- *** Pre-Unliterate Literals
mutual
  export
  preUnliterateTm : Tm -> Maybe PreferredNum -> Tm
  preUnliterateTm (TmAbs ann pttn tm) num = TmAbs ann pttn (preUnliterateTm tm num)
  preUnliterateTm (TmApp ann tm1 tm2) num = TmApp ann (preUnliterateTm tm1 num) (preUnliterateTm tm2 num)
  preUnliterateTm (TmLet ann bindings tm) num =
    let bindings' = preUnliterateBindings bindings num
        tm' = preUnliterateTm tm num
    in  TmLet ann bindings' tm'
  preUnliterateTm (TmIf ann tm1 tm2 tm3) num =
    let tm1' = preUnliterateTm tm1 num
        tm2' = preUnliterateTm tm2 num
        tm3' = preUnliterateTm tm3 num
    in TmIf ann tm1' tm2' tm3'
  preUnliterateTm (TmCase ann tm caseExprs) num =
    let tm' = preUnliterateTm tm num
        caseExprs' = preUnliterateCases caseExprs num
    in  TmCase ann tm' caseExprs'
  preUnliterateTm tm@(TmLiteral ann lit intlit) num =
    case lit of MkInt i =>
                  (case num of Just preferred => literalIntToNum i preferred
                               Nothing => TmLiteral ann lit intlit)
                _ => TmLiteral ann lit intlit
  preUnliterateTm (TmTuple ann lmt) num = TmTuple ann (preUnliterateLMTuple lmt num)
  preUnliterateTm (TmArray ann lma) num = TmArray ann (preUnliterateLMArray lma num)
  preUnliterateTm (TmUsing ann names Nothing tm) num = TmUsing ann names Nothing (preUnliterateTm tm num)
  preUnliterateTm (TmUsing ann names (Just x) tm) num = TmUsing ann names (Just x) (preUnliterateTm tm (Just x))
  preUnliterateTm (TmDo ann doblk) num = TmDo ann (preUnliterateDoBlock doblk num)
  preUnliterateTm (TmIdiom ann tm) num = TmIdiom ann (preUnliterateTm tm num)
  preUnliterateTm (TmBang ann tm) num = TmBang ann (preUnliterateTm tm num)
  preUnliterateTm tm@(TmHole ann holeid) num = tm
  preUnliterateTm tm num = tm

  preUnliterateLMTuple : LMTuple -> Maybe PreferredNum -> LMTuple
  preUnliterateLMTuple (MkLMTuple tm lmt) num = MkLMTuple (preUnliterateTm tm num) (preUnliterateLMTuple lmt num)
  preUnliterateLMTuple MkLMUnit num = MkLMUnit

  preUnliterateLMArray : LMArray -> Maybe PreferredNum -> LMArray
  preUnliterateLMArray (MkLMArray tm lma) num = MkLMArray (preUnliterateTm tm num) (preUnliterateLMArray lma num)
  preUnliterateLMArray MkLMEmpty num = MkLMEmpty

  preUnliterateDoClause : DoClause -> Maybe PreferredNum -> DoClause
  preUnliterateDoClause (DoBinder ann varid tm) num = DoBinder ann varid (preUnliterateTm tm num)
  preUnliterateDoClause (DoExpr ann tm) num = DoExpr ann (preUnliterateTm tm num)
  preUnliterateDoClause (DoLet ann varid tm) num = DoLet ann varid (preUnliterateTm tm num)

  preUnliterateListDoClause : List DoClause -> Maybe PreferredNum -> List DoClause
  preUnliterateListDoClause xs num = map (\x => preUnliterateDoClause x num) xs

  preUnliterateDoBlock : DoBlock -> Maybe PreferredNum -> DoBlock
  preUnliterateDoBlock (MkDoBlock ann init (ann', tm)) num =
    let init' = preUnliterateListDoClause init num
        tm' = preUnliterateTm tm num
    in MkDoBlock ann init' (ann', tm')

  preUnliterateCase : CaseExpression -> Maybe PreferredNum -> CaseExpression
  preUnliterateCase (MkCase ann pttn tm) num = MkCase ann pttn (preUnliterateTm tm num)

  preUnliterateCases : List CaseExpression -> Maybe PreferredNum -> List CaseExpression
  preUnliterateCases xs num =  map (\x => preUnliterateCase x num) xs

  preUnliterateBindings : List Binding -> Maybe PreferredNum -> List Binding
  preUnliterateBindings bindings num = map (\x => preUnliterateBinding x num) bindings

  -- Unfortunately Patterns don't have literals in them (lhs)
  preUnliterateBinding : Binding -> Maybe PreferredNum -> Binding
  preUnliterateBinding (MkBind ann x lhs rhs) num = MkBind ann x lhs (preUnliterateTm rhs num)

-- invariant: no MkUsing Decl except at top level
mutual
  export
  preUnliterateTopDecl : Decl -> Maybe PreferredNum -> (Decl , Maybe PreferredNum)
  preUnliterateTopDecl mku@(MkUsing ann varids Nothing) num = (mku, num)
  preUnliterateTopDecl mku@(MkUsing ann varids (Just x)) num = (mku, Just x)
  preUnliterateTopDecl ft@(MkFuncType _ _ _) num = (ft, num)
  preUnliterateTopDecl (MkFunc ann marity mtype binding) num =
    let binding' = preUnliterateBinding binding num
    in (MkFunc ann marity mtype binding', num)
  preUnliterateTopDecl dd@(MkData ann ddecl) num = (dd, num)
  preUnliterateTopDecl (MkMutual ann decls) num = (MkMutual ann (fst (preUnliterateDeclsTopWith decls num)), num)

  export
  preUnliterateDeclsTopWith : List Decl -> Maybe PreferredNum -> (List Decl , Maybe PreferredNum)
  preUnliterateDeclsTopWith [] num = ([], num)
  preUnliterateDeclsTopWith (decl :: decls) num =
    let (decl', num') = preUnliterateTopDecl decl num
        (decls', num'') = preUnliterateDeclsTopWith decls num'
    in (decl' :: decls', num'')

export
preUnliterateDeclsTop : List Decl -> List Decl
preUnliterateDeclsTop decls = fst (preUnliterateDeclsTopWith decls Nothing)

export
preUnliterateModule : Module -> Module
preUnliterateModule (MkModule annotation name imports decls) =
  (MkModule annotation name imports (preUnliterateDeclsTop decls))

export
preUnliterateProgram : Program -> Program
preUnliterateProgram (MkProgram annotation mainModuleName modules) =
  MkProgram annotation mainModuleName (map preUnliterateModule modules)

