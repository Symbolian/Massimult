-- LambdaMachine.Lang: Simple polymorphic typed lambda calculus with algebraic data types as a core machine language

module LambdaMachine.Lang

import LambdaBase.Prim
import Lib.Names
import Data.List
import Data.List1
import Data.SortedSet
import Data.String
import LambdaMachine.Annotation
import public LambdaMachine.Common
import Lib.Id
import Lib.Other
import Lib.Pretty

%default total

-- *** Ids
-- See LambdaMachine.Common

public export
record LiteralId where
  constructor MkLiteralId
  ann : Ann
  literalId : Nat

export
Eq LiteralId where
  (MkLiteralId ann lit) == (MkLiteralId ann' lit') = lit == lit'

export
Ord LiteralId where
  (MkLiteralId ann lit) <= (MkLiteralId ann' lit') = lit <= lit'
  (MkLiteralId ann lit) < (MkLiteralId ann' lit') = lit < lit'

public export
emptyLid : LiteralId
emptyLid = MkLiteralId emptyAnn 0

-- *** Types

public export
data Ty : Type where
  TVar   : Ann -> TypeVarId -> (rigid : Bool) -> Ty
  TArrow : Ann -> Ty -> Ty -> Ty
  TCon   : Ann -> TypeId -> List Ty -> Ty

export
typeArity : Ty -> Int
typeArity (TArrow _ t1 t2) = 1 + typeArity t2
typeArity _ = 0

-- *** Data

public export
data Constr : Type where
  MkConstr : Ann -> ConstrId -> List Ty -> Constr

public export
data DataDecl : Type where
  MkDataDecl : Ann -> TypeId -> List TypeVarId -> List Constr -> DataDecl

-- *** Functions

public export
data Pattern : Type where
  PatternConstr : Ann -> ConstrId -> List Pattern -> Pattern
  PatternVar    : Ann -> VarId -> Pattern
  PatternTuple  : Ann -> List Pattern -> Pattern
  PatternArray  : Ann -> List Pattern -> Pattern

public export
data Literal : Type where
  MkInt : Integer -> Literal
  ||| IEEE-754 binary64 literal (Num.Double.Double); requires a decimal point.
  MkDouble : Double -> Literal
  MkStr : String -> Literal
  MkCrash : String -> Literal
  MkUnitLit : Literal

-- *** User-driven disambiguation
public export
-- PrimInt is the machine-level 64-bit integer (Num.Int.Int). Unlike the others
-- it is NOT expanded into a constructor term -- the literal survives as it is.
data PreferredNum = Nat | BinNat | BinInt | BinPos | BinRat | Ternary | PrimInt

mutual
  public export
  data DoClause = DoBinder Ann VarId Tm | DoExpr Ann Tm | DoLet Ann VarId Tm

  ||| do
  |||   x <- t | t | let x = t
  |||   ...
  |||   x <- t | t | let x = t
  |||   t
  public export
  record DoBlock where
    constructor MkDoBlock
    ann : Ann
    init : List DoClause
    last : (Ann, Tm) -- DoExpr

  public export
  data Tm : Type where
    TmVar    : Ann -> VarId -> Tm
    TmHole   : Ann -> HoleId -> Tm
    TmAbs    : Ann -> Pattern -> Tm -> Tm
    TmApp    : Ann -> Tm -> Tm -> Tm
    TmLet    : Ann -> List Binding -> Tm -> Tm
    TmIf     : Ann -> Tm -> Tm -> Tm -> Tm
    TmConstr : Ann -> ConstrId -> (condIndex: Maybe Nat) -> (condArity: Maybe Nat) -> Tm
    TmCase   : Ann -> Tm -> List CaseExpression -> Tm
    TmLiteral : Ann -> Literal -> LiteralId -> Tm
    TmPrim   : Ann -> Prim -> Tm
    TmTuple  : Ann -> LMTuple -> Tm  -- syntax {a, b, c}
    TmSelect : Ann -> Nat -> Tm      -- syntax '3 t
    TmArray  : Ann -> LMArray -> Tm  -- syntax #[a ,b, c]
    TmPick   : Ann -> Nat -> Tm      -- syntax #3
    ||| Exists up to type-inference stage (exclusive): ambiguous function reference
    TmAmbiguous : Ann -> List VarId -> Tm
    ||| Exists up to type-inference stage (exclusive)
    ||| using [x, y, ...] t
    TmUsing  : Ann -> List (Ann, Id) -> Maybe PreferredNum -> Tm -> Tm
    ||| Exists up to type-inference stage (exclusive)
    TmDo     : Ann -> DoBlock -> Tm
    ||| Exists up to type-inference stage (exclusive)
    TmIdiom  : Ann -> Tm -> Tm
    ||| Exists up to EliminateBang (exclusive)
    TmBang   : Ann -> Tm -> Tm

  public export
  data LMTuple : Type where
    MkLMTuple: Tm -> LMTuple -> LMTuple
    MkLMUnit:  LMTuple

  public export
  data LMArray : Type where
    MkLMArray: Tm -> LMArray -> LMArray
    MkLMEmpty: LMArray

  export
  LMTupleToLMArray : LMTuple -> LMArray
  LMTupleToLMArray MkLMUnit = MkLMEmpty
  LMTupleToLMArray (MkLMTuple tm rest) = MkLMArray tm (LMTupleToLMArray rest)

  public export
  data CaseExpression : Type where
    MkCase: Ann -> Pattern -> Tm -> CaseExpression

  public export
  record Binding where
    constructor MkBind
    ann : Ann
    x : VarId
    lhs : List Pattern
    rhs : Tm

public export
bindingArity : Binding -> Nat
bindingArity (MkBind x y xs z) = length xs

public export
data Decl : Type where
  MkUsing : Ann -> List (Ann, Id) -> Maybe PreferredNum -> Decl
  MkFunc : Ann -> Maybe Nat -> Maybe Ty -> Binding -> Decl
  ||| Standalone type annotation (forward declaration). The definition must appear later.
  MkFuncType : Ann -> Id -> Ty -> Decl
  MkData : Ann -> DataDecl -> Decl
  ||| We only currently allow function declarations inside mutual blocks
  MkMutual : Ann -> List Decl -> Decl

-- *** Modules Programms

public export
record Import where
  constructor MkImport
  ann : Ann
  ns : Namespace

public export
Eq Import where
  MkImport _ l1 == MkImport _ l2 = l1 == l2

export
Show Import where
  show (MkImport _ imps) = "import " ++ show imps

export
getNamespace : Import -> Namespace
getNamespace (MkImport _ l) = l

-- The filename can be found in the annotation?!
public export
record Module where
  constructor MkModule
  annotation : Ann
  name : Namespace
  imports : List Import
  decls : List Decl

export
Eq Module where
  m1 == m2 = m1.name == m2.name

Show Module where
  show m = "Module " ++ show (the Namespace m.name)

export
compModuleNamespace : Namespace
compModuleNamespace = MkNamespace (singleton "__COMP__")

public export
record Program where
  constructor MkProgram
  annotation: Ann
  mainModuleName : Namespace
  modules: List Module

export
getAllDecls : Program -> List Decl
getAllDecls prog = concatMap decls prog.modules

export
getModule : Program -> Namespace -> Maybe Module
getModule program ns =
    case filter (\m => m.name == ns) program.modules of
      [] => Nothing
      [m] => Just m
      l => error ("mutiple modules with same namespace " ++ show ns)

||| Carries a set of fully-qualified names (function or constructor) and a preferred Num
public export
record DisambiguationContext where
  constructor MkCtx
  names : SortedSet VarId
  nums : Maybe PreferredNum

public export
empty : DisambiguationContext
empty = MkCtx empty Nothing

-- *** Minor
export
isVarPattern : Pattern -> Bool
isVarPattern (PatternVar _ _) = True
isVarPattern (PatternConstr _ _ _) = False
isVarPattern (PatternTuple _ _) = False
isVarPattern (PatternArray _ _) = False

export
isConstrPattern : Pattern -> Bool
isConstrPattern (PatternVar _ _) = False
isConstrPattern (PatternConstr _ _ _) = True
isConstrPattern (PatternTuple _ _) = False
isConstrPattern (PatternArray _ _) = False

export
isTuplePattern : Pattern -> Bool
isTuplePattern (PatternTuple _ _) = True
isTuplePattern _ = False

export
isArrayPattern : Pattern -> Bool
isArrayPattern (PatternArray _ _) = True
isArrayPattern _ = False

export
getConstrId : Constr -> Id
getConstrId (MkConstr _ constrId _) = constrId

export
covering
patternToTerm : Pattern -> Tm
patternToTerm (PatternVar ann varId) = TmVar ann varId
patternToTerm (PatternConstr ann constrId patterns) =
  foldl (\acc, e => TmApp ann acc e) (TmConstr ann constrId Nothing Nothing)
            (map patternToTerm patterns)
patternToTerm (PatternTuple ann ps) =
  let combine : List Tm -> LMTuple
      combine [] = MkLMUnit
      combine (t :: ts) = MkLMTuple t (combine ts)
  in TmTuple ann (combine (map patternToTerm ps))
patternToTerm (PatternArray ann ps) =
  let combine : List Tm -> LMArray
      combine [] = MkLMEmpty
      combine (t :: ts) = MkLMArray t (combine ts)
  in TmArray ann (combine (map patternToTerm ps))

export
covering
allPatternVars : Pattern -> List VarId
allPatternVars (PatternVar _ varId) = [varId]
allPatternVars (PatternConstr _ _ list) = concat (map allPatternVars list)
allPatternVars (PatternTuple _ list) = concat (map allPatternVars list)
allPatternVars (PatternArray _ list) = concat (map allPatternVars list)

export
getPattern : Binding -> List Pattern
getPattern (MkBind ann varId patterns term) = patterns

export
getTerm : Binding -> Tm
getTerm (MkBind ann varId patterns term) = term

export
getIdString : Binding -> String
getIdString (MkBind ann (MkId varIdStr) patterns term) = varIdStr


export
getBinding : Decl -> Maybe Binding
getBinding (MkUsing {}) = Nothing
getBinding (MkFunc _ _ _ binding) = Just binding
getBinding (MkFuncType {}) = Nothing
getBinding (MkData _ _ ) = Nothing
getBinding (MkMutual {}) = Nothing

export
getResultType : Ty -> Ty
getResultType ty@(TVar _ _ _) = ty
getResultType ty@(TCon _ _ _) = ty
getResultType ty@(TArrow _ l r) = getResultType r

export
getArgTypeList : Ty -> List Ty
getArgTypeList ty@(TVar _ _ _) = []
getArgTypeList ty@(TCon _ _ _) = []
getArgTypeList ty@(TArrow _ l r) = l :: getArgTypeList r

export
constructorsInCanonicalOrder : List Constr -> List Constr
constructorsInCanonicalOrder =
  sortBy (\ (MkConstr _ constrId1 _), (MkConstr _ constrId2 _) => compare constrId1 constrId2)

export
casesInCanonicalOrder : List CaseExpression -> List CaseExpression
casesInCanonicalOrder =
  sortBy (\ (MkCase _ pattern1 _), (MkCase _ pattern2 _) =>
    case (pattern1, pattern2) of
        (PatternConstr _ constrId1 _, PatternConstr _ constrId2 _) => compare constrId1 constrId2
        (PatternConstr _ _ _, _) => GT
        (_, PatternConstr _ _ _) => LT
        _ => EQ)

export
getCompModule : Program -> Maybe Module
getCompModule prog =
    case filter (\mod => mod.name == compModuleNamespace) prog.modules of
      [compModule] => Just compModule
      _ => Nothing

export
resultTy : Ty -> Ty
resultTy (TArrow a l r) = resultTy r
resultTy other = other

export
annotationTy : Ty -> Ann
annotationTy (TVar a _ _) = a
annotationTy (TArrow a _ _) = a
annotationTy (TCon a _ _) = a

export infixr 0 :=>
export
(:=>) : Ty -> Ty -> Ty
(:=>) t1 t2 = let an1 = annotationTy t1
                  an2 = annotationTy t2
              in TArrow (mergeAnnotations an1 an2) t1 t2

export
annotationTm : Tm -> Ann
annotationTm (TmVar a _) = a
annotationTm (TmHole a _) = a
annotationTm (TmAbs a _ _) = a
annotationTm (TmApp a _ _) = a
annotationTm (TmLet a _ _) = a
annotationTm (TmIf a _ _ _) = a
annotationTm (TmConstr a _ _ _) = a
annotationTm (TmCase a _ _) = a
annotationTm (TmLiteral a _ _) = a
annotationTm (TmPrim a _) = a
annotationTm (TmTuple a _) = a
annotationTm (TmSelect a _) = a
annotationTm (TmArray a _) = a
annotationTm (TmPick a _) = a
annotationTm (TmAmbiguous a _) = a
annotationTm (TmUsing a _ _ _) = a
annotationTm (TmDo a _) = a
annotationTm (TmIdiom a _) = a
annotationTm (TmBang a _) = a


export infixl 9 ***
export
(***) : Tm -> Tm -> Tm
(***) t1 t2 =   let an1 = annotationTm t1
                    an2 = annotationTm t2
                in TmApp (mergeAnnotations an1 an2) t1 t2

export
abstract : Id -> Tm -> Tm
abstract varId = TmAbs emptyAnn (PatternVar emptyAnn varId)

ifThenElse : Tm -> Tm -> Tm -> Tm
ifThenElse c p n = TmIf emptyAnn c p n

-- *** Instances
export
Eq Ty where
  (TArrow _ l1 r1) == (TArrow _ l2 r2) = l1 == l2 && r1 == r2
  (TVar _ vl r) == (TVar _ vr r') = vl == vr && r == r'
  (TCon _ idl v1) == (TCon _ idr v2) = idl == idr && length v1 == length v2
  _ == _ = False

export
app : Tm -> List Tm -> Tm
app head [] = head
app head (x :: xs) = app (TmApp emptyAnn head x) xs

||| Every function name claimed at the top level of the module.
export
covering
topLevelNames : List Decl -> SortedSet Id
topLevelNames ds = SortedSet.fromList (concatMap names ds)
  where
    names : Decl -> List Id
    names (MkFunc _ _ _ (MkBind _ n _ _)) = [n]
    names (MkFuncType _ n _) = [n]
    names (MkMutual _ inner) = concatMap names inner
    names _ = []
