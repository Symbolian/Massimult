
module LambdaMachine.Compile.Literals

import LambdaBase.Prim
import Lib.Names

import LambdaMachine.Compile.Errors

import Data.List1
import Data.Primitives.Views
import Data.SortedMap

import LambdaMachine.Annotation
import LambdaMachine.Check
import LambdaMachine.InferTypes
import LambdaMachine.Common
import LambdaMachine.Transform.PreUnliterate
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types

import Me.Russoul.Text.Range

import Lib.Id
import Lib.Pretty
import Lib.Other
import Lib.Directory
import Lib.Control.EitherSt

import Text.PrettyPrint.Prettyprinter.Doc

import LambdaMachine.Pretty

%default covering


strToMbPreferredNum : String -> Maybe PreferredNum
strToMbPreferredNum "Num.Nat.Nat" = Just Nat
strToMbPreferredNum "Num.BinNat.BinNat" = Just BinNat
strToMbPreferredNum "Num.BinRat.BinRat" = Just BinRat
strToMbPreferredNum "Num.BinPos.BinPos" = Just BinPos
strToMbPreferredNum "Num.BinInt.BinInt" = Just BinInt
strToMbPreferredNum "Num.Ternary.Ternary" = Just Ternary
strToMbPreferredNum "Num.Int.Int" = Just PrimInt
strToMbPreferredNum _ = Nothing

tyToPreferredNum : Ty -> Maybe PreferredNum
tyToPreferredNum (TVar x y rigid) = Nothing
tyToPreferredNum (TArrow x y z) = Nothing
tyToPreferredNum (TCon ann (MkId str) []) = strToMbPreferredNum str
tyToPreferredNum (TCon ann idx (x :: xs)) = Nothing

-- This can be extended for new literals
literalToTermHlp : Ann -> Literal -> Ty -> Either CompilerError Tm
literalToTermHlp ann (MkInt i) ty =
  case tyToPreferredNum ty of
    Nothing => Left (UntypedLiteral ann (MkInt i) ty)
    -- PrimInt keeps the literal: it is a machine integer, not a constructor term.
    -- mkPrimInt wraps to 64 bits at the source boundary.
    Just PrimInt => Right (TmPrim ann (mkPrimInt i))
    Just num => Right (literalIntToNum i num)
-- A Double literal is already the machine value; its (singleton) candidate
-- resolution guaranteed ty == Num.Double.Double.
literalToTermHlp ann (MkDouble d) ty = Right (TmPrim ann (MkPrimDouble d))
literalToTermHlp ann (MkStr s) ty = Right (TmPrim ann (MkPrimStr s))
-- *Crash "msg" is sugar for `error "msg"` (the strict user-error primop).
literalToTermHlp ann (MkCrash s) ty =
  Right (TmApp ann (TmPrim ann MkPrimError) (TmPrim ann (MkPrimStr s)))
literalToTermHlp ann badlit ty = Left (UnfittingLiteral ann ty badlit)

literalToTerm : Ann -> TypeEnv -> Literal -> LiteralId -> SortedMap LiteralId Ty ->
    Either CompilerError (SortedMap LiteralId Ty, Tm)
literalToTerm ann tenv literal litId lT =
  case lookup litId lT  of
    Nothing => Left (UnresolvedLiteral ann literal litId)
    Just ty =>
      let lT' = delete litId lT in Prelude.do
            tm <- literalToTermHlp ann literal ty
            pure (lT', tm)

mutual
  unliterateCase : TypeEnv -> CaseExpression ->
    EitherSt CompilerError (SortedMap LiteralId Ty) CaseExpression
  unliterateCase tenv (MkCase ann pttn tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (MkCase ann pttn tm')

  unliterateCases : TypeEnv -> List CaseExpression ->
    EitherSt CompilerError (SortedMap LiteralId Ty) (List CaseExpression)
  unliterateCases tenv = traverse (unliterateCase tenv)

  unliterateTm : TypeEnv -> Tm ->
    EitherSt CompilerError (SortedMap LiteralId Ty) Tm
  unliterateTm tenv t@(TmVar x y) = EitherSt.do pure t
  unliterateTm tenv t@(TmHole x y) = EitherSt.do pure t
  unliterateTm tenv (TmAbs x y tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (TmAbs x y tm')
  unliterateTm tenv (TmApp x tm1 tm2) = EitherSt.do
    tm1' <- unliterateTm tenv tm1
    tm2' <- unliterateTm tenv tm2
    pure (TmApp x tm1' tm2')
  unliterateTm tenv (TmLet ann bindings tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    bindings' <- unliterateBindings tenv bindings
    pure (TmLet ann bindings' tm')
  unliterateTm tenv (TmIf x tm1 tm2 tm3) = EitherSt.do
    tm1' <- unliterateTm tenv tm1
    tm2' <- unliterateTm tenv tm2
    tm3' <- unliterateTm tenv tm3
    pure (TmIf x tm1' tm2' tm3')
  unliterateTm tenv t@(TmConstr x y condArity condIndex) = EitherSt.do pure t
  unliterateTm tenv (TmCase x tm casexprs) = EitherSt.do
    tm' <- unliterateTm tenv tm
    casexprs' <- unliterateCases tenv casexprs
    pure (TmCase x tm' casexprs')
  unliterateTm tenv tm@(TmLiteral ann literal litId) = EitherSt.do
    litTm <- literalToTerm ann tenv literal litId
    pure litTm
  unliterateTm tenv t@(TmPrim x prim) = EitherSt.do pure t
  unliterateTm tenv (TmTuple ann lmt) = EitherSt.do
    lmt' <- unliterateLMTuple tenv lmt
    pure (TmTuple ann lmt')
  unliterateTm tenv t@(TmSelect x k) = EitherSt.do pure t
  unliterateTm tenv (TmArray ann lma) = EitherSt.do
    lma' <- unliterateLMArray tenv lma
    pure (TmArray ann lma')
  unliterateTm tenv t@(TmPick x k) = EitherSt.do pure t
  unliterateTm tenv t@(TmAmbiguous _ _) = EitherSt.pure t
  unliterateTm tenv t@(TmUsing x xs y tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (TmUsing x xs y tm')  -- we could just get rid of TmUsing here, and make it tm'?
  unliterateTm tenv t@(TmDo ann dblk) = EitherSt.do
    dblk' <- unliterateDoBlk tenv dblk
    pure (TmDo ann dblk')
  unliterateTm tenv t@(TmIdiom x tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (TmIdiom x tm')
  unliterateTm tenv t@(TmBang x tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (TmBang x tm')

  unliterateLMArray : TypeEnv -> LMArray ->
    EitherSt CompilerError (SortedMap LiteralId Ty) LMArray
  unliterateLMArray tenv (MkLMArray tm lma) = EitherSt.do
    tm' <- unliterateTm tenv tm
    lma' <- unliterateLMArray tenv lma
    pure ( MkLMArray tm' lma')
  unliterateLMArray tenv MkLMEmpty = EitherSt.do pure MkLMEmpty

  unliterateLMTuple : TypeEnv -> LMTuple ->
    EitherSt CompilerError (SortedMap LiteralId Ty) LMTuple
  unliterateLMTuple tenv (MkLMTuple tm lmt) = EitherSt.do
    tm' <- unliterateTm tenv tm
    lmt' <- unliterateLMTuple tenv lmt
    pure (MkLMTuple tm' lmt')
  unliterateLMTuple tenv MkLMUnit = EitherSt.do pure MkLMUnit

  unliterateDoClause : TypeEnv -> DoClause ->
    EitherSt CompilerError (SortedMap LiteralId Ty) DoClause
  unliterateDoClause tenv (DoBinder x y tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (DoBinder x y tm')
  unliterateDoClause tenv (DoExpr x tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (DoExpr x tm')
  unliterateDoClause tenv (DoLet x y tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (DoLet x y tm')

  unliterateDoClauses : TypeEnv -> List DoClause ->
    EitherSt CompilerError (SortedMap LiteralId Ty) (List DoClause)
  unliterateDoClauses tenv = traverse (unliterateDoClause tenv)

  unliterateDoBlk : TypeEnv -> DoBlock ->
    EitherSt CompilerError (SortedMap LiteralId Ty) DoBlock
  unliterateDoBlk tenv (MkDoBlock ann init (ann', tm)) = EitherSt.do
    init' <- unliterateDoClauses tenv init
    tm' <- unliterateTm tenv tm
    pure (MkDoBlock ann init' (ann', tm'))

  unliterateBinding : TypeEnv -> Binding ->
    EitherSt CompilerError (SortedMap LiteralId Ty) Binding
  unliterateBinding tenv (MkBind ann v pttns tm) = EitherSt.do
    tm' <- unliterateTm tenv tm
    pure (MkBind ann v pttns tm')

  unliterateBindings : TypeEnv -> List Binding ->
      EitherSt CompilerError (SortedMap LiteralId Ty) (List Binding)
  unliterateBindings tenv = traverse (unliterateBinding tenv)

mutual
  unliterateDecl : TypeEnv -> Decl -> EitherSt CompilerError (SortedMap LiteralId Ty) Decl
  unliterateDecl tenv dd@(MkUsing x xs prefnum) = EitherSt.do (pure dd)
  unliterateDecl tenv dd@(MkFuncType _ _ _) = EitherSt.do (pure dd)
  unliterateDecl tenv dd@(MkData x y) = EitherSt.do (pure dd)
  unliterateDecl tenv (MkMutual x xs) = EitherSt.do
    xs' <- unliterateDecls tenv xs
    pure (MkMutual x xs')
  unliterateDecl tenv (MkFunc x mk y binding) = EitherSt.do
    binding' <- unliterateBinding tenv binding
    pure (MkFunc x mk y binding')

  unliterateDecls : TypeEnv -> List Decl ->
    EitherSt CompilerError (SortedMap LiteralId Ty) (List Decl)
  unliterateDecls tenv = traverse (unliterateDecl tenv)

unliterateProgHlp : TypeEnv -> Program -> SortedMap LiteralId Ty -> Either CompilerError Program
unliterateProgHlp tenv prog@(MkProgram ann mainModuleName modules) literalTypes = do
  modules' <- for modules $ \mod' =>
    if mod'.name == compModuleNamespace
      then do (lits' , decls') <- unliterateDecls tenv mod'.decls literalTypes
              pure ({decls := decls'} mod')
      else pure mod'
  pure (MkProgram ann mainModuleName modules')

export
unliterateProg : Maybe (SortedMap LiteralId Ty) -> TypeEnv -> Program -> Program ->  Either CompilerError Program
unliterateProg Nothing tenv prog _  = Right prog
unliterateProg (Just lits) tenv prog _  = unliterateProgHlp tenv prog lits
