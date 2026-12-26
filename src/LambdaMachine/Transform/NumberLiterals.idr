module LambdaMachine.Transform.NumberLiterals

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
import LambdaMachine.Lang
import LambdaMachine.Pretty
import LambdaMachine.Types
import Lib.Control.St
import Lib.Id
import Lib.Other
import Lib.Pretty
import Lib.Directory
import Me.Russoul.Text.Range

import Text.PrettyPrint.Prettyprinter

%default covering

numberLiteral : Ann -> Literal -> Nat -> (Nat, Tm)
numberLiteral ann lit n = (n + 1, TmLiteral ann lit (MkLiteralId ann n))

mutual
  numberLiteralsLMArray : LMArray -> St Nat LMArray
  numberLiteralsLMArray (MkLMArray tm lma) = St.do
    tm' <- numberLiteralsTm tm
    lma' <- numberLiteralsLMArray lma
    pure (MkLMArray tm' lma')
  numberLiteralsLMArray MkLMEmpty = St.do (pure MkLMEmpty)

  numberLiteralsLMTuple : LMTuple -> St Nat LMTuple
  numberLiteralsLMTuple (MkLMTuple tm lmt) = St.do
    tm' <- numberLiteralsTm tm
    lmt' <-numberLiteralsLMTuple lmt
    pure (MkLMTuple tm' lmt')
  numberLiteralsLMTuple MkLMUnit = St.do (pure MkLMUnit)

  numberLiteralsCasexprs : List CaseExpression -> St Nat (List CaseExpression)
  numberLiteralsCasexprs cs = traverse numberLiteralsCasexpr cs

  numberLiteralsCasexpr : CaseExpression -> St Nat CaseExpression
  numberLiteralsCasexpr (MkCase x pttn tm) = St.do
    tm' <-numberLiteralsTm tm
    pure (MkCase x pttn tm')

  numberLiteralsTm : Tm -> St Nat Tm
  numberLiteralsTm tm@(TmVar x y) = St.do (pure tm)
  numberLiteralsTm tm@(TmHole x y) = St.do (pure tm)
  numberLiteralsTm (TmAbs x pttn tm) = St.do
    tm' <- numberLiteralsTm tm
    pure (TmAbs x pttn tm')
  numberLiteralsTm (TmApp x tm1 tm2) = St.do
    tm1' <- numberLiteralsTm tm1
    tm2' <- numberLiteralsTm tm2
    pure (TmApp x tm1' tm2')
  numberLiteralsTm (TmLet x bindings tm) = St.do
    bindings' <- numberLiteralsBindings bindings
    tm' <- numberLiteralsTm tm
    pure (TmLet x bindings' tm')
  numberLiteralsTm (TmIf x y z w) = error "no TmIf at numberLiteralsTm"
  numberLiteralsTm tm@(TmConstr x y condArity condIndex) = St.do (pure tm)
  numberLiteralsTm (TmCase x tm xs) = St.do
    tm' <- numberLiteralsTm tm
    xs' <- numberLiteralsCasexprs xs
    pure (TmCase x tm' xs')
  numberLiteralsTm (TmLiteral ann lit _) = numberLiteral ann lit
  numberLiteralsTm tm@(TmPrim x y) = St.do (pure tm)
  numberLiteralsTm (TmTuple x lmt) = St.do
    lmt' <- numberLiteralsLMTuple lmt
    pure (TmTuple x lmt')
  numberLiteralsTm tm@(TmSelect x k) = St.do (pure tm)
  numberLiteralsTm (TmArray x lma) = St.do
    lma' <- numberLiteralsLMArray lma
    pure (TmArray x lma')
  numberLiteralsTm tm@(TmPick x k) = St.do (pure tm)
  numberLiteralsTm tm@(TmAmbiguous _ _) = St.do (pure tm)
  numberLiteralsTm tm@(TmUsing x xs prefnum tm') = St.do (pure tm)
  numberLiteralsTm tm@(TmDo x y) = St.do (pure tm)
  numberLiteralsTm tm@(TmIdiom x y) = St.do (pure tm)
  numberLiteralsTm tm@(TmBang x y) = St.do (pure tm)

  numberLiteralsBindings : List Binding -> St Nat (List Binding)
  numberLiteralsBindings xs = traverse numberLiteralsBinding xs

  {- [] n = (n , [])
  numberLiteralsBindings (x :: xs) n =
    let (n' , x') = numberLiteralsBinding x n
        (n'' , xs') = numberLiteralsBindings xs n'
    in (n'', x' :: xs') -}

  numberLiteralsBinding : Binding -> St Nat Binding
  numberLiteralsBinding (MkBind ann x lhs rhs) = St.do
    rhs' <- numberLiteralsTm rhs
    pure (MkBind ann x lhs rhs')

mutual
  numberLiteralsDecl : Decl -> St Nat Decl
  numberLiteralsDecl tm@(MkUsing _ _ _) = St.do (pure tm)
  numberLiteralsDecl tm@(MkFuncType _ _ _) = St.do (pure tm)
  numberLiteralsDecl (MkFunc ann mk ty binding) = St.do
    binding' <- numberLiteralsBinding binding
    pure (MkFunc ann mk ty binding')
  numberLiteralsDecl tm@(MkData _ _) = St.do (pure tm)
  numberLiteralsDecl (MkMutual x xs) = St.do
    xs' <- numberLiteralsDecls xs
    pure (MkMutual x xs')

  numberLiteralsDecls : List Decl -> St Nat (List Decl)
  numberLiteralsDecls decls = traverse numberLiteralsDecl decls

numberLiteralsModules : List Module -> St Nat (List Module)
numberLiteralsModules [] = St.do (pure [])
numberLiteralsModules (x@(MkModule annotation name imports decls) :: xs) =
  if name == compModuleNamespace
    then St.do
      decls' <- numberLiteralsDecls decls
      pure (({decls := decls'} x) :: xs)
    else St.do
      xs' <- numberLiteralsModules xs
      pure (x :: xs')

export
numberLiteralsProg : Program -> Program
numberLiteralsProg (MkProgram ann mainModuleName modules) =
  MkProgram ann mainModuleName (snd (numberLiteralsModules modules 1))