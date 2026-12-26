module LambdaMachine.Compile.Errors

import LambdaBase.EvalError

import Data.Fin
import Data.List

import LambdaMachine.Annotation
import LambdaMachine.Common
import LambdaMachine.Lang
import LambdaMachine.Pretty

import Lib.Id
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default covering


||| Compiler warnings are generated with checks, but doesn't stop the compiler at this point.
public export
data CompilerWarning : Type where
  ShadowGlobal :  Ann -> Id -> CompilerWarning
  ShadowLocal :  Ann -> Id -> CompilerWarning
  NoMain : CompilerWarning
  UnmatchedForwardDecl : Ann -> Id -> CompilerWarning

export
Show CompilerWarning where
  show (ShadowGlobal ann id) = "Shadow \"" ++ show id ++ "\" (global)"
  show (ShadowLocal ann id) = "Shadow \"" ++ show id ++ "\" (local)"
  show NoMain = "Missing main function warning"
  show (UnmatchedForwardDecl ann id) = "Forward declaration \"" ++ show id ++ "\" has no matching definition"

||| CompilerErrors stop the compiler from continuing
public export
data CompilerError : Type where
-- Namespaces
  IllegalQualified : Ann -> Id -> CompilerError
  NotFound : Ann -> Id -> CompilerError
  Ambiguous : Ann -> Id -> List Id -> CompilerError
  AmbiguousDisambiguationContext : Ann -> List VarId -> CompilerError
-- Patterns
  IncompletePattern : Ann -> CompilerError
  UnreachablePattern : Ann -> CompilerError
  PatternSizeDiffers : Ann -> CompilerError
  VarWithConstructors : Ann -> CompilerError
  ConstructorsMissing : Ann -> List Id -> CompilerError
  UnknownConstructor : Ann -> Id -> CompilerError
-- Type Checking
  UnificationFail :  Ann -> Ty -> Ty -> CompilerError
  TypeSizeFail :  Ann -> Ty -> CompilerError
  InfiniteType : Ann -> TypeVarId -> Ty -> CompilerError
  UnboundVariable : Ann -> TypeVarId -> CompilerError
  UnboundType : Ann -> TypeId -> CompilerError
  TypeArityMismatch : Ann -> TypeId -> CompilerError
  RepeatVariable : Ann -> VarId -> CompilerError
  CoverageFailure : Ann -> VarId -> CompilerError
-- Blocks
  BadMutual : Ann -> CompilerError
-- Literals
  UnfittingLiteral : Ann -> Ty -> Literal -> CompilerError
  UnresolvedLiteral : Ann -> Literal -> LiteralId -> CompilerError
  UnresolvedLiteralId : Ann -> CompilerError
  AmbiguousTypes : Ann -> List Ty -> CompilerError
  AmbiguousFunction : Ann -> List VarId -> CompilerError
  UntypedLiteral : Ann ->  Literal -> Ty -> CompilerError
  MalformedNat : Tm -> CompilerError
  LiteralArityMismatch : CompilerError
-- Eval
  EvalError : EvalError -> CompilerError
-- Other
  TypeEnvMissing : CompilerError
  ProgrammMissing : CompilerError
  TypeMissing : Id -> CompilerError
  KindMissing : Id -> CompilerError
  MainMissing : CompilerError
  LBTmMissing : CompilerError
  LBProgramMissing : CompilerError
  ConstructorIndexMissing : Ann -> Tm -> CompilerError
  EvalResultMissing : CompilerError
  EngineMissing : CompilerError
  Unexpected : Ann -> Tm -> CompilerError
  FreeVariablesFound : List Id -> CompilerError
  CombinatorContainsVars : List Id -> String -> CompilerError
  UnsupportedBase : (baseName : String) -> CompilerError
  MetalError : String -> CompilerError
  ||| An error of an engine or an endpoint, by its text.
  EngineError : String -> CompilerError
  OtherError : Ann -> String -> CompilerError
-- Reconstructor
  ConstructorReconstructionError : Tm -> CompilerError
  LiteralReconstructionError : Tm -> CompilerError
  ConstructorArityMismatch : Id -> Ty -> Nat -> CompilerError
  ConstructorNotFound : Ty -> Nat -> CompilerError
  ConstructorSelectorNotFound : Ty -> Id -> CompilerError
-- Stats
  FileError : String -> CompilerError


export
covering
Show CompilerError where
  show (IllegalQualified ann id) = "IllegalQualified " ++ show id
  show (NotFound ann id) = "Not Found " ++ show id
  show (Ambiguous ann id opts) = "Ambiguous name: " ++ show id ++ ", candidates: " ++ show opts
  show (AmbiguousDisambiguationContext ann list) = "Ambiguous disambiguation context: " ++ show list

  show (IncompletePattern ann) = "IncompletePattern"
  show (UnreachablePattern ann) = "UnreachablePattern"
  show (PatternSizeDiffers ann) = "PatternSizeDiffers"
  show (VarWithConstructors ann) = " Dissalowed mix of var with constructor in pattern"
  show (ConstructorsMissing ann ids) = " Dissalowed absence of constructors " ++ concat (intersperse " " (map show ids))
  show (UnknownConstructor ann id) = " Unknown constructors " ++ show id

  show (InfiniteType ann tv ty) = "Infinite type for " ++ show tv ++ " in " ++ show (prettyTy {ann = ()} 0 ty)
  show (UnificationFail ann ty1 ty2) = "Unification fail of " ++ show (prettyTy {ann = ()} 0 ty1) ++ " with " ++ show (prettyTy {ann = ()} 0 ty2)
  show (TypeSizeFail ann ty1) = "Type var length differ " ++ show (prettyTy {ann = ()} 0 ty1)
  show (UnboundVariable ann tv) = "Unbound variable " ++ show tv ++ "\n"
  show (UnboundType ann ty) = "Unbound type " ++ show ty ++ "\n"
  show (TypeArityMismatch ann ty) = "Type arity mismatch for " ++ show ty ++ "\n"

  show (RepeatVariable ann varid) = "The variable " ++ show varid ++ " appears twice in the clause"
  show (CoverageFailure ann id) = "Function " ++ show id ++ " is not covering"

  show (BadMutual ann) = "Bad mutual block"

  show (UnfittingLiteral ann ty lit) = "Unfitting literal type " ++ show (prettyTy {ann = ()} 0 ty) ++ " literal " ++ show (pretty {ann = ()} lit)
  show (UnresolvedLiteral ann lit litid) = "Unresolved literal " ++ show (pretty {ann = ()} lit) ++ " with Id of " ++ show (pretty {ann = ()} litid )
  show (UnresolvedLiteralId ann) = "Unresolved literalId"
  show (AmbiguousTypes ann tys) = "Ambiguous numeric literal, could be: " ++ concat (intersperse ", " (map (\ty => show (prettyTy {ann = ()} 0 ty)) tys))
  show (AmbiguousFunction ann names) = "Ambiguous function, could be: " ++ concat (intersperse ", " (map show names))
  show (UntypedLiteral ann lit ty) = "Untyped Literal " ++ show (pretty {ann = ()} lit) ++ " with Ty of " ++ show (prettyTy {ann = ()} 0 ty)
  show (MalformedNat tm) = "Malformed Nat " ++ show (prettyTm 0 {ann = ()} tm)
  show LiteralArityMismatch = "Literal arity mismatch"


  show (EvalError err) = show err

  show TypeEnvMissing = "Type environment missing"
  show ProgrammMissing = "Programm is missing"
  show (TypeMissing id) = "Type missing for " ++ show id
    ++ " (missing import of the defining module? Comparison primops return Data.Bool.Bool -- add `import Data.Bool`)"
  show (KindMissing id) = "Kind missing for " ++ show id
  show MainMissing = "Missing main function error: a module without main loads, but there is nothing to compile or evaluate"
  show LBTmMissing = "Lambda base term missing"
  show LBProgramMissing = "Lambda base program missing"
  show (ConstructorIndexMissing ann tm) = "Constructor index missing " ++ show (prettyTm {ann = ()} 0 tm) ++ "\n"
  show EvalResultMissing = "Evalutaion result missing"
  show EngineMissing = "Evaluation Engine missing"
  show (Unexpected ann tm) = "Unexpected term encountered " ++ show (prettyTm {ann = ()} 0 tm) ++ "\n"
  show (FreeVariablesFound ids) = "Free variables found " ++ concat (intersperse " " (map show ids))
  show (CombinatorContainsVars ids str) = "Combinator contains variables " ++ concat (intersperse " " (map show ids)) ++ " " ++ str
  show (UnsupportedBase baseName) = "Base is not supported: \{baseName}"
  show (MetalError err) = "Error in metal evaluation: \{err}"
  show (EngineError err) = err
  show (OtherError ann err) = err

  show (ConstructorReconstructionError tm) = "Constructor reconstruction error " ++ show (prettyTm {ann = ()} 0 tm)
  show (LiteralReconstructionError tm) = "Literal reconstruction error " ++ show (prettyTm {ann = ()} 0 tm)
  show (ConstructorArityMismatch id ty ind) =
    "Constructor arity mismatch " ++ show id ++ " type " ++ show (prettyTy {ann = ()} 0 ty) ++ " arity " ++ show ind
  show (ConstructorNotFound ty ind) = "Constructor not found, type " ++ show (prettyTy {ann = ()} 0 ty) ++ " index " ++ show ind
  show (ConstructorSelectorNotFound ty id) = "Constructor selector not found " ++ show (prettyTy {ann = ()} 0 ty) ++ " selector " ++ show id

  show (FileError str) = "File error " ++ str

export
getAnnotation : CompilerError -> Maybe Ann

getAnnotation (IllegalQualified ann _) = Just ann
getAnnotation (NotFound ann _) = Just ann
getAnnotation (Ambiguous ann _ _) = Just ann
getAnnotation (AmbiguousDisambiguationContext ann _) = Just ann

getAnnotation (IncompletePattern ann) = Just ann
getAnnotation (UnreachablePattern ann) = Just ann
getAnnotation (PatternSizeDiffers ann) = Just ann
getAnnotation (VarWithConstructors ann) = Just ann
getAnnotation (ConstructorsMissing ann ids) = Just ann
getAnnotation (UnknownConstructor ann id) = Just ann
getAnnotation (ConstructorIndexMissing ann id) = Just ann

getAnnotation (InfiniteType ann tv ty) = Just ann
getAnnotation (UnificationFail ann ty1 ty2) = Just ann
getAnnotation (TypeSizeFail ann ty1) = Just ann
getAnnotation (UnboundVariable ann tv) = Just ann
getAnnotation (UnboundType ann ty) = Just ann
getAnnotation (TypeArityMismatch ann ty) = Just ann
getAnnotation (RepeatVariable ann varid) = Just ann
getAnnotation (CoverageFailure ann id) = Just ann

getAnnotation (BadMutual ann) = Just ann

getAnnotation (UnfittingLiteral ann ty lit) = Just ann
getAnnotation (UnresolvedLiteral ann lit litid) = Just ann
getAnnotation (UnresolvedLiteralId ann) = Just ann
getAnnotation (AmbiguousTypes ann _) = Just ann
getAnnotation (AmbiguousFunction ann _) = Just ann
getAnnotation (UntypedLiteral ann lit ty) = Just ann
getAnnotation (MalformedNat tm) = Nothing
getAnnotation LiteralArityMismatch = Nothing
getAnnotation (EvalError err) = Nothing

getAnnotation TypeEnvMissing = Nothing
getAnnotation ProgrammMissing = Nothing
getAnnotation (TypeMissing id) = Nothing
getAnnotation (KindMissing id) = Nothing
getAnnotation MainMissing = Nothing
getAnnotation LBTmMissing = Nothing
getAnnotation LBProgramMissing = Nothing
getAnnotation EvalResultMissing = Nothing
getAnnotation EngineMissing = Nothing
getAnnotation (Unexpected ann tm) = Just ann
getAnnotation (FreeVariablesFound ids) = Nothing
getAnnotation (CombinatorContainsVars ids str) = Nothing
getAnnotation (UnsupportedBase {}) = Nothing
getAnnotation (MetalError {}) = Nothing
getAnnotation (EngineError _) = Nothing
getAnnotation (OtherError ann _) = Just ann

getAnnotation (ConstructorReconstructionError tm) = Nothing
getAnnotation (LiteralReconstructionError tm) = Nothing
getAnnotation (ConstructorArityMismatch id ty ind) = Nothing
getAnnotation (ConstructorNotFound ty ind) = Nothing
getAnnotation (ConstructorSelectorNotFound ty id) = Nothing

getAnnotation (FileError str) = Nothing

