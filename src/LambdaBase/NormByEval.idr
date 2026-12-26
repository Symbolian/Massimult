module LambdaBase.NormByEval

import LambdaBase.Prim

import Data.Bits
import Data.List
import Data.SnocList
import Data.SortedMap

import LambdaBase.Lang
import Lib.Control.St
import Lib.Id
import Lib.Other

%default covering

public export
data Val : Type where
  VTuple   : List Val -> Val
  ||| Constructor name (kept for readback), index, payload.
  VInj     : Id -> Nat -> Val -> Val
  VClosure : SnocList (Id, Val) -> Id -> LBTm -> Val
  VY       : Nat -> SnocList Val -> Val
  VSelect  : Nat -> Val
  VPrim    : Prim -> Val
  ||| Partially applied strict primitive operation, accumulating until arity.
  VPrimOp  : Prim -> SnocList Val -> Val
  VVar     : Id -> Val  -- neutral variable, used during reification of closures

-- Most-recently-bound variable is at the right (snoc) end,
-- so extension is O(1) and shadowing is automatic.
public export
Env : Type
Env = SnocList (Id, Val)

private
envLookup : Id -> Env -> Maybe Val
envLookup _ Lin                 = Nothing
envLookup x (rest :< (y, v))   = if x == y then Just v else envLookup x rest

private
listIndex : Nat -> List a -> Maybe a
listIndex _     []        = Nothing
listIndex Z     (x :: _)  = Just x
listIndex (S n) (_ :: xs) = listIndex n xs

private
lookupBranch : Nat -> LBBranches -> Maybe (Id, LBTm)
lookupBranch _ MkLBNoBranches                 = Nothing
lookupBranch Z (MkLBBranches _ x rhs _)      = Just (x, rhs)
lookupBranch (S k) (MkLBBranches _ _ _ rest) = lookupBranch k rest

||| Counts one reduction step (beta application, fixpoint unfold, select, inject),
||| gated behind `debugLevel .&. 1`, since bumping a counter on every
||| single step has a real cost and shouldn't happen unless asked for.
private
incReductionsIf : Int -> St Int ()
incReductionsIf debugLevel = when (debugLevel .&. 1 == 1) (update (+ 1))

||| `foldl` threaded through `St` -- each step depends on the previous result, which
||| `Lib.Control.St`'s `List.traverse`/`sequence` (independent, collecting) can't express.
private
foldlSt : (b -> a -> St s b) -> b -> List a -> St s b
foldlSt f acc [] = pure acc
foldlSt f acc (x :: xs) = St.do
  acc' <- f acc x
  foldlSt f acc' xs

-- Primop fire result as a Val; error results abort loudly.
fireVal : Int -> Prim -> Maybe PrimOpResult -> St Int Val
fireVal debugLevel p res = St.do
  incReductionsIf debugLevel
  pure (go res)
  where
    go : Maybe PrimOpResult -> Val
    go (Just (PrimOpPrim r)) = VPrim r
    go (Just (PrimOpBool bv)) =
      if bv then VInj (MkId "Data.Bool.True") 1 (VTuple []) else VInj (MkId "Data.Bool.False") 0 (VTuple [])
    go (Just (PrimOpTuple ps)) = VTuple (map VPrim ps)
    go (Just PrimOpDivByZero) = error ("applyVal: " ++ show p ++ ": division by zero")
    go (Just PrimOpInvalidConversion) =
      error ("applyVal: " ++ show p ++ ": invalid conversion (NaN/infinite/out of range)")
    go (Just PrimOpIndexRange) = error ("applyVal: " ++ show p ++ ": index out of range")
    go (Just (PrimOpError msg)) = error ("applyVal: error: " ++ msg)
    go (Just (PrimOpFileError msg)) = error ("applyVal: file error: " ++ msg)
    go (Just (PrimOpSocketError msg)) = error ("applyVal: socket error: " ++ msg)
    go Nothing = error "applyVal: primop applied to non-primitive value"

mutual
  applyValWith : Int -> LBFuncTable -> Val -> Val -> St Int Val
  applyValWith debugLevel funcs (VClosure env x body) arg = St.do
    incReductionsIf debugLevel
    evalWith debugLevel funcs (env :< (x, arg)) body
  applyValWith debugLevel funcs (VY n args) arg = St.do
    let newArgs = args :< arg
    if length newArgs < n
      then pure (VY n newArgs)
      else case toList newArgs of
             fVal :: restArgs => St.do
               incReductionsIf debugLevel
               foldlSt (applyValWith debugLevel funcs) fVal (VY n [< fVal] :: restArgs)
             [] => error "applyVal: VY unfold with empty args"
  applyValWith debugLevel funcs (VSelect p) arg0 = St.do
    arg <- demand debugLevel funcs arg0
    case arg of
      VTuple vs =>
        case listIndex (minus p 1) vs of
          Just v  => St.do
            incReductionsIf debugLevel
            pure v
          Nothing => error "applyVal: VSelect index out of bounds"
      _ => error "applyVal: VSelect applied to non-tuple"
  applyValWith debugLevel funcs (VPrim p) _ = error "applyVal: primitive data is not applicable"
  applyValWith debugLevel funcs (VPrimOp p args) arg = St.do
    let args' = args :< arg
    if length args' < arityPrimitiveNat p
      then pure (VPrimOp p args')
      else if isTupleOp p then error ("applyVal: " ++ show p ++ ": a tuple operation runs on engine Matrima only")
      else if isStorePrim p
        then error ("applyVal: " ++ show p ++ ": a store runs on engine Matrima only")
      else case toList args' of
             [VPrim a] => fireVal debugLevel p (applyPrimOp1 p a)
             [VPrim a, VPrim b] => fireVal debugLevel p (applyPrimOp2 p a b)
             [VPrim a, VPrim b, VPrim c] => fireVal debugLevel p (applyPrimOp3 p a b c)
             _ => error "applyVal: primop applied to non-primitive value"
  applyValWith debugLevel funcs (VVar _) _ = error "applyVal: stuck neutral variable"
  applyValWith debugLevel funcs _ _         = error "applyVal: applied non-function"

  evalWith : Int -> LBFuncTable -> Env -> LBTm -> St Int Val
  evalWith debugLevel funcs env (LApp f e) = St.do
    f' <- evalWith debugLevel funcs env f
    e' <- evalWith debugLevel funcs env e
    applyValWith debugLevel funcs f' e'
  evalWith debugLevel funcs env (LVar x)             =
    case envLookup x env of
      Just v  => pure v
      Nothing => error ("eval: unbound variable " ++ show x)
  evalWith debugLevel funcs env (LAbs x body)        = pure (VClosure env x body)
  evalWith debugLevel funcs env (LY n)               = pure (VY n [<])
  evalWith debugLevel funcs env (LCall name)         =
    case lookup name funcs of
      Just body => evalWith debugLevel funcs [<] body
      Nothing   => error ("eval: unbound function " ++ show name)
  evalWith debugLevel funcs env (LSelect p)          = pure (VSelect p)
  evalWith debugLevel funcs env (LInj tag idx t)     = St.do
    v <- evalWith debugLevel funcs env t
    incReductionsIf debugLevel
    pure (VInj tag idx v)
  evalWith debugLevel funcs env (LTuple tuple)       = St.do
    vs <- List.traverse (evalWith debugLevel funcs env) (LBTuple.toList tuple)
    pure (VTuple vs)
  evalWith debugLevel funcs env (LCase scrutinee bs) = St.do
    v0 <- evalWith debugLevel funcs env scrutinee
    v <- demand debugLevel funcs v0
    case v of
      VInj _ k v' =>
        case lookupBranch k bs of
          Just (x, rhs) => evalWith debugLevel funcs (env :< (x, v')) rhs
          Nothing       => error "eval: no matching branch"
      _ => error "eval: LCase scrutinee is not an injection"
  -- Applicable primops start as an empty accumulator; everything else
  -- (data ints, select, unit, holes) stays a plain VPrim.
  evalWith debugLevel funcs env (LPrim p) =
    if isPrimOp p then pure (VPrimOp p [<]) else pure (VPrim p)
  -- Reference semantics only -- par changes scheduling, not the result,
  -- so this evaluator (used for -t reference-checking, not any compiled
  -- engine) treats it exactly like ordinary sequential application.

  -- A recursive constant (`loop = More (Delay loop)`, Y at arity 1) reaches its uses as a
  -- saturated VY: unfolded where a value is inspected (Y f = f (Y f), on demand).
  demand : Int -> LBFuncTable -> Val -> St Int Val
  demand debugLevel funcs v@(VY n args) =
    if n > 0 && length args == n
      then case toList args of
             fVal :: restArgs => St.do
               incReductionsIf debugLevel
               v' <- foldlSt (applyValWith debugLevel funcs) fVal (VY n [< fVal] :: restArgs)
               demand debugLevel funcs v'
             [] => pure v
      else pure v
  demand debugLevel funcs v = pure v

||| Evaluate a closed term with no top-level functions in scope (existing behaviour).
export
applyVal : Val -> Val -> Val
applyVal f arg = St.eval (applyValWith 0 empty f arg) 0

||| Evaluate a closed term with no top-level functions in scope (existing behaviour).
export
eval : Env -> LBTm -> Val
eval env tm = St.eval (evalWith 0 empty env tm) 0

export
nbeEval : LBTm -> Val
nbeEval = eval [<]

||| Evaluate a term against a whole `LBProgram`, resolving `LCall`s against its functions.
export
nbeEvalProg : LBProgram -> LBTm -> Val
nbeEvalProg prog tm = St.eval (evalWith 0 (lbFuncTable prog) [<] tm) 0

-- Embed a value back into a term. Opens closures using the original bound variable.
mutual
  reifyWith : LBFuncTable -> Val -> LBTm
  reifyWith funcs (VTuple vs)           = LTuple (LBTuple.fromList (map (reifyWith funcs) vs))
  reifyWith funcs (VInj c k v)          = LInj c k (reifyWith funcs v)
  reifyWith funcs (VClosure env x body) =
    LAbs x (reifyWith funcs (St.eval (evalWith 0 funcs (env :< (x, VVar x)) body) 0))
  reifyWith funcs (VY n args)           = app (LY n) (map (reifyWith funcs) (toList args))
  reifyWith funcs (VSelect p)           = LSelect p
  reifyWith funcs (VPrim p)             = LPrim p
  reifyWith funcs (VPrimOp p args)      = app (LPrim p) (map (reifyWith funcs) (toList args))
  reifyWith funcs (VVar x)              = LVar x

export
reify : Val -> LBTm
reify = reifyWith empty

export
normalise : LBTm -> LBTm
normalise = reify . nbeEval

||| Normalise a term against a whole `LBProgram`, resolving `LCall`s against its
||| functions. Also returns the number of reduction steps taken (beta applications,
||| fixpoint unfolds, selects, injects -- only actually counted when `debugLevel .&. 1`
||| is set, see `incReductionsIf`), for reporting.
export
normaliseProg : Int -> LBProgram -> LBTm -> (LBTm, Int)
normaliseProg debugLevel prog tm =
  let (count, val) = St.run (evalWith debugLevel (lbFuncTable prog) [<] tm) 0
  in (reifyWith (lbFuncTable prog) val, count)
