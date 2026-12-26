module ToLambdaBase

-- Translates the compiler's erased Cases IR (NamedCExp / NamedDef) into a
-- Massimult LambdaBase program, written in the `lambdabase` S-expression
-- format that Massimult reads with `LambdaBase.SExp` (the format is described
-- in ../README.md). The output is untyped: nothing here needs the program to be
-- Hindley-Milner typable, only to stay within the supported primitives.
--
-- This module holds the translation of expressions (`tm` and the case rules), the
-- definitions, the constructor families and the driver (`lambdaBaseText`); the parts
-- it builds on are the modules `IdrisLB.*` (docs/Idris2-to-LambdaBase.md 4.9).

import Compiler.Common
import Control.Monad.Reader
import Control.Monad.State
import Core.CompileExpr
import Core.Context
import Core.FC
import Core.Name
import Core.Options
import Core.TT
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String
import Data.Vect
import GeneratedData
import Idris.Syntax
import Libraries.Data.ANameMap
import Libraries.Utils.Path
import NamedDump
import System.File
import System.Info
import IdrisLB.SExp
import IdrisLB.Stdio
import IdrisLB.State
import IdrisLB.Prims
import IdrisLB.Analysis
import IdrisLB.Helpers
import IdrisLB.PostPass
import IdrisLB.Enums
import IdrisLB.Specialise
import IdrisLB.Term
import IdrisLB.Simplify

%default covering

mutual
  tm : NamedCExp -> T SExp
  tm (NmLocal _ n) = do
    env <- ask
    pure (fromMaybe (atom (localId n)) (lookup n env.fieldSel))
  tm (NmRef _ n) = do
    env <- ask
    case lookup n env.effects.cafs of
      Just i => pure (app (SList [atom "sel", nat (cast i)]) [atom runtimeName])
      Nothing => do
        let g = globalId n
        change { calls $= insert g }
        pure (app (call g) (runtimeArg env n))
  tm e@(NmLam {}) = do
    let (xs, body) = collectLams e
    case etaReduce xs body of
      Just e' => tm e'
      Nothing => do
        b <- binding xs (tm body)
        pure (lams (map localId xs) b)
  tm (NmLet _ x v b) = letIn tm x v b
  tm (NmApp fc f as) = do
    env <- ask
    case saturatedStdio f as of
      Just p => withArgs as (\as' => pure (primCall p (firedWith p as')))
      Nothing => case inlinedDivision env f as of
        Just e => tm e
        Nothing => do
          cmp <- inlinedComparison env f as
          case cmp of
            Just cf =>
              -- a Bool constructor is the comparison's Bool; the 0/1 of the primitive its value
              if cf.givesBool then comparerCall cf as else boolToInt <$> comparerCall cf as
            Nothing => do
              f' <- tm f
              withArgs as (\as' => pure (app f' as'))
    where
    -- a saturated call of a function that only compares two of its parameters
    -- (`comparers`), such as `<_Ord_Int`: its comparison, here, as what the call
    -- returns. Not for an exact Integer, whose comparison is a larger term than the call.
    inlinedComparison : Env -> NamedCExp -> List NamedCExp -> T (Maybe Comparer)
    inlinedComparison env (NmRef _ n) as =
      case lookup n env.comparers of
        Just cf =>
          if length cf.params /= length as then pure Nothing else do
            ex <- exactType cf.ty
            pure (if ex then Nothing else Just cf)
        Nothing => pure Nothing
    inlinedComparison _ _ _ = pure Nothing

    -- a saturated call of a `divisionWrapper`: its `div` or `mod`, here
    inlinedDivision : Env -> NamedCExp -> List NamedCExp -> Maybe NamedCExp
    inlinedDivision env (NmRef _ n) [x, y] = do
      (isMod, ty) <- lookup n env.divisions
      guard (not (takesRuntime env n))
      pure (NmOp fc (if isMod then Mod ty else Div ty) [x, y])
    inlinedDivision _ _ _ = Nothing
  tm (NmCon _ n _ _ as) =
    withArgs as (\as' => do
      i <- conIndex n
      pure (SList [atom "inj", atom (globalId n), nat i, SList (atom "tuple" :: as')]))
  tm (NmOp _ o as) =
    case (division o, toList as) of
      (Just (isMod, ty), [x, d]) => do
        -- an exact Integer keeps its own helpers; a checked one its overflow test
        -- of `div` by -1, the one division that can overflow
        m <- integerModeOf ty
        case literalDivisor d of
          Just c =>
            if m == Just ExactInt || (m == Just CheckedInt && not isMod && c == -1)
               then withArgs [x, d] (primOp o)
               else withArgs [x] (\xs => case xs of
                      [x'] => pure (literalDivision isMod c x')
                      _ => unsupported "internal: a division lost its dividend")
          Nothing => withArgs [x, d] (primOp o)
      _ => do
        ex <- exactIn o
        case (if ex then Nothing else wrapsTo o) of
          Just n => withArgsBy (lowArgs n o (toList as)) (primOp o)
          Nothing => withArgs (toList as) (primOp o)
  -- `System.Info.os`, which `System.File`'s modes read (`isWindows`): the system the
  -- translation runs on, as Idris's backends answer with the one they compiled for
  tm (NmExtPrim _ n []) =
    if show n == "System.Info.prim__os" then pure (strLit os)
                                        else unsupported ("external primitive " ++ show n)
  tm (NmExtPrim _ n _) = unsupported ("external primitive " ++ show n)
  tm (NmForce _ _ e) = do
    e' <- tm e
    pure (app e' [unit])
  tm (NmDelay _ _ e) = do
    e' <- tm e
    pure (lams ["%%delay"] e')
  tm (NmConCase _ sc alts dflt) = conCase tm sc alts dflt
  tm (NmConstCase _ sc alts dflt) = constCase tm sc alts dflt
  tm (NmPrimVal _ c) = constant c
  tm (NmErased _) = do
    env <- ask
    pure (fromMaybe unit env.erasedWorld)
  tm (NmCrash _ msg) = pure (errorTm msg)

  ||| Translates the arguments `as` for `use`, left to right. Idris evaluates arguments
  ||| before the call, so one that may run an `unsafePerformIO` is evaluated here too:
  ||| lazily it would fire late, or never if the callee ignores it.
  withArgs : List NamedCExp -> (List SExp -> T SExp) -> T SExp
  withArgs as = withArgsBy (map (\a => (tm a, a)) as)

  ||| `withArgs` with a translation of its own for each argument.
  withArgsBy : List (T SExp, NamedCExp) -> (List SExp -> T SExp) -> T SExp
  withArgsBy [] use = use []
  withArgsBy ((ta, a) :: as) use = do
    env <- ask
    a' <- ta
    if firesEffects env a
       then do
         box <- freshBox
         boxCase a' box <$> withArgsBy as (use . (boxed box ::))
       else withArgsBy as (use . (a' ::))

  ||| The operands of `o` for a consumer that reads only their `n` low bits
  ||| (`lowOperands`): each by `tmLow`, a shift count as it is.
  lowArgs : Integer -> PrimFn arity -> List NamedCExp -> List (T SExp, NamedCExp)
  lowArgs n o = zipWith (\low, a => (if low then tmLow n a else tm a, a)) (lowOperands o)

  ||| `e` for a consumer that reads only its `n` low bits: an operation that keeps low
  ||| bits (`lowOp`) on a type at least that wide leaves its own result unwrapped, since
  ||| the consumer wraps (4.6). `x * a + c` on `Int8` wraps once, after the `+`, and
  ||| `cast {to = Int8} (x + y)` on `Int16` once, in the cast.
  tmLow : Integer -> NamedCExp -> T SExp
  tmLow n e@(NmOp _ o as) = do
    ex <- exactIn o
    case lowOp o of
      Just (m, raw) =>
        if m >= n && not ex then withArgsBy (lowArgs n o (toList as)) (pure . raw) else tm e
      Nothing => tm e
  tmLow _ e = tm e

  ||| `let x = v in b`. The IR has no World threading: `a >> b` is
  ||| `\w => let act = a w in b w`, in order only because Idris's `let` is strict,
  ||| and a lazy engine would never run the unused `act`. So in a program with stdio,
  ||| a `let` that sequences effects (`sequencesEffects`) or may run an `unsafePerformIO`
  ||| (`firesEffects`) evaluates its value first. Every other `let` stays a redex: forcing
  ||| those too would serialise work engine Matrima otherwise runs in parallel
  ||| (one benchmark lost all its speedup).
  ||| A strict let of a saturated stdio call (`saturatedStdio`) forces the primitive
  ||| itself, and a `()` it returns is that constant, not a field of the box.
  letIn : (NamedCExp -> T SExp) -> Name -> NamedCExp -> NamedCExp -> T SExp
  letIn leaf x v b = do
    env <- ask
    if (env.effects.usesStdio && sequencesEffects x) || firesEffects env v
       then case v of
         NmApp _ f as =>
           case saturatedStdio f as of
             Just p => withArgs as (\as' => do
               box <- freshBox
               b' <- strictBody (fromMaybe (boxed box) p.result)
               pure (boxCase (firedWith p as') box b'))
             Nothing => forced
         _ => forced
       else do
         v' <- tm v
         b' <- binding [x] (leaf b)
         pure (app (lams [localId x] b') [v'])
    where
    strictBody : SExp -> T SExp
    strictBody sel = do
      env <- ask
      world <- if isEff x then Just <$> worldAfter v else pure env.erasedWorld
      withEnv { fieldSel $= insert x sel, knownSmall $= forgetSmall [x], erasedWorld := world } (leaf b)

    forced : T SExp
    forced = do
      v' <- tm v
      box <- freshBox
      b' <- strictBody (boxed box)
      pure (boxCase v' box b')

  ||| The World after `let MkIORes x w' = a w in b`. Idris erases `w'`, so `b` holds an
  ||| erased value where the primitives need a World. It is `a`'s own World, the one
  ||| token Idris has: a constant `(world)` would make a closed effect in `b`, which
  ||| engine Matrima fires once however often `b` runs.
  ||| With no World in sight it falls back on a minted one, which is what makes a function
  ||| a user of the run's tuple without reaching a mint (`mintsInEffLet`).
  worldAfter : NamedCExp -> T SExp
  worldAfter v = do
    env <- ask
    case worldArgument v of
      Just a => tm a
      Nothing => maybe mintedWorld pure env.erasedWorld

  ||| An `isBoolValued` expression as a Data.Bool: its comparisons stay Bools.
  ||| Anything else is converted from 0/1.
  tmBool : NamedCExp -> T SExp
  tmBool e@(NmPrimVal _ c) = maybe (intToBool <$> tm e) (pure . boolCon) (bitValue c)
  tmBool e@(NmOp _ op as) =
    case comparison op of
      Just (o, ty) => withArgs (toList as) (compareBool o ty)
      Nothing => intToBool <$> tm e
  tmBool (NmLet _ x v b) = letIn tmBool x v b
  tmBool (NmConCase _ sc alts dflt) = conCase tmBool sc alts dflt
  tmBool (NmConstCase _ sc alts dflt) = constCase tmBool sc alts dflt
  tmBool (NmCrash _ msg) = pure (errorTm msg)
  tmBool e = intToBool <$> tm e

  ||| A saturated call of a `Comparer` as its comparison's Data.Bool, in place of the
  ||| call, so a case sees the comparison itself.
  comparerCall : Comparer -> List NamedCExp -> T SExp
  comparerCall cf as = do
    env <- ask
    -- when one argument may fire an effect, all of them are evaluated, in
    -- order (`withArgs`), and the two compared are picked out afterwards
    if any (firesEffects env) as
       then withArgs as (\as' => maybe missing compare (picked as'))
       else maybe missing (\ab => withArgs ab compare) (picked as)
    where
    compare : List SExp -> T SExp
    compare = compareBool cf.op cf.ty

    -- the caller passes one argument per parameter, so both are found
    missing : T SExp
    missing = unsupported "internal: a compared parameter has no argument"

    picked : List b -> Maybe (List b)
    picked vs = (\(a, b) => [a, b]) <$> comparedArgs cf vs

  -- One branch per constructor of the data type, in family order, with the
  -- bodies translated by `leaf`. The branch binds the whole payload tuple.
  conCase : (NamedCExp -> T SExp) -> NamedCExp -> List NamedConAlt -> Maybe NamedCExp -> T SExp
  conCase leaf sc [] dflt = maybe (pure (errorTm "case with no alternatives")) leaf dflt
  conCase leaf sc alts dflt =
    case boolAltsOf alts of
      Just bits => onBool leaf "unmatched constructor" sc bits dflt (familyCase leaf sc alts dflt)
      Nothing => familyCase leaf sc alts dflt

  -- A case on a Bool, a constructor (`conCase`) or a 0/1 (`constCase`), its branches
  -- by value (`bits`): the zero test before a division is the division, and a
  -- comparison of two exact Integer variables is `compareKnown`; anything else is
  -- `otherwise`.
  onBool : (NamedCExp -> T SExp) -> String -> NamedCExp -> List (Bool, NamedCExp) ->
           Maybe NamedCExp -> T SExp -> T SExp
  onBool leaf unmatched sc bits dflt otherwise = do
    env <- ask
    case zeroGuarded env.comparers sc bits dflt of
      Just division => leaf division
      Nothing => do
        known <- knownComparison sc (branchExpr True) (branchExpr False)
        case known of
          Just (o, a, b) => compareKnown o a b (branchFor True) (branchFor False)
          Nothing => otherwise
    where
    branchExpr : Bool -> Maybe NamedCExp
    branchExpr v = lookup v bits <|> dflt

    branchFor : Bool -> T SExp
    branchFor v = maybe (pure (errorTm unmatched)) leaf (branchExpr v)

  -- A case that gives back each constructor it takes apart, `case x of LT => LT; ...`
  -- (`if b then True else False` in `<=_Ord_Int`'s body), is its scrutinee.
  familyCase : (NamedCExp -> T SExp) -> NamedCExp -> List NamedConAlt -> Maybe NamedCExp -> T SExp
  familyCase leaf sc [] dflt = maybe (pure (errorTm "case with no alternatives")) leaf dflt
  familyCase leaf sc alts@(alt0 :: _) dflt = do
    sc' <- tm sc
    n <- fresh
    cons <- family (altName alt0)
    let v = "%%v" ++ show n
        missing = filter (\c => not (any (\a => altName a == c) alts)) cons
    -- Only the constructors without an alternative take the default, so with
    -- none it is not translated (Idris's case trees carry one even then; its
    -- translation was thrown away, and with lifting it left dead functions).
    -- A default that fills several branches is copied into each when it is
    -- small, and lifted to a function of its own otherwise.
    dfltRef <- case (dflt, missing) of
      (Just d, _ :: _ :: _) => if cexpSize d > smallDefault
                                  then Just <$> liftDefault leaf n d
                                  else Just <$> leaf d
      (Just d, [_]) => Just <$> leaf d
      _ => pure Nothing
    branches <- traverse (branch leaf v alts dfltRef) cons
    pure $ if givesBack 0 branches then sc' else SList (atom "case" :: sc' :: branches)
    where
    -- every branch, the i-th constructor's, builds that constructor again
    givesBack : Nat -> List SExp -> Bool
    givesBack _ [] = True
    givesBack i (SList [SAtom "alt", SAtom c, _, body] :: bs) =
      body == SList [atom "inj", atom c, nat (cast i), unit] && givesBack (S i) bs
    givesBack _ _ = False

  -- The default as a top-level function of its free variables, called from each
  -- branch that needs it. Binding it locally instead, `(app (lam (dn) case)
  -- (lam (%%_) dflt))`, built a closure at every evaluation of the case, whether
  -- or not a default branch was taken, and applied it through a parameter head.
  -- Besides its free locals, the default may use what the translation gave its
  -- function (`hidden`): the run's tuple, or the World an erased value stands for
  -- under an `eff` let. They are passed on as further parameters.
  liftDefault : (NamedCExp -> T SExp) -> Nat -> NamedCExp -> T SExp
  liftDefault leaf n d = do
    let fvs = freeLocals d
        name = "__Idris.default" ++ show n
        params = map localId fvs
    body <- binding fvs (leaf d)
    let hidden = filter (\x => not (elem x params)) (sexpFreeVars body)
    change { lifted $= (func name (lams (params ++ hidden) body) ::) }
    args <- traverse (\x => tm (NmLocal EmptyFC x)) fvs
    pure (app (call name) (args ++ map atom hidden))

  -- The body reads each field as a 1-based select from the payload, put in
  -- place of the field's name, as Massimult's own lowering of a case does: no
  -- redex binds the fields, and a field the body does not use costs nothing.
  branch : (NamedCExp -> T SExp) -> String -> List NamedConAlt -> Maybe SExp -> Name -> T SExp
  branch leaf v alts dflt c =
    case find (\a => altName a == c) alts of
      Just (MkNConAlt _ _ _ args body) => do
        let sels = map (\i => app (SList [atom "sel", nat (cast i)]) [atom v])
                       (oneTo (length args))
        b <- withEnv { fieldSel $= \m => foldr (uncurry insert) m (zip args sels)
                     , knownSmall $= forgetSmall args } (leaf body)
        pure (SList [atom "alt", atom (globalId c), atom v, b])
      Nothing =>
        pure (SList [atom "alt", atom (globalId c), atom v,
                     fromMaybe (errorTm ("unmatched constructor " ++ show c)) dflt])

  -- A case on a 0/1 value (how Idris compiles a case on a Bool) branches on it
  -- as a Bool (`tmBool`) when it is `isBoolValued`: on a comparison itself, or
  -- on a function such as `<=_Ord_Int`, skipping the conversion to 0/1 and back.
  constCase : (NamedCExp -> T SExp) -> NamedCExp -> List NamedConstAlt -> Maybe NamedCExp -> T SExp
  constCase leaf sc alts dflt =
    case (alts, traverse bitAlt alts) of
      (_ :: _, Just bits) =>
        if isBoolValued sc then onBool leaf "unmatched constant" sc bits dflt (asBool bits) else plain
      _ => plain
    where
    -- a chain of tests, unless it is the zero test before a division
    plain : T SExp
    plain = do
      env <- ask
      maybe (testChain leaf sc alts dflt) leaf (zeroGuarded env.comparers sc (bitAlts alts) dflt)

    bitAlt : NamedConstAlt -> Maybe (Bool, NamedCExp)
    bitAlt (MkNConstAlt c body) = (\b => (b, body)) <$> bitValue c

    branchFor : List (Bool, NamedCExp) -> Bool -> T SExp
    branchFor bits v = maybe (pure (errorTm "unmatched constant")) leaf (lookup v bits <|> dflt)

    -- the scrutinee as a Bool (`tmBool`); `if b then True else False`, as
    -- `<=_Ord_Int`'s body has it, is `b`
    asBool : List (Bool, NamedCExp) -> T SExp
    asBool bits = do
      b <- tmBool sc
      t <- branchFor bits True
      f <- branchFor bits False
      pure $ if t == boolCon True && f == boolCon False then b else ifThenElse b t f

  -- `sc` when it compares two exact Integer variables, directly or through a
  -- function such as `>_Ord_Integer` (`comparisonOf`), and the branches `t` and
  -- `f` are small enough to translate twice: the comparison and the variables.
  knownComparison : NamedCExp -> Maybe NamedCExp -> Maybe NamedCExp -> T (Maybe (String, String, String))
  knownComparison sc t f = do
    env <- the (T Env) ask
    let small = all (\e => lte (cexpSize e) knownSmallLimit) (catMaybes [t, f])
        operands : Maybe (String, NamedCExp, NamedCExp)
        operands = case sc of
          NmOp _ op [a, b] => do
            (o, ty) <- comparison op
            if isInteger ty then Just (o, a, b) else Nothing
          NmApp _ (NmRef _ fn) as => do
            cf <- lookup fn env.comparers
            guard (length cf.params == length as && isInteger cf.ty)
            (a, b) <- comparedArgs cf as
            pure (cf.op, a, b)
          _ => Nothing
    case (env.integerMode == ExactInt && small, operands) of
      (True, Just (o, ea@(NmLocal _ _), eb@(NmLocal _ _))) => do
        a' <- tm ea
        b' <- tm eb
        pure $ case (a', b') of
          (SAtom a, SAtom b) => if a == b then Nothing else Just (o, a, b)
          _ => Nothing
      _ => pure Nothing

  -- `if a o b then t else f` on two exact Integer variables: on two Small values one
  -- machine comparison, and the branches with both known to be Small (`knownSmall`);
  -- otherwise the helper's answer and the branches as they are.
  compareKnown : String -> String -> String -> T SExp -> T SExp -> T SExp
  compareKnown o a b t f = do
    c <- useHelper (integerName o) [atom a, atom b]
    plain <- ifThenElse c <$> t <*> f
    onIntegerAt (atom a)
      (\x => onIntegerAt (atom b)
                (\y => withEnv { knownSmall $= insert b y . insert a x }
                          (ifThenElse (opApp (o ++ "Int") [x, y]) <$> t <*> f))
                (\_, _ => pure plain))
      (\_, _ => pure plain)

  -- A chain of equality tests against the scrutinee. Without a default the
  -- alternatives cover every value, so the last needs no test.
  --
  -- A scrutinee tested more than once, unless it is a variable, is bound by a
  -- one-branch case on a box, not by a redex `(app (lam (s) chain) sc)`: under
  -- such a lambda every branch would be built at each test (they do not mention
  -- `s`), as `partition3`'s
  -- three recursive calls on an `Ordering` were. A case alternative is
  -- built only when it is taken.
  testChain : (NamedCExp -> T SExp) -> NamedCExp -> List NamedConstAlt -> Maybe NamedCExp -> T SExp
  testChain leaf sc alts dflt = do
    sc' <- tm sc
    env <- ask
    case (sc', dflt) of
      (SAtom a, Just d) =>
        if env.integerMode == ExactInt && all isIntegerAlt alts && lte (cexpSize d) knownSmallLimit
          then knownSmallChain leaf a alts d
          else plainChain leaf sc' alts dflt
      _ => plainChain leaf sc' alts dflt
    where
    isIntegerAlt : NamedConstAlt -> Bool
    isIntegerAlt (MkNConstAlt (BI _) _) = True
    isIntegerAlt _ = False

  -- A case on the exact Integer variable `a`: one case on it, then the Small
  -- literals tested on its value, and the Big ones (if any) on the Big. In the
  -- Small branch `a` is known to be Small (`knownSmall`), so its operations need
  -- no case of their own; the default is translated once for each branch.
  knownSmallChain : (NamedCExp -> T SExp) -> String -> List NamedConstAlt -> NamedCExp -> T SExp
  knownSmallChain leaf a alts d = do
    v <- ("%%q" ++) . show <$> fresh
    let x = app (SList [atom "sel", nat 1]) [atom v]
        known = withEnv { knownSmall $= insert a x }
        smallAlts = mapMaybe smallAlt alts
        bigAlts = filter (isNothing . smallAlt) alts
    dSmall <- known (leaf d)
    smallChain <- testsOn x known dSmall smallAlts
    bigChain <- plainChain leaf (atom a) bigAlts (Just d)
    pure (SList [atom "case", atom a, SList [atom "alt", atom (integerName "Small"), atom v, smallChain],
                                      SList [atom "alt", atom (integerName "Big"), atom v, bigChain]])
    where
    smallAlt : NamedConstAlt -> Maybe (Integer, NamedCExp)
    smallAlt (MkNConstAlt (BI i) body) = if isSmallInteger i then Just (i, body) else Nothing
    smallAlt _ = Nothing

    testsOn : SExp -> (T SExp -> T SExp) -> SExp -> List (Integer, NamedCExp) -> T SExp
    testsOn x known d [] = pure d
    testsOn x known d ((i, body) :: rest) = do
      b <- known (leaf body)
      rest' <- testsOn x known d rest
      pure (ifThenElse (opApp "eqInt" [x, int i]) b rest')

  plainChain : (NamedCExp -> T SExp) -> SExp -> List NamedConstAlt -> Maybe NamedCExp -> T SExp
  plainChain leaf sc' alts dflt = do
    keyed <- intKeys alts
    case keyed of
      Just ks@(_ :: _ :: _ :: _ :: _ :: _) => searchTree leaf sc' ks dflt
      _ => linearChain leaf sc' alts dflt

  -- The alternatives' constants as the Ints they are on the machine, when every one is
  -- (`Int`…`Int64`, `Bits8`…`Bits64`, `Char`, a wrapping or checked `Integer` in range),
  -- sorted by that Int.
  intKeys : List NamedConstAlt -> T (Maybe (List (Integer, SExp, NamedCExp)))
  intKeys alts = do
    keyed <- traverse key alts
    pure (sortBy (\(a, _, _), (b, _, _) => compare a b) <$> sequence keyed)
    where
    key : NamedConstAlt -> T (Maybe (Integer, SExp, NamedCExp))
    key (MkNConstAlt c body) =
      case c of
        Str _ => pure Nothing
        Db _ => pure Nothing
        _ => do
          c' <- constant c
          pure $ case c' of
            SList [SAtom "int", SAtom n] => (\k => (k, c', body)) <$> parseInteger n
            _ => Nothing

  -- A case on an Int with five or more constants: a binary search, `ltInt` against the
  -- middle constant, down to runs of at most three `eqInt` tests (`linearChain`). About
  -- log2 n tests to any constant or to the default where the chain takes up to n. The
  -- default ends every run, so one bigger than `smallDefault` is lifted to a function
  -- (`liftDefault`); without one the case is exhaustive, so each run's last constant needs
  -- no test: the search has already narrowed the value to that run.
  searchTree : (NamedCExp -> T SExp) -> SExp -> List (Integer, SExp, NamedCExp) -> Maybe NamedCExp -> T SExp
  searchTree leaf sc' ks dflt = do
    d <- case dflt of
      Just e => if cexpSize e > smallDefault
                  then Just <$> (fresh >>= \n => liftDefault leaf n e)
                  else Just <$> leaf e
      Nothing => pure Nothing
    case sc' of
      SAtom _ => go sc' d ks
      _ => do
        v <- freshBox
        t <- go (boxed v) d ks
        pure (boxCase sc' v t)
    where
    run : SExp -> Maybe SExp -> List (Integer, SExp, NamedCExp) -> T SExp
    run s d [] = pure (fromMaybe (errorTm "unmatched constant") d)
    run s Nothing [(_, _, body)] = leaf body
    run s d ((_, c', body) :: rest) = do
      b <- leaf body
      rest' <- run s d rest
      pure (ifThenElse (opApp "eqInt" [s, c']) b rest')

    go : SExp -> Maybe SExp -> List (Integer, SExp, NamedCExp) -> T SExp
    go s d ks =
      if length ks <= 3 then run s d ks else
        let (lo, hi) = splitAt (length ks `div` 2) ks in
        case hi of
          ((_, pivot, _) :: _) => do
            l <- go s d lo
            r <- go s d hi
            pure (ifThenElse (opApp "ltInt" [s, pivot]) l r)
          [] => run s d ks

  linearChain : (NamedCExp -> T SExp) -> SExp -> List NamedConstAlt -> Maybe NamedCExp -> T SExp
  linearChain leaf sc' alts dflt = do
    (tested, d) <- case (dflt, last' alts) of
      (Just e, _) => pure (alts, !(leaf e))
      (Nothing, Just (MkNConstAlt _ body)) => pure (fromMaybe [] (init' alts), !(leaf body))
      (Nothing, Nothing) => pure ([], errorTm "unmatched constant")
    case (sc', tested) of
      (SAtom _, _) => tests sc' d tested
      (_, [_]) => tests sc' d tested
      _ => do
        v <- freshBox
        chain <- tests (boxed v) d tested
        pure (boxCase sc' v chain)
    where
    tests : SExp -> SExp -> List NamedConstAlt -> T SExp
    tests s d [] = pure d
    tests s d (MkNConstAlt c body :: rest) = do
      c' <- constant c
      t <- eqTest c s c'
      b <- leaf body
      rest' <- tests s d rest
      pure (ifThenElse t b rest')

-- *** Definitions

-- The definitions `stdioPrims` gives Idris's stdio primitives, for the calls `tm` does
-- not inline (a primitive passed on unapplied, as `traverse_ putStr` does).
stdioDefs : List (String, List String, SExp)
stdioDefs = map (\p => (p.primName, p.helpersUsed, lams p.params (primCall p p.fire))) stdioPrims

-- Foreign functions with a LambdaBase definition instead of an error stub, by name,
-- with the helpers each one calls. `fastConcat` is how Idris renders lists
-- (`concat`, `show` on a list, ...); `fastPack` and `fastUnpack` are `pack` and
-- `unpack`, which `words`, `lines` and most other string functions go through.
foreignDefs : List (String, List String, SExp)
foreignDefs =
  [ ("Prelude.Types.fastConcat", [concatPairsName], concatRounds "Prelude.Types.fastConcat")
  , ("Prelude.Types.fastPack", [concatStringsName, concatPairsName, codePointStringsName],
      lams ["%%cs"]
        (app (call concatStringsName) [app (call codePointStringsName) [atom "%%cs"]]))
  , ("Prelude.Types.fastUnpack", [unpackOntoName],
      lams ["%%s"] (app (call unpackOntoName) [atom "%%s", nilCon]))
  ] ++ stdioDefs ++ fileDefs

unsupportedForeign : Name -> List CFType -> T (Maybe SExp)
unsupportedForeign n fargs = do
  note ("foreign function " ++ show n)
  let params = map (\i => "%%f" ++ show i) (oneTo (length fargs))
  pure (Just (func (globalId n)
                   (lams params (errorTm ("idris2-lambdabase: foreign function "
                                          ++ show n ++ " is not supported")))))

||| The parameters of a function, with the tuple `runtimeName` first if it takes that.
paramsOf : Name -> List Name -> T (List String)
paramsOf n args = do
  env <- ask
  pure ((if takesRuntime env n then [runtimeName] else []) ++ map localId args)

defn : (Name, FC, NamedDef) -> T (Maybe SExp)
defn (n, _, MkNmFun args body) = do
  env <- ask
  case lookup n env.effects.cafs of
    Just _ => pure Nothing -- evaluated by `translate`, read from the tuple
    Nothing => do
      b <- tm body
      ps <- paramsOf n args
      pure (Just (func (globalId n) (lams ps b)))
defn (n, _, MkNmError body) = do
  b <- tm body
  ps <- paramsOf n []
  pure (Just (func (globalId n) (lams ps b)))
defn (n, _, MkNmForeign _ fargs _) =
  case find (\(f, _, _) => f == globalId n) foreignDefs of
    Just (_, uses, body) => do
      traverse_ (\h => change { helpers $= insert h }) uses
      pure (Just (func (globalId n) body))
    Nothing => unsupportedForeign n fargs
defn (_, _, MkNmCon {}) = pure Nothing


-- *** Data families from the Idris context

isCon : NamedDef -> Bool
isCon (MkNmCon {}) = True
isCon _ = False

isForeign : NamedDef -> Bool
isForeign (MkNmForeign {}) = True
isForeign _ = False

||| All constructors of `con`'s data type, in declaration order. Unused
||| constructors are missing from `namedDefs`, so this asks the context.
familyOf : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe (List Name))
familyOf con = do
  Just owner <- constructorOwner con
    | Nothing => pure Nothing
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact owner (gamma defs)
    | Nothing => pure Nothing
  case definition gdef of
    TCon _ _ _ _ _ (Just cons) _ => Just <$> traverse toFullNames cons
    _ => pure Nothing

||| Idris gives every list-shaped and option-shaped type the shared constructors
||| `_builtin.NIL`/`_builtin.CONS` and `_builtin.NOTHING`/`_builtin.JUST`, which
||| have no data type in the context.
builtinFamily : Name -> Maybe (List Name)
builtinFamily n =
  case n of
    NS ns _ =>
      if ns /= mkNamespace "_builtin" then Nothing
      else case nameRoot n of
             "NIL" => Just [builtin "NIL", builtin "CONS"]
             "CONS" => Just [builtin "NIL", builtin "CONS"]
             "NOTHING" => Just [builtin "NOTHING", builtin "JUST"]
             "JUST" => Just [builtin "NOTHING", builtin "JUST"]
             _ => Nothing
    _ => Nothing
  where
  builtin : String -> Name
  builtin s = NS (mkNamespace "_builtin") (UN (Basic s))

||| The families of the given constructors, and the constructors whose data
||| type could not be found (each becomes a family of its own).
buildFamilies : {auto c : Ref Ctxt Defs} -> List Name -> Core (Families, List Name)
buildFamilies = go empty []
  where
  go : Families -> List Name -> List Name -> Core (Families, List Name)
  go fs bad [] = pure (fs, reverse bad)
  go fs bad (n :: ns) =
    case (lookup n fs, builtinFamily n) of
      (Just _, _) => go fs bad ns
      (Nothing, Just fam) => go (foldl (\m, k => insert k fam m) fs fam) bad ns
      (Nothing, Nothing) => do
        Just fam <- familyOf n
          | Nothing => go (insert n [n] fs) (n :: bad) ns
        let fam' = if elem n fam then fam else fam ++ [n]
        go (foldl (\m, k => insert k fam' m) fs fam') bad ns

-- *** Whole program

initialState : TState
initialState = MkTState {nextFresh = 0} {helpers = empty} {unsupported = empty} {warnings = empty}
                        {calls = empty} {lifted = []}

||| `--directive integer=exact` maps Integer
||| to `__IdrisInteger`, `integer=checked` to the Int with overflow an error
||| (`checkedDefs`), and `integer=int`, the default, to the 64-bit Int. The last
||| one given wins. Returns the mode and the directives it did not understand.
integerMode : List String -> (IntegerMode, List String)
integerMode = foldr step (WrapInt, [])
  where
  -- `getDirectives` lists the latest command-line directive first
  step : String -> (IntegerMode, List String) -> (IntegerMode, List String)
  step "integer=exact" (_, bad) = (ExactInt, bad)
  step "integer=checked" (_, bad) = (CheckedInt, bad)
  step "integer=int" (_, bad) = (WrapInt, bad)
  step d (m, bad) = if isPrefixOf "integer=" d then (m, d :: bad) else (m, bad)

||| The body of a function (a foreign function or a constructor has none here).
defBody : NamedDef -> Maybe NamedCExp
defBody (MkNmFun _ b) = Just b
defBody (MkNmError b) = Just b
defBody _ = Nothing

||| `seed`, and every function that refers to one of the set, transitively.
referrers : SortedSet Name -> List (Name, FC, NamedDef) -> SortedSet Name
referrers seed defs =
  let grown = foldl (\acc, (n, _, d) =>
                       if maybe False (refersTo acc) (defBody d) then insert n acc else acc)
                    seed defs in
  if length (Prelude.toList grown) == length (Prelude.toList seed) then seed
                                                                    else referrers grown defs

||| Whether `e` mints a World: `unsafeCreateWorld`'s body, or an inlined copy of it.
mintsWorld : NamedCExp -> Bool
mintsWorld = anyNode isMint
  where
  isMint : NamedCExp -> Bool
  isMint (NmPrimVal _ WorldVal) = True
  isMint _ = False

||| The functions that can reach a mint. Pure code has no World, so the only way it
||| fires an effect is through one of these (or a closure it was handed, unseen here).
mintFunctions : List (Name, FC, NamedDef) -> SortedSet Name
mintFunctions defs =
  referrers (SortedSet.fromList [n | (n, _, d) <- defs, maybe False mintsWorld (defBody d)]) defs

||| Whether translating `e` takes `worldAfter`'s fallback: an `eff` let with no World
||| argument and none in scope. `inScope` is whether an enclosing `eff` let left one.
||| Not every such let holds a World (`*>` has one that unpacks a dictionary), so this
||| does not make `e` fire anything: it only needs the World from the run's tuple.
mintsInEffLet : (inScope : Bool) -> NamedCExp -> Bool
mintsInEffLet inScope (NmLet _ x v b) =
  mintsInEffLet inScope v ||
  (if isEff x
      then (not inScope && not found) || mintsInEffLet (inScope || found) b
      else mintsInEffLet inScope b)
  where
  found : Bool
  found = isJust (worldArgument v)
mintsInEffLet inScope e = any (mintsInEffLet inScope) (children e)

||| The functions referred to anywhere in `e`.
references : NamedCExp -> List Name
references (NmRef _ n) = [n]
references e = concatMap references (children e)

||| `constants`, each after the ones it reads, directly or through functions; otherwise in
||| the given order. The definitions come sorted by name, which says nothing about what
||| reads what. A cycle can only pass through a closure not run yet, so it has no order
||| to keep and stays as it comes.
inDependencyOrder : List (Name, FC, NamedDef) -> List (Name, NamedCExp) -> List (Name, NamedCExp)
inDependencyOrder defs constants =
  reverse (snd (foldl visit (empty, []) (map fst constants)))
  where
  bodies : SortedMap Name NamedCExp
  bodies = SortedMap.fromList (mapMaybe (\(n, _, d) => (n,) <$> defBody d) defs)

  own : SortedMap Name NamedCExp
  own = SortedMap.fromList constants

  visit : (SortedSet Name, List (Name, NamedCExp)) -> Name ->
          (SortedSet Name, List (Name, NamedCExp))
  visit (seen, done) n =
    if contains n seen then (seen, done) else
      let (seen', done') = foldl visit (insert n seen, done)
                                 (maybe [] references (lookup n bodies)) in
      (seen', maybe done' (\b => (n, b) :: done') (lookup n own))

||| What pure code that fires effects needs from the run, passed as a parameter to the
||| functions that can reach a mint, and to those using a World only `mintsInEffLet`
||| finds. Nothing else has these, so nothing else changes:
||| - A World made at run time. A mint is otherwise a closed term, and so is the
|||   `unsafePerformIO` around it: engine Matrima fires such a term once however often
|||   its function runs. The primitive that makes this one
|||   cannot be folded back into a constant.
||| - The top-level constants that reach a mint. Idris evaluates a constant once, at
|||   startup, which shows: `unsafePerformIO getLine` read twice is one line. The engines
|||   keep no such value (most evaluate a nullary function at each use).
||| The result is the constants, the functions taking the tuple, and the constants' places.
runtimeValues : (usesStdio : Bool) -> SortedSet Name -> List (Name, FC, NamedDef) ->
                (List (Name, NamedCExp), SortedSet Name, SortedMap Name Nat)
runtimeValues False _ _ = ([], empty, empty)
runtimeValues True mints defs =
  let constants = inDependencyOrder defs (mapMaybe constant defs)
      places = zip (map fst constants) (map S (oneTo (length constants)))
      seeds = foldl (\acc, (n, _, d) =>
                       if maybe False (mintsInEffLet False) (defBody d) then insert n acc else acc)
                    mints defs in
  -- the mint itself and the entry's `unsafePerformIO main` do not count: that is every program
  if any (not . inPrimIO) (Prelude.toList mints)
     then (constants, referrers seeds defs, SortedMap.fromList places)
     else ([], empty, empty)
  where
  constant : (Name, FC, NamedDef) -> Maybe (Name, NamedCExp)
  constant (n, _, MkNmFun [] b) = if contains n mints then Just (n, b) else Nothing
  constant _ = Nothing

  inPrimIO : Name -> Bool
  inPrimIO (NS ns _) = ns == mkNamespace "PrimIO"
  inPrimIO _ = False

||| The entry point of a program with `runtimeValues`: the World, the effectful constants
||| once each, in the order of `inDependencyOrder`, then `entry`. A constant sees the
||| values before it; a later one's place is `()`, and only a cycle could read it.
entryWithRuntime : NamedCExp -> List NamedCExp -> T SExp
entryWithRuntime entry bodies = do
  env <- ask
  if not (hasRuntime env) then tm entry else do
    world <- freshBox
    boxCase (opApp "prim_putStr" [SList [atom "str", SStr ""], SList [atom "world"]]) world
      <$> go bodies [boxed world]
  where
  size : Nat
  size = S (length bodies)

  withValues : List SExp -> SExp -> SExp
  withValues vs e =
    app (lams [runtimeName] e)
        [SList (atom "tuple" :: vs ++ replicate (minus size (length vs)) unit)]

  go : List NamedCExp -> List SExp -> T SExp
  go [] vs = withValues vs <$> tm entry
  go (b :: rest) vs = do
    b' <- tm b
    box <- freshBox
    next <- go rest (vs ++ [boxed box])
    pure (withValues vs (boxCase b' box next))

translate : NamedCExp -> List NamedCExp -> List (Name, FC, NamedDef) -> T (List SExp)
translate entry constants defs = do
  main <- entryWithRuntime entry constants
  funcs <- traverse defn defs
  st <- the (T TState) get
  pure (func entryName main :: catMaybes funcs ++ reverse st.lifted)

||| The program as a .lbs file. What it cannot translate is reported on stderr
||| and in the file's header comments.
lambdaBaseText : {auto c : Ref Ctxt Defs} -> SortedSet String -> CompileData -> List Name ->
                 List String -> Core String
lambdaBaseText ifaces compiled keeps directives = do
  let entry = forget compiled.mainExpr
      -- the kept names are roots beside main (`--directive keep=..`, see `keepNames`)
      kept = concatMap (\k => reachableDefinitions (NmRef EmptyFC k) compiled.namedDefs) keeps
      reachable = sortDefinitions (nubBy (\(a, _, _), (b, _, _) => a == b)
                    (reachableDefinitions entry compiled.namedDefs ++ kept))
  -- reachability follows constructor references, so every constructor used
  -- has its MkNmCon among the reachable definitions
  (fams, bad) <- buildFamilies [n | (n, _, d) <- reachable, isCon d]
  let (mode, badDirectives) = integerMode directives
      stdioNames = SortedSet.fromList (map (\p => p.primName) stdioPrims)
      usesStdio = any (\(n, _, d) => isForeign d && contains (globalId n) stdioNames) reachable
      mints = if usesStdio then mintFunctions reachable else empty
      (constants, users, places) = runtimeValues usesStdio mints reachable
      effects = MkEffects usesStdio mints users places
      comparers = comparerFunctions reachable
      divisions = SortedMap.fromList (mapMaybe (divisionWrapper comparers) reachable)
      env = MkEnv {families = fams} {comparers = comparers} {divisions = divisions}
                  {effects = effects} {fieldSel = empty} {erasedWorld = Nothing}
                  {integerMode = mode} {knownSmall = empty}
      (st, translated) = runState initialState
                           (runReaderT env (translate entry (map snd constants) reachable))
      funcs = optimise ifaces (SortedSet.fromList (entryName :: [globalId n | (n, _, _) <- kept]))
                       (mapMaybe funcFromSExp translated)
      defined = SortedSet.fromList [globalId n | (n, _, d) <- reachable, not (isCon d)]
      undefinedCalls = filter (\g => not (contains g defined)) (Prelude.toList st.calls)
      stubs = map (\g => MkFunc g (fromSExp (errorTm ("idris2-lambdabase: undefined function " ++ g))))
                  undefinedCalls
      helpers = mapMaybe (\h => MkFunc h . fromSExp <$> lookup h allHelperDefs)
                  (Prelude.toList (withDependencies st.helpers))
      -- what main and the kept names reach after the passes (`reachableFuncs`): an
      -- inlined helper (`inlinable`) only if a call of it is left, in a helper too
      emitted = reachableFuncs (entryName :: [globalId n | (n, _, _) <- kept])
                               (funcs ++ helpers ++ stubs)
      unsupportedMsgs = Prelude.toList st.unsupported
                        ++ map (\n => "constructor without a known data type: " ++ show n) bad
                        ++ map (\g => "call to undefined function " ++ g) undefinedCalls
      warningMsgs = map (\d => "unknown directive " ++ d ++ " (integer=int, integer=checked or integer=exact)") badDirectives
                    ++ Prelude.toList st.warnings
  -- A variable left free is a bug here, not in the program, and some engines would
  -- only show it as a wrong result: stop instead. (A lifted default that missed its
  -- `hidden` parameters, `liftDefault`, is what this was added for.)
  case mapMaybe openFunc (funcs ++ helpers) of
    [] => pure ()
    unbound => throw (InternalError ("idris2-lambdabase: free variables in "
                                     ++ concat (intersperse "; " unbound)))
  coreLift $ ignore $ fPutStr stderr $
    concatMap (\w => "lambda-base: unsupported: " ++ w ++ "\n") unsupportedMsgs ++
    concatMap (\w => "lambda-base: warning: " ++ w ++ "\n") warningMsgs
  pure $ "; generated by idris2-named-ir --cg lambda-base" ++
         (case mode of
            ExactInt => " --directive integer=exact\n"
            CheckedInt => " --directive integer=checked\n"
            WrapInt => "\n") ++
         concatMap (\w => "; unsupported: " ++ w ++ "\n") unsupportedMsgs ++
         concatMap (\w => "; warning: " ++ w ++ "\n") warningMsgs ++
         "(lambdabase 1" ++
         concatMap (\x => "\n  " ++ render 2 x)
                   (SList [atom "main", atom entryName] :: map funcToSExp emitted) ++
         ")\n"

||| `--directive keep=A.b,C.d`: functions the translation carries although main does not reach
||| them (something outside the program names them), module-qualified as written.
keepNames : List String -> List Name
keepNames ds = concatMap one ds
  where
    parseName : String -> Maybe Name
    parseName s = case reverse (forget (split (== '.') s)) of
                    (fn :: rest@(_ :: _)) => Just (NS (mkNamespace (joinBy "." (reverse rest))) (UN (Basic fn)))
                    [fn] => Just (UN (Basic fn))
                    [] => Nothing
    one : String -> List Name
    one d = if isPrefixOf "keep=" d
              then mapMaybe parseName (filter (/= "") (forget (split (== ',') (substr 5 (length d) d))))
              else []

||| The definitions a written name stands for -- as written, else by its last component -- with
||| the resolved name the compiler's reachability works on.
resolveKeep : {auto c : Ref Ctxt Defs} -> Name -> Core (List (Name, Name))
resolveKeep n = do
  defs <- get Ctxt
  hits <- lookupCtxtName n (gamma defs)
  hits' <- if null hits then lookupCtxtName (dropNS n) (gamma defs) else pure hits
  pure (map (\(fn, i, _) => (fn, Resolved i)) hits')

||| The constructors of the interfaces' records in scope, as the translation names them:
||| a value built by one is a dictionary (`specialiseDicts`).
interfaceConstructors : {auto c : Ref Ctxt Defs} -> Ref Syn SyntaxInfo -> Core (SortedSet String)
interfaceConstructors syn = do
  s <- get Syn
  ns <- traverse (\(_, i) => toFullNames i.iconstructor) (ANameMap.toList s.ifaces)
  pure (SortedSet.fromList (map globalId ns))

generate : Ref Ctxt Defs -> Ref Syn SyntaxInfo -> ClosedTerm -> Core String
generate defs syn term = do
  ds <- getDirectives {c = defs} (Other "lambda-base")
  keeps <- map concat (traverse (resolveKeep {c = defs}) (keepNames ds))
  -- Bool, Ordering and the other enumerations as constructors, not Bits8 tags
  kept <- enumsAsConstructors {c = defs} syn term (map snd keeps)
  whenJust kept $ \n =>
    coreLift $ ignore $ fPutStr stderr
      ("lambda-base: warning: enumerations stay Bits8 tags: cannot rebuild " ++ show n ++ "\n")
  compiled <- getCompileData {c = defs} False Cases term
  -- a kept name's own reachable definitions, compiled from a reference to it
  extras <- traverse (\(_, r) => getCompileData {c = defs} False Cases (Ref EmptyFC Func r)) keeps
  let known = map (\(n, _, _) => n) compiled.namedDefs
      extraDefs = nubBy (\(a, _, _), (b, _, _) => a == b)
                    (filter (\(n, _, _) => not (elem n known)) (concatMap (\e => e.namedDefs) extras))
  ifaces <- interfaceConstructors {c = defs} syn
  lambdaBaseText {c = defs} ifaces ({ namedDefs := compiled.namedDefs ++ extraDefs } compiled) (map fst keeps) ds

||| `-o FILE` on the command line, `:c NAME EXPR` in the Idris REPL. The REPL takes
||| only a bare name, so `.lbs` is added when missing: Massimult reads a file as
||| LambdaBase only by that extension.
compileLambdaBase : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                    String -> String -> ClosedTerm -> String ->
                    Core (Maybe String)
compileLambdaBase defs syn tmpDir outputDir term filename = do
  text <- generate defs syn term
  let file = if isSuffixOf ".lbs" filename then filename else filename ++ ".lbs"
      path = outputDir </> file
  Right () <- coreLift $ writeFile path text
    | Left err => throw (FileErr path err)
  pure (Just path)

||| `--exec EXPR` on the command line, `:exec EXPR` in the Idris REPL: prints the
||| program instead of running it (Massimult runs it).
executeLambdaBase : Ref Ctxt Defs -> Ref Syn SyntaxInfo ->
                    String -> ClosedTerm -> Core ()
executeLambdaBase defs syn tmpDir term = generate defs syn term >>= coreLift . putStr

export
lambdaBaseCodegen : Codegen
lambdaBaseCodegen = MkCG compileLambdaBase executeLambdaBase Nothing Nothing
