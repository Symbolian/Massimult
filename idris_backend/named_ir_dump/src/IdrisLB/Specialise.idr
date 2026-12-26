||| Specialisation on known interface dictionaries, over the translated program. Idris
||| passes an interface (`Ord a`, `Num a`) as a record of its methods, so `insert` on
||| `Ord Int` takes the record apart (a case and a select) and calls the method through
||| a parameter, where the hand-written program compares in place. A call that passes a
||| dictionary known at translation time gets a copy of the callee with that parameter
||| fixed (`clone`); in the copy the case on the dictionary is decided and the select is
||| the method (`simplify`), which the leaf inliner then puts in place (`IdrisLB.Simplify`).
||| A program's own record of functions is treated the same
||| where it is a constant of the program (`recordConstants`).
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Specialise

import Control.Monad.State
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import IdrisLB.SExp
import IdrisLB.Term

%default covering

||| The most copies the pass makes, a bound on the program's growth.
cloneLimit : Nat
cloneLimit = 256

||| The largest function copied for a constant record of the program's own, in atoms
||| (`recordConstants`). A copy pays where a loop passes the record on; one such program's
||| functions have some 120 atoms, where `FixedWidth`'s `report`, which runs once for each
||| of nine records, has 1800 and nine copies of it made the file 2.7 times as long.
recordCopyLimit : Nat
recordCopyLimit = 256

||| The prefix of the dictionaries' globals.
dictPrefix : String
dictPrefix = "__IdrisDict."

||| A function with parameters: its parameters and body.
Params : Type
Params = SortedMap String (List String, LB)

record Spec where
  constructor MkSpec
  ||| a dictionary's term, rendered, to its global
  dictNames : SortedMap String String
  ||| a dictionary's global to its term
  dictTerms : SortedMap String LB
  ||| (function, parameter, dictionary) to the copy
  clones : SortedMap String String
  ||| the program's functions and the copies as made, before they are specialised in turn
  defs : Params
  ||| the copies still to be specialised in turn
  pending : List (String, List String, LB)
  made : List Func
  count : Nat

||| What tells a dictionary: the constructors of the interfaces' records (from Idris's
||| interface table), the program's functions and the helpers with their numbers of
||| parameters, and the constants that are records of the program's own
||| (`recordConstants`).
record Known where
  constructor MkKnown
  cons : SortedSet String
  arities : SortedMap String Nat
  records : SortedMap String LB

||| A literal: an Int, a String or a Double.
literal : LB -> Bool
literal (IntL _) = True
literal (Other (SList [SAtom "int", _])) = True
literal (Other (SList [SAtom "str", _])) = True
literal (Other (SList [SAtom "double", _])) = True
literal _ = False

||| A term that is a dictionary, closed: a constructor of an interface's record whose
||| fields are functions (`call`, or a `lam`, as Idris's inliner and its specialiser,
||| `%spec`, leave methods), partial applications of functions to such fields (`negate` as
||| `sub 0`), literals, data or dictionaries; or a `_builtin.CONS` of two
||| functions, the shape Idris gives a record of two methods (`Eq`, `Show`). A list of
||| functions is no dictionary: specialising on data would unroll it.
dictTerm : SortedSet String -> (arity : String -> Nat) -> LB -> Bool
dictTerm cons arity e@(Inj c _ (Tuple fs)) =
  null (freeVars e) && (contains c cons && all field fs || methodPair c fs)
  where
  field : LB -> Bool

  method : LB -> Bool
  method (Call f) = arity f > 0
  method (App (Call f) as) = arity f > length as && all field as
  method (Lam _ _) = True
  method _ = False

  -- a two-method record, which Idris gives the list's constructor (4.4): a list's
  -- tail is a list, never a function
  methodPair : String -> List LB -> Bool
  methodPair c [a, b] = c == "_builtin.CONS" && method a && method b
  methodPair _ _ = False

  field (Call _) = True
  field (Lam _ _) = True
  field (Tuple []) = True
  field f = literal f || method f || dictTerm cons arity f || isPlainData f
    where
    isPlainData : LB -> Bool
    isPlainData (Inj _ _ (Tuple gs)) = all field gs
    isPlainData _ = False
dictTerm _ _ _ = False

||| The program's constants that are records of functions, as `weightOps = MkWeightOps zero
||| plus min`: closed constructors with a function among their fields, the others literals,
||| constructors without fields or constants that are data. Taking such a record apart
||| evaluates nothing, so a case on it can be decided; data written out in a field would be
||| built again at each use, so a record with such a field is left alone. Only constants,
||| never a record built in an expression: the copies are then at most one per function,
||| parameter and constant, whatever the copies build. Not Idris's `_builtin` constructors,
||| which lists use too, nor an interface's record (`ifaces`): those are `dictTerm`'s.
recordConstants : (ifaces : SortedSet String) -> List Func -> SortedMap String LB
recordConstants ifaces fs =
  -- bound here, once: a `where` constant would be built again at every lookup
  let bodies = SortedMap.fromList (map (\f => (f.name, f.body)) fs) in
  SortedMap.fromList (mapMaybe (record' bodies) fs)
  where
  method : SortedMap String LB -> LB -> Bool
  method bodies (Call f) = case lookup f bodies of
    Just (Lam (_ :: _) _) => True
    _ => False
  method _ (Lam (_ :: _) _) = True
  method _ _ = False

  atom : SortedMap String LB -> LB -> Bool
  atom _ (Tuple []) = True
  atom _ (Inj _ _ (Tuple [])) = True
  atom bodies e = literal e || method bodies e

  isData : SortedMap String LB -> LB -> Bool
  isData bodies (Inj _ _ (Tuple gs)) = all (isData bodies) gs
  isData bodies e = atom bodies e

  field : SortedMap String LB -> LB -> Bool
  field bodies e@(Call c) = method bodies e || maybe False (isData bodies) (lookup c bodies)
  field bodies e = atom bodies e

  record' : SortedMap String LB -> Func -> Maybe (String, LB)
  record' bodies (MkFunc n e@(Inj c _ (Tuple gs))) =
    if not (isPrefixOf "_builtin." c || contains c ifaces) && any (method bodies) gs && all (field bodies) gs && null (freeVars e)
      then Just (n, e) else Nothing
  record' _ _ = Nothing

||| Whether a term is a dictionary, the copies made so far known as functions.
isDict : Known -> LB -> State Spec Bool
isDict ifs e = do
  st <- get
  let arity = \f => maybe (fromMaybe 0 (lookup f ifs.arities)) (length . fst) (lookup f st.defs)
  pure (dictTerm ifs.cons arity e)

||| The global standing for a dictionary term, made on first use: its fields that are
||| dictionaries become globals of their own, so a field is always an atom-like term.
dictGlobal : Known -> LB -> State Spec String
dictGlobal ifs (Inj c i (Tuple fs)) = do
  fs' <- traverse field fs
  let term = Inj c i (Tuple fs')
      key = render 0 (toSExp term)
  st <- get
  case lookup key st.dictNames of
    Just n => pure n
    Nothing => do
      let n = dictPrefix ++ show (length (SortedMap.toList st.dictNames))
      put ({ dictNames $= insert key n, dictTerms $= insert n term
           , made $= (MkFunc n term ::) } st)
      pure n
  where
  field : LB -> State Spec LB
  field f = if !(isDict ifs f) then Call <$> dictGlobal ifs f else pure f
dictGlobal _ e = pure (render 0 (toSExp e))

||| `e` as a known dictionary's global, if it is one: the term, or a reference to it.
knownDict : Known -> LB -> State Spec (Maybe String)
knownDict _ (Call n) = do
  st <- get
  pure (if isJust (lookup n st.dictTerms) then Just n else Nothing)
knownDict ifs e = if !(isDict ifs e) then Just <$> dictGlobal ifs e else pure Nothing

deleteAt : Nat -> List a -> List a
deleteAt _ [] = []
deleteAt Z (_ :: xs) = xs
deleteAt (S k) (x :: xs) = x :: deleteAt k xs

||| The first argument among a function's parameters that is a known dictionary; a constant
||| record of the program's own only if the function may be copied for one (`small`).
firstDict : Known -> (small : Bool) -> Nat -> List LB -> State Spec (Maybe (Nat, String))
firstDict _ _ _ [] = pure Nothing
firstDict ifs small i (a :: as) = do
  Just d <- knownDict ifs a
    | Nothing => firstDict ifs small (S i) as
  if small || isNothing (lookup d ifs.records) then pure (Just (i, d)) else firstDict ifs small (S i) as

||| The copy of `f` with its parameter `i` fixed to the dictionary `d`, made (and queued
||| for specialising in turn) on first use; Nothing past `cloneLimit`.
clone : String -> Nat -> String -> State Spec (Maybe String)
clone f i d = do
  st <- get
  let key = f ++ "|" ++ show i ++ "|" ++ d
  case lookup key st.clones of
    Just c => pure (Just c)
    Nothing =>
      if st.count >= cloneLimit then pure Nothing else
        case lookup f st.defs of
          Nothing => pure Nothing
          Just (ps, body) =>
            case getAt i ps of
              Nothing => pure Nothing
              Just x => do
                let c0 = f ++ "@" ++ d
                    -- the same dictionary for another parameter of `f`
                    c = if isJust (lookup c0 st.defs) then c0 ++ "." ++ show i else c0
                    ps' = deleteAt i ps
                    body' = subst [(x, Call d)] body
                put ({ clones $= insert key c, count $= S, defs $= insert c (ps', body')
                     , pending $= ((c, ps', body') ::) } st)
                pure (Just c)

||| Every call in `e` that passes known dictionaries among the callee's parameters, to
||| the copy of the callee for them (`clone`), one dictionary after the other.
sites : Known -> LB -> State Spec LB
sites ifs e = traverseChildren e >>= call
  where
  call : LB -> State Spec LB
  call e@(App (Call f) args) = do
    Just (ps, body) <- lookup f . defs <$> get
      | Nothing => pure e
    Just (i, d) <- firstDict ifs (size body <= recordCopyLimit) 0 (take (length ps) args)
      | Nothing => pure e
    Just c <- clone f i d
      | Nothing => pure e
    call (mkApp (Call c) (deleteAt i args))
  call e = pure e

  traverseChildren : LB -> State Spec LB
  traverseChildren (Lam ps b) = Lam ps <$> sites ifs b
  traverseChildren (App f as) = App <$> sites ifs f <*> traverse (sites ifs) as
  traverseChildren (Tuple ts) = Tuple <$> traverse (sites ifs) ts
  traverseChildren (Inj c i t) = Inj c i <$> sites ifs t
  traverseChildren (Case sc alts) =
    Case <$> sites ifs sc
         <*> traverse (\(MkAlt c v r) => MkAlt c v <$> sites ifs r) alts
  traverseChildren t = pure t

||| A case on a known dictionary is its alternative, the payload in place of the
||| alternative's variable, and a select from a tuple is the field. What the payload
||| brings is simplified without that dictionary: a record whose function takes the
||| record itself apart would be put in without end.
simplify : SortedMap String LB -> LB -> LB
simplify ds = bottomUp step
  where
  step : LB -> LB
  step e@(Case (Call d) alts) =
    fromMaybe e $ do
      Inj _ k payload <- lookup d ds
        | _ => Nothing
      MkAlt _ v rhs <- getAt k alts
      pure (simplify (delete d ds) (subst [(v, payload)] rhs))
  step e@(App (Sel j) (Tuple fs :: rest)) =
    fromMaybe e ((\f => mkApp f rest) <$> getAt (minus j 1) fs)
  step e = e

||| The program with its calls on known dictionaries specialised: the dictionaries'
||| globals and the copies added, the copies' cases on them decided. The originals stay
||| (a call the pass leaves, or an unapplied reference, still uses them).
specialiseWith : Known -> List Func -> List Func
specialiseWith ifs fs =
  let funcs = SortedMap.fromList (mapMaybe lamFunc fs)
      constants = SortedMap.fromList (mapMaybe dictConstant fs)
      (st, fs') = runState (MkSpec empty (mergeLeft ifs.records constants) empty funcs [] [] 0) go
  in map (\f => { body $= simplify st.dictTerms } f) (fs' ++ reverse st.made)
  where
  lamFunc : Func -> Maybe (String, (List String, LB))
  lamFunc (MkFunc n (Lam ps body)) = Just (n, (ps, body))
  lamFunc _ = Nothing

  -- a dictionary that Idris shares as a constant, as it does one that occurs more than
  -- once (`{csegen:16}`)
  dictConstant : Func -> Maybe (String, LB)
  dictConstant (MkFunc n e) =
    if dictTerm ifs.cons (\f => fromMaybe 0 (lookup f ifs.arities)) e then Just (n, e) else Nothing

  -- the copies as they are made, the fields of the dictionary put in first: one can be a
  -- dictionary that the body passes on (`Eq` of an `Ord`, `Applicative` of a `Monad`)
  drain : State Spec ()
  drain = do
    st <- get
    case st.pending of
      [] => pure ()
      ((c, ps, body) :: rest) => do
        put ({ pending := rest } st)
        body' <- sites ifs (simplify st.dictTerms body)
        modify { made $= (MkFunc c (mkLam ps body') ::) }
        drain

  -- the program's functions; its constant dictionaries then have the copies their
  -- fields call
  go : State Spec (List Func)
  go = do
    fs' <- traverse (\f => (\b => { body := b } f) <$> sites ifs f.body) fs
    modify { dictTerms $= \ds => foldl (\m, f => if isJust (lookup f.name m) then insert f.name f.body m else m) ds fs' }
    drain
    pure fs'

||| `specialiseWith` the interfaces' constructors `ifaces`, the functions' numbers of
||| parameters and the program's constant records.
export
specialiseDicts : (ifaces : SortedSet String) -> (arities : SortedMap String Nat) -> List Func -> List Func
specialiseDicts ifaces ar fs = specialiseWith (MkKnown ifaces ar (recordConstants ifaces fs)) fs
