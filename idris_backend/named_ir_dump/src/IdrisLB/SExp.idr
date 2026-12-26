||| S-expressions, the rendering of the .lbs text, names, the term builders and the list and string helpers' bodies.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.SExp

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
import Libraries.Utils.Path
import NamedDump
import System.File
import System.Info

%default covering

-- *** S-expressions

public export
data SExp = SAtom String | SStr String | SList (List SExp)

||| Structural equality: the same atoms, strings and lists.
public export
Eq SExp where
  SAtom a == SAtom b = a == b
  SStr a == SStr b = a == b
  SList xs == SList ys = assert_total (xs == ys)
  _ == _ = False

export
hexDigits : Int -> String
hexDigits n =
  if n < 16 then singleton (digit n)
            else hexDigits (n `div` 16) ++ singleton (digit (n `mod` 16))
  where
  digit : Int -> Char
  digit d = if d < 10 then chr (ord '0' + d) else chr (ord 'a' + d - 10)

export
escapeChar : Char -> String
escapeChar '"' = "\\\""
escapeChar '\\' = "\\\\"
escapeChar '\n' = "\\n"
escapeChar '\t' = "\\t"
escapeChar '\r' = "\\r"
escapeChar c =
  if ord c < 32 || ord c > 126
     then "\\x" ++ hexDigits (ord c) ++ ";"
     else singleton c

export
flat : SExp -> String
flat (SAtom a) = a
flat (SStr s) = "\"" ++ concatMap escapeChar (unpack s) ++ "\""
flat (SList xs) = "(" ++ unwords (map flat xs) ++ ")"

-- Remaining line budget after printing the expression flat; negative as soon
-- as it does not fit (stops early, so rendering stays linear in practice).
export
fits : Integer -> SExp -> Integer
fits b e = if b < 0 then b else go e
  where
  go : SExp -> Integer
  go (SAtom a) = b - cast (length a)
  go (SStr s) = b - cast (length (flat (SStr s)))
  go (SList xs) =
    foldl (\acc, x => if acc < 0 then acc else fits (acc - 1) x) (b - 1) xs

export
pad : Nat -> String
pad n = pack (replicate n ' ')

export
render : Nat -> SExp -> String
render ind e =
  if fits (100 - cast ind) e >= 0
     then flat e
     else case e of
            SList (h :: rest) =>
              "(" ++ flat h ++
              concatMap (\x => "\n" ++ pad (ind + 2) ++ render (ind + 2) x) rest ++
              ")"
            _ => flat e

-- *** Names

-- Keeps letters, digits, `_`, `.` and `'`; every other character becomes `_`
-- followed by its hex code, so the result is always a plain symbol.
export
escapeName : String -> String
escapeName = concatMap esc . unpack
  where
  esc : Char -> String
  esc c = if isAlphaNum c || c == '_' || c == '.' || c == '\''
             then singleton c
             else "_" ++ hexDigits (ord c)

||| Like `show`, but injective: `show` prints only the display string of a `DN`
||| and drops the index of case and with blocks, so distinct names can collide.
export
nameText : Name -> String
nameText (NS ns n) = show ns ++ "." ++ nameText n
nameText (UN (Basic s)) = s
nameText (UN (Field s)) = "." ++ s
nameText (UN Underscore) = "_"
nameText (MN s i) = "{" ++ s ++ ":" ++ show i ++ "}"
nameText (PV n i) = "{P:" ++ nameText n ++ ":" ++ show i ++ "}"
nameText (DN _ n) = nameText n
nameText (Nested (o, i) n) = "{nested:" ++ show o ++ ":" ++ show i ++ "}" ++ nameText n
nameText (CaseBlock s i) = "{case:" ++ s ++ ":" ++ show i ++ "}"
nameText (WithBlock s i) = "{with:" ++ s ++ ":" ++ show i ++ "}"
nameText (Resolved i) = "{resolved:" ++ show i ++ "}"

||| Top-level functions and constructors keep their qualified Idris name.
export
globalId : Name -> String
globalId n = escapeName (nameText n)

||| Idris locals start with `%`. Names this module makes up start with `%%`,
||| which `escapeName` can never produce, so the two never collide.
export
localId : Name -> String
localId n = "%" ++ escapeName (nameText n)

export
entryName : String
entryName = "__IdrisEntry.main"

export
euclidDivName : String
euclidDivName = "__Idris.euclidDiv"

export
euclidModName : String
euclidModName = "__Idris.euclidMod"

-- Bits64 has no Massimult primitive of its own for these (`helperDefs`).
export
bits64DivName, bits64ModName, bits64ToStrName, bits64ToDoubleName,
  doubleToBits64Name, bits64CountName, intToCharName : String
bits64DivName = "__Idris.bits64Div"
bits64ModName = "__Idris.bits64Mod"
bits64ToStrName = "__Idris.bits64ToStr"
bits64ToDoubleName = "__Idris.bits64ToDouble"
doubleToBits64Name = "__Idris.doubleToBits64"
bits64CountName = "__Idris.bits64Count"
intToCharName = "__Idris.intToChar"

export
strReverseName : String
strReverseName = "__Idris.strReverse"

export
strReverseSmallName : String
strReverseSmallName = "__Idris.strReverseSmall"

||| The longest string `strReverseName` hands to `strReverseSmallName`.
export
strReverseLeaf : Integer
strReverseLeaf = 256

||| The one constructor that binds a value by a case (`testChain`).
export
boxName : String
boxName = "__Idris.Box"

||| The run's World and the values of its effectful top-level constants (`runtimeValues`).
export
runtimeName : String
runtimeName = "%%runtime"

-- *** Term builders

export
atom : String -> SExp
atom = SAtom

export
int : Integer -> SExp
int i = SList [atom "int", atom (show i)]

||| A bare number, for `sel` and `inj` indices.
export
nat : Integer -> SExp
nat i = atom (show i)

export
unit : SExp
unit = SList [atom "tuple"]

||| [1 .. n], empty for 0 (`[1 .. 0]` counts down in Idris).
export
oneTo : Nat -> List Nat
oneTo Z = []
oneTo n = [1 .. n]

export
||| `f` applied to `args`. An application of an application is one `app` with the
||| arguments run together, `(app f a b)` for `(app (app f a) b)`: the reader nests
||| `app` to the left (`LambdaBase.SExp.term`), so both are the same term.
app : SExp -> List SExp -> SExp
app f [] = f
app (SList (SAtom "app" :: f :: as)) args = SList (atom "app" :: f :: as ++ args)
app f args = SList (atom "app" :: f :: args)

export
lams : List String -> SExp -> SExp
lams [] body = body
lams xs body = SList [atom "lam", SList (map atom xs), body]

export
opApp : String -> List SExp -> SExp
opApp o args = app (SList [atom "op", atom o]) args

export
call : String -> SExp
call f = SList [atom "call", atom f]

export
errorTm : String -> SExp
errorTm msg = opApp "error" [SList [atom "str", SStr msg]]

||| Branches on a Data.Bool (False = 0, True = 1).
export
ifThenElse : SExp -> SExp -> SExp -> SExp
ifThenElse c t e =
  SList [atom "case", c, SList [atom "alt", atom "_", atom "%%_", e],
                         SList [atom "alt", atom "_", atom "%%_", t]]

||| Massimult comparisons return Data.Bool; Idris comparisons return an Int.
export
boolToInt : SExp -> SExp
boolToInt b = ifThenElse b (int 1) (int 0)

||| A Data.Bool constant.
export
boolCon : Bool -> SExp
boolCon False = SList [atom "inj", atom "Prelude.Basics.False", nat 0, unit]
boolCon True = SList [atom "inj", atom "Prelude.Basics.True", nat 1, unit]

||| An Idris 0/1 as a Data.Bool.
export
intToBool : SExp -> SExp
intToBool i = opApp "eqInt" [i, int 1]

||| The first field of the payload `v`.
export
boxed : String -> SExp
boxed v = app (SList [atom "sel", nat 1]) [atom v]

||| Evaluates `e`, then `body`, which reads the value as `boxed v`. Every engine
||| forces the fields of a constructor that a case takes apart, even a field no
||| branch reads, so this is also the one way to demand a value and drop it.
export
boxCase : SExp -> String -> SExp -> SExp
boxCase e v body =
  SList [atom "case", SList [atom "inj", atom boxName, nat 0, SList [atom "tuple", e]],
         SList [atom "alt", atom boxName, atom v, body]]

-- *** List and string helpers

-- Branches on a list (Nil = 0, Cons = 1), binding the scrutinee to `v`.
export
onList : SExp -> String -> SExp -> SExp -> SExp
onList l v nil cons =
  SList [atom "case", l, SList [atom "alt", atom "_", atom v, nil],
                         SList [atom "alt", atom "_", atom v, cons]]

export
hd : String -> SExp
hd v = app (SList [atom "sel", nat 1]) [atom v]

export
tl : String -> SExp
tl v = app (SList [atom "sel", nat 2]) [atom v]

export
concatPairsName : String
concatPairsName = "__Idris.concatPairs"

-- [a, b, c, d, e] to [a ++ b, c ++ d, e]
export
concatPairsDef : SExp
concatPairsDef =
  lams ["%%xs"]
    (onList (atom "%%xs") "%%v" (SList [atom "inj", atom "_builtin.NIL", nat 0, unit])
      (onList (tl "%%v") "%%w" (atom "%%xs")
        (SList [atom "inj", atom "_builtin.CONS", nat 1,
                SList [atom "tuple", opApp "strAppend" [hd "%%v", hd "%%w"],
                       app (call concatPairsName) [tl "%%w"]]])))

export
nilCon : SExp
nilCon = SList [atom "inj", atom "_builtin.NIL", nat 0, unit]

export
consCon : SExp -> SExp -> SExp
consCon h t = SList [atom "inj", atom "_builtin.CONS", nat 1, SList [atom "tuple", h, t]]

||| A list of strings concatenated by `self`, which this is the body of. Appending from
||| one end would copy the string built so far at every step, quadratic in its length;
||| this appends neighbours in rounds instead (`concatPairsDef`), so each character is
||| copied log2 n times.
export
concatRounds : String -> SExp
concatRounds self =
  lams ["%%xs"]
    (onList (atom "%%xs") "%%v" (SList [atom "str", SStr ""])
      (onList (tl "%%v") "%%w" (hd "%%v")
        (app (call self) [app (call concatPairsName) [atom "%%xs"]])))

export
concatStringsName : String
concatStringsName = "__Idris.concatStrings"

export
codePointStringsName : String
codePointStringsName = "__Idris.codePointStrings"

-- [c1, c2, ...] to ["c1", "c2", ...]
export
codePointStringsDef : SExp
codePointStringsDef =
  lams ["%%cs"]
    (onList (atom "%%cs") "%%v" nilCon
      (consCon (opApp "strFromCodePoint" [hd "%%v"])
               (app (call codePointStringsName) [tl "%%v"])))

export
unpackOntoName : String
unpackOntoName = "__Idris.unpackOnto"

-- The code points of `s` in front of `acc`. An engine may find a code point by
-- scanning the UTF-8 from the start, so reading one index after another would be
-- quadratic: this halves the string instead, and only ever reads index 0.
export
unpackOntoDef : SExp
unpackOntoDef =
  lams ["%%s", "%%acc"]
    (app (lams ["%%n"]
           (ifThenElse (opApp "leInt" [n, int 1])
              (ifThenElse (opApp "eqInt" [n, int 0])
                 acc
                 (consCon (opApp "codePointAt" [int 0, s]) acc))
              (app (lams ["%%h"]
                     (app (call unpackOntoName)
                          [opApp "strTake" [h, s],
                           app (call unpackOntoName) [opApp "strDrop" [h, s], acc]]))
                   [opApp "quotInt" [n, int 2]])))
         [opApp "strLength" [s]])
  where
  s, acc, n, h : SExp
  s = atom "%%s"
  acc = atom "%%acc"
  n = atom "%%n"
  h = atom "%%h"

export
func : String -> SExp -> SExp
func name body = SList [atom "func", atom name, body]

||| The variables a translated term uses but does not bind, each once, in order of
||| first use. It reads the term as Massimult's loader does (`LambdaBase.SExp.term`):
||| a name in a term's place is a variable, `lam` and `alt` are the only binders,
||| and a global is a `call`. A form the loader does not know binds nothing here.
export
sexpFreeVars : SExp -> List String
sexpFreeVars e = nub (go [] e)
  where
  varText : SExp -> Maybe String
  varText (SAtom a) = Just a
  varText (SStr a) = Just a
  varText _ = Nothing

  go : List String -> SExp -> List String
  alt : List String -> SExp -> List String

  go bound (SAtom a) = if elem a bound then [] else [a]
  go bound (SStr a) = if elem a bound then [] else [a]
  go bound (SList [SAtom "lam", SList xs, b]) = go (mapMaybe varText xs ++ bound) b
  go bound (SList (SAtom "app" :: f :: as)) = concatMap (go bound) (f :: as)
  go bound (SList (SAtom "tuple" :: ts)) = concatMap (go bound) ts
  go bound (SList [SAtom "inj", _, _, t]) = go bound t
  go bound (SList (SAtom "case" :: sc :: alts)) = go bound sc ++ concatMap (alt bound) alts
  -- `call`, `y`, `sel` and the primitives (`int`, `str`, `op`, `world`, ...)
  go bound _ = []

  alt bound (SList [SAtom "alt", _, v, rhs]) = go (toList (varText v) ++ bound) rhs
  alt bound _ = []
