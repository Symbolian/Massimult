||| The helper functions' definitions (`__Idris.*`, `__IdrisInteger.*`, `__IdrisChecked.*`).
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Helpers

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
import IdrisLB.SExp
import IdrisLB.Stdio
import IdrisLB.State
import IdrisLB.Prims
import IdrisLB.Analysis

%default covering

-- Idris's `div`/`mod` on Int and Integer are Euclidean (the remainder is never
-- negative); Massimult has quotInt/remInt (truncating) and modInt (floored), so
-- build them from those (docs/Idris2-to-LambdaBase.md 4.6).
--
-- `mod`: the floored remainder has the divisor's sign, so it is already Euclidean
-- unless it is negative, which it is only for b < 0; then it is short by |b| = -b.
-- `div`: for a >= 0 the truncated quotient is Euclidean. For a < 0 it is
-- floor(a / b) for b > 0 and ceil(a / b) for b < 0, both `quotInt (a + 1) b` moved
-- one away from zero: a + 1 cannot overflow, and `minBound div -1` wraps to
-- minBound as `quotInt` does. Every path divides by b, so a zero divisor is
-- `quotInt`'s or `modInt`'s Division by zero.
export
helperDefs : List (String, SExp)
helperDefs =
  [ (euclidDivName, lams ["%%a", "%%b"]
      (ifThenElse (opApp "ltInt" [a, int 0])
         (ifThenElse (opApp "gtInt" [b, int 0])
            (opApp "subInt" [q1, int 1])
            (opApp "plusInt" [q1, int 1]))
         (opApp "quotInt" [a, b])))
  , (concatPairsName, concatPairsDef)
  , (concatStringsName, concatRounds concatStringsName)
  , (codePointStringsName, codePointStringsDef)
  , (unpackOntoName, unpackOntoDef)
  , (readCharListName, readCharListDef)
  , (euclidModName, lams ["%%a", "%%b"]
      (app (lams ["%%r"]
             (ifThenElse (opApp "ltInt" [r, int 0]) (opApp "subInt" [r, b]) r))
           [opApp "modInt" [a, b]]))
  -- Unsigned division of the Bits64 patterns. A divisor from 2^63 on goes into
  -- the dividend at most once. A dividend below 2^63, by a divisor that is too, is
  -- an Int division of non-negative numbers: quotInt and remInt. Otherwise the
  -- quotient of the halved dividend, doubled, is short by at most one: the
  -- remainder `a - q*b` is below 2b, so `d`, the remainder less b, lies in [-b, b)
  -- and its sign as an Int says which (b is below 2^63).
  , (bits64DivName, lams ["%%a", "%%b"]
      (ifThenElse (opApp "ltInt" [b, int 0])
         (ifThenElse (ult a b) (int 0) (int 1))
         (ifThenElse (opApp "ltInt" [a, int 0])
            (halving (ifThenElse (opApp "ltInt" [d, int 0]) q2 (opApp "plusInt" [q2, int 1])))
            (opApp "quotInt" [a, b]))))
  , (bits64ModName, lams ["%%a", "%%b"]
      (ifThenElse (opApp "ltInt" [b, int 0])
         (ifThenElse (ult a b) a (opApp "subInt" [a, b]))
         (ifThenElse (opApp "ltInt" [a, int 0])
            (halving (ifThenElse (opApp "ltInt" [d, int 0]) (opApp "plusInt" [d, b]) d))
            (opApp "remInt" [a, b]))))
  -- the last digit split off by an unsigned division by 10
  , (bits64ToStrName, lams ["%%a"]
      (ifThenElse (opApp "geInt" [a, int 0])
         (opApp "intToStr" [a])
         (app (lams ["%%q"]
                (opApp "strAppend" [opApp "intToStr" [q2],
                                    opApp "intToStr" [opApp "subInt" [a, opApp "mulInt" [q2, int 10]]]]))
              [opApp "quotInt" [opApp "ushiftRInt" [a, int 1], int 5]])))
  -- Halving with the lost bit kept as a sticky bit rounds once, as Chez's
  -- exact->inexact does; `intToDouble a + 2^64` would round twice.
  , (bits64ToDoubleName, lams ["%%a"]
      (ifThenElse (opApp "geInt" [a, int 0])
         (opApp "intToDouble" [a])
         (app (lams ["%%d"] (opApp "plusDouble" [atom "%%d", atom "%%d"]))
              [opApp "intToDouble" [opApp "orInt" [opApp "ushiftRInt" [a, int 1],
                                                   opApp "andInt" [a, int 1]]]])))
  -- d - 2^64 is exact for d in [2^63, 2^64), and doubleToInt takes it
  , (doubleToBits64Name, lams ["%%a"]
      (ifThenElse (opApp "geDouble" [a, dbl "9223372036854775808.0"])
         (opApp "doubleToInt" [opApp "subDouble" [a, dbl "18446744073709551616.0"]])
         (opApp "doubleToInt" [a])))
  -- a count from 2^63 on (negative as an Int) to one that shifts every bit out
  , (bits64CountName, lams ["%%a"] (opApp "ushiftRInt" [a, opApp "ushiftRInt" [a, int 63]]))
  -- Chez's cast-int-char: a number that is no Unicode scalar value is '\0'
  , (intToCharName, lams ["%%a"]
      (ifThenElse (opApp "ltInt" [a, int 0]) (int 0)
         (ifThenElse (opApp "leInt" [a, int 0xd7ff]) a
            (ifThenElse (opApp "ltInt" [a, int 0xe000]) (int 0)
               (ifThenElse (opApp "leInt" [a, int 0x10ffff]) a (int 0))))))
  -- Idris's `reverse` on a String. Above `strReverseLeaf` code points it
  -- reverses the two halves and swaps them, so each code point is copied
  -- log2 n times; a string that short is reversed two code points at a time
  -- (`strReverseSmallName`, the two read with `codePointAt`, constant time at
  -- 0 and 1), which costs fewer rewrites per code point but copies
  -- quadratically in the length, and holds a copy per pending call. Halving
  -- down to single code points did 3 times the rewrites, and gave the
  -- workers pieces too small to take; one code point per step did 1.3 times.
  , (strReverseName, lams ["%%s"]
      (app (lams ["%%n"]
             (ifThenElse (opApp "leInt" [n, int strReverseLeaf])
                (app (call strReverseSmallName) [s])
                (app (lams ["%%h"]
                       (opApp "strAppend" [app (call strReverseName) [opApp "strDrop" [h, s]],
                                           app (call strReverseName) [opApp "strTake" [h, s]]]))
                     [opApp "quotInt" [n, int 2]])))
           [opApp "strLength" [s]]))
  , (strReverseSmallName, lams ["%%s"]
      (ifThenElse (opApp "leInt" [opApp "strLength" [s], int 1])
         s
         (opApp "strAppend" [app (call strReverseSmallName) [opApp "strDrop" [int 2, s]],
                             opApp "strAppend" [codePoint 1, codePoint 0]])))
  ]
  where
  a, b, q1, r, s, n, h, q2, d : SExp
  a = atom "%%a"
  b = atom "%%b"
  q1 = opApp "quotInt" [opApp "plusInt" [a, int 1], b]
  r = atom "%%r"
  s = atom "%%s"
  n = atom "%%n"
  h = atom "%%h"
  q2 = atom "%%q"
  d = atom "%%d"

  -- the code point of `%%s` at `i`, as a string of its own
  codePoint : Integer -> SExp
  codePoint i = opApp "strFromCodePoint" [opApp "codePointAt" [int i, s]]

  dbl : String -> SExp
  dbl x = SList [atom "double", atom x]

  -- unsigned less-than on the patterns
  ult : SExp -> SExp -> SExp
  ult x y = opApp "ltInt" [flipSign x, flipSign y]

  -- binds %%q to twice the quotient of a/2 by b, and %%d to a - %%q * b - b
  halving : SExp -> SExp
  halving body =
    app (lams ["%%q"]
          (app (lams ["%%d"] body)
               [opApp "subInt" [opApp "subInt" [a, opApp "mulInt" [q2, b]], b]]))
        [opApp "shiftLInt" [opApp "quotInt" [opApp "ushiftRInt" [a, int 1], b], int 1]]

-- The exact Integer (`--directive integer=exact`), in the representation
-- described at `integerLit`. A magnitude is a canonical limb list; the `Mag`
-- helpers take and return magnitudes, the `big` ones a sign and a magnitude per
-- operand, and the rest are the Integer operations the translation calls. A
-- Small operation that cannot overflow an Int stays on machine Ints.
export
integerDefs : List (String, SExp)
integerDefs =
  [ fn "fromInt" ["n"]
      (ite (lt n (int smallBound))
         (ite (gt n (int (negate smallBound)))
            (smallE n)
            (bigE (int (-1)) (hc "magNP" [n])))
         (bigE (int 1) (hc "magNP" [sub0 n])))
  , -- the magnitude of n <= 0: counting below zero also covers -2^63
    fn "magNP" ["n"]
      (ite (eq n (int 0)) nilCon
         (consCon (sub0 (o2 "remInt" n base)) (hc "magNP" [o2 "quotInt" n base])))
  , fn "sign" ["a"] (onInteger a "%%p" (ite (lt (fld 1 "%%p") (int 0)) (int (-1)) (int 1)) (fld 1 "%%p"))
  , fn "mag" ["a"]
      (onInteger a "%%p"
         (hc "magNP" [ite (gt (fld 1 "%%p") (int 0)) (sub0 (fld 1 "%%p")) (fld 1 "%%p")])
         (fld 2 "%%p"))
  , -- sign and magnitude to the canonical form
    fn "fromSM" ["s", "m"]
      (ite (lt (hc "cmpMag" [m, magnitudeLit smallBound]) (int 0))
         (smallE (letIn "h" (hc "horner" [m]) (ite (lt s (int 0)) (sub0 (lv "h")) (lv "h"))))
         (bigE s m))
  , -- the value of a magnitude, wrapping above 2^63 as Idris's cast to Int does
    fn "horner" ["m"]
      (onList m "%%w" (int 0) (o2 "plusInt" (hd "%%w") (o2 "mulInt" base (hc "horner" [tl "%%w"]))))
  , -- a + b + c, c a carry of 0 or 1
    fn "addMag" ["a", "b", "c"]
      (onList a "%%wa" (hc "incMag" [b, c])
         (onList b "%%wb" (hc "incMag" [a, c])
            (letIn "s" (o2 "plusInt" (o2 "plusInt" (hd "%%wa") (hd "%%wb")) c)
               (consCon (o2 "remInt" (lv "s") base)
                      (hc "addMag" [tl "%%wa", tl "%%wb", o2 "quotInt" (lv "s") base])))))
  , fn "incMag" ["l", "c"]
      (ite (eq c (int 0)) l
         (onList l "%%w" (consCon c nilCon)
            (letIn "s" (o2 "plusInt" (hd "%%w") c)
               (ite (lt (lv "s") base) (consCon (lv "s") (tl "%%w"))
                  (consCon (o2 "subInt" (lv "s") base) (hc "incMag" [tl "%%w", int 1]))))))
  , -- a - b - c for a >= b + c, c a borrow of 0 or 1; may leave zero limbs at the end
    fn "subMag" ["a", "b", "c"]
      (onList b "%%wb" (hc "decMag" [a, c])
         (onList a "%%wa" nilCon
            (letIn "s" (o2 "subInt" (o2 "subInt" (hd "%%wa") (hd "%%wb")) c)
               (ite (lt (lv "s") (int 0))
                  (consCon (o2 "plusInt" (lv "s") base) (hc "subMag" [tl "%%wa", tl "%%wb", int 1]))
                  (consCon (lv "s") (hc "subMag" [tl "%%wa", tl "%%wb", int 0]))))))
  , fn "decMag" ["l", "c"]
      (ite (eq c (int 0)) l
         (onList l "%%w" nilCon
            (ite (eq (hd "%%w") (int 0))
               (consCon (int (limbBase - 1)) (hc "decMag" [tl "%%w", int 1]))
               (consCon (o2 "subInt" (hd "%%w") (int 1)) (tl "%%w")))))
  , fn "trim" ["l"]
      (onList l "%%w" nilCon
         (letIn "t" (hc "trim" [tl "%%w"])
            (onList (lv "t") "%%wt"
               (ite (eq (hd "%%w") (int 0)) nilCon (consCon (hd "%%w") nilCon))
               (consCon (hd "%%w") (lv "t")))))
  , -- a - b for a >= b
    fn "minusMag" ["a", "b"] (hc "trim" [hc "subMag" [a, b, int 0]])
  , -- -1, 0 or 1
    fn "cmpMag" ["a", "b"]
      (onList a "%%wa" (onList b "%%wb" (int 0) (int (-1)))
         (onList b "%%wb" (int 1)
            (letIn "c" (hc "cmpMag" [tl "%%wa", tl "%%wb"])
               (ite (eq (lv "c") (int 0)) (cmp3 (hd "%%wa") (hd "%%wb")) (lv "c")))))
  , -- a * d for a limb d
    fn "mulDigit" ["a", "d"] (ite (eq d (int 0)) nilCon (hc "mulSmall" [a, d, int 0]))
  , fn "mulSmall" ["a", "d", "c"]
      (onList a "%%w" (ite (eq c (int 0)) nilCon (consCon c nilCon))
         (letIn "p" (o2 "plusInt" (o2 "mulInt" (hd "%%w") d) c)
            (consCon (o2 "remInt" (lv "p") base) (hc "mulSmall" [tl "%%w", d, o2 "quotInt" (lv "p") base]))))
  , fn "mulMag" ["a", "b"]
      (onList a "%%w" nilCon
         (hc "addMag" [hc "mulDigit" [b, hd "%%w"], hc "shiftMag" [hc "mulMag" [tl "%%w", b]], int 0]))
  , -- m * 10^9
    fn "shiftMag" ["m"] (onList m "%%w" nilCon (consCon (int 0) m))
  , -- v + l * 10^9 for a limb v
    fn "consMag" ["v", "l"]
      (onList l "%%w" (ite (eq (lv "v") (int 0)) nilCon (consCon (lv "v") nilCon)) (consCon (lv "v") l))
  , -- (tuple quotient remainder) for d /= 0: long division, the most
    -- significant limb first
    fn "divMag" ["a", "d"]
      (onList a "%%w" (tuple [nilCon, nilCon])
         (letIn "qr" (hc "divMag" [tl "%%w", d])
            (letIn "r" (hc "consMag" [hd "%%w", fld 2 "%%qr"])
               (letIn "q" (hc "digit" [d, lv "r", int 0, int (limbBase - 1)])
                  (tuple [hc "consMag" [lv "q", fld 1 "%%qr"],
                          hc "minusMag" [lv "r", hc "mulDigit" [d, lv "q"]]])))))
  , -- the largest q in [lo, hi] with d * q <= r, by bisection
    fn "digit" ["d", "r", "lo", "hi"]
      (ite (eq lo hi) lo
         (letIn "m" (o2 "quotInt" (o2 "plusInt" (o2 "plusInt" lo hi) (int 1)) (int 2))
            (ite (o2 "leInt" (hc "cmpMag" [hc "mulDigit" [d, lv "m"], r]) (int 0))
               (hc "digit" [d, r, lv "m", hi])
               (hc "digit" [d, r, lo, o2 "subInt" (lv "m") (int 1)]))))
  , fn "bigAdd" ["sa", "ma", "sb", "mb"]
      (ite (eq sa sb) (hc "fromSM" [sa, hc "addMag" [ma, mb, int 0]])
         (ite (lt (hc "cmpMag" [ma, mb]) (int 0))
            (hc "fromSM" [sb, hc "minusMag" [mb, ma]])
            (hc "fromSM" [sa, hc "minusMag" [ma, mb]])))
  , fn "bigMul" ["sa", "ma", "sb", "mb"] (hc "fromSM" [o2 "mulInt" sa sb, hc "mulMag" [ma, mb]])
  , -- zero has sign 1 (`sign`), so it compares right against either sign
    fn "bigCmp" ["sa", "ma", "sb", "mb"]
      (ite (eq sa sb)
         (ite (gt sa (int 0)) (hc "cmpMag" [ma, mb]) (hc "cmpMag" [mb, ma]))
         (cmp3 sa sb))
  , -- the truncated quotient and remainder, as Integers
    fn "bigQuotRem" ["sa", "ma", "sb", "mb"]
      (onList mb "%%w" (errorTm "Integer division by zero")
         (letIn "qr" (hc "divMag" [ma, mb])
            (tuple [hc "fromSM" [o2 "mulInt" sa sb, fld 1 "%%qr"], hc "fromSM" [sa, fld 2 "%%qr"]])))
  , fn "plus" ["a", "b"] (both (hc "fromInt" [o2 "plusInt" x y]) (lift2 "bigAdd" a b))
  , fn "sub" ["a", "b"] (both (hc "fromInt" [o2 "subInt" x y]) (lift2 "bigAdd" a (hc "neg" [b])))
  , fn "neg" ["a"]
      (onInteger a "%%p" (smallE (sub0 (fld 1 "%%p"))) (bigE (sub0 (fld 1 "%%p")) (fld 2 "%%p")))
  , -- the product of two Small values below 2^31 fits an Int; a Big times a
    -- Small goes to `mulBigSmall`
    fn "mul" ["a", "b"]
      (onInteger a "%%pa"
         (onInteger b "%%pb"
            (ite (halfWord x) (ite (halfWord y) (hc "fromInt" [o2 "mulInt" x y]) (lift2 "bigMul" a b))
               (lift2 "bigMul" a b))
            (hc "mulBigSmall" [fld 1 "%%pb", fld 2 "%%pb", x]))
         (onInteger b "%%pb"
            (hc "mulBigSmall" [fld 1 "%%pa", fld 2 "%%pa", y])
            (lift2 "bigMul" a b)))
  , -- the Big with sign s and magnitude m times the Small value k: one pass of
    -- `mulDigit` when |k| is a limb, which every factorial's step is
    fn "mulBigSmall" ["s", "m", "k"]
      (letIn "ak" (ite (lt k (int 0)) (sub0 k) k)
         (ite (lt (lv "ak") base)
            (hc "fromSM" [ite (lt k (int 0)) (sub0 s) s, hc "mulDigit" [m, lv "ak"]])
            (hc "bigMul" [s, m, ite (lt k (int 0)) (int (-1)) (int 1), hc "magNP" [sub0 (lv "ak")]])))
  ] ++ map comparisonDef ["lt", "le", "eq", "ge", "gt"] ++
  [ -- field 1 is the value of a Small and the sign of a Big
    fn "isNeg" ["a"] (onInteger a "%%p" (lt (fld 1 "%%p") (int 0)) (lt (fld 1 "%%p") (int 0)))
  , -- Euclidean, as for Int (`helperDefs`): the remainder is never negative
    fn "div" ["a", "b"]
      (both (hc "fromInt" [app (call euclidDivName) [x, y]])
         (letIn "qr" (lift2 "bigQuotRem" a b)
            (ite (hc "isNeg" [fld 2 "%%qr"])
               (ite (hc "isNeg" [b]) (hc "plus" [fld 1 "%%qr", one]) (hc "sub" [fld 1 "%%qr", one]))
               (fld 1 "%%qr"))))
  , fn "mod" ["a", "b"]
      (both (hc "fromInt" [app (call euclidModName) [x, y]])
         (letIn "qr" (lift2 "bigQuotRem" a b)
            (ite (hc "isNeg" [fld 2 "%%qr"])
               (ite (hc "isNeg" [b]) (hc "sub" [fld 2 "%%qr", b]) (hc "plus" [fld 2 "%%qr", b]))
               (fld 2 "%%qr"))))
  , fn "toInt" ["a"]
      (onInteger a "%%p" (fld 1 "%%p") (o2 "mulInt" (fld 1 "%%p") (hc "horner" [fld 2 "%%p"])))
  , -- a Big is no code point: its low 64 bits (`toInt`) could be one
    fn "toChar" ["a"] (onInteger a "%%p" (app (call intToCharName) [fld 1 "%%p"]) (int 0))
  , fn "toDouble" ["a"]
      (onInteger a "%%p" (opApp "intToDouble" [fld 1 "%%p"])
         -- a Big by its digits: `strToDouble` rounds once, as Chez's exact->inexact;
         -- a sum over the limbs would round at each of them
         (opApp "strToDouble" [hc "toStr" [a]]))
  , fn "toStr" ["a"]
      (onInteger a "%%p" (opApp "intToStr" [fld 1 "%%p"])
         (o2 "strAppend" (ite (lt (fld 1 "%%p") (int 0)) (strLit "-") (strLit "")) (hc "showMag" [fld 2 "%%p"])))
  , -- the decimal digits of a non-zero magnitude: each limb below the top one
    -- is nine digits
    fn "showMag" ["m"]
      (onList m "%%w" (strLit "")
         (onList (tl "%%w") "%%v" (opApp "intToStr" [hd "%%w"])
            (o2 "strAppend" (hc "showMag" [tl "%%w"]) (hc "pad9" [hd "%%w"]))))
  , fn "pad9" ["n"]
      (letIn "s" (opApp "intToStr" [n])
         (o2 "strAppend" (o2 "strTake" (o2 "subInt" (int 9) (opApp "strLength" [lv "s"])) (strLit "000000000"))
            (lv "s")))
  ]
  where
  lv : String -> SExp
  lv v = atom ("%%" ++ v)

  fn : String -> List String -> SExp -> (String, SExp)
  fn name params body = (integerName name, lams (map ("%%" ++) params) body)

  hc : String -> List SExp -> SExp
  hc f args = app (call (integerName f)) args

  o2 : String -> SExp -> SExp -> SExp
  o2 o p q = opApp o [p, q]

  lt, gt, eq : SExp -> SExp -> SExp
  lt = o2 "ltInt"
  gt = o2 "gtInt"
  eq = o2 "eqInt"

  sub0 : SExp -> SExp
  sub0 = o2 "subInt" (int 0)

  ite : SExp -> SExp -> SExp -> SExp
  ite = ifThenElse

  letIn : String -> SExp -> SExp -> SExp
  letIn v val body = app (lams ["%%" ++ v] body) [val]

  fld : Integer -> String -> SExp
  fld i v = app (SList [atom "sel", nat i]) [atom v]

  tuple : List SExp -> SExp
  tuple xs = SList (atom "tuple" :: xs)

  cmp3 : SExp -> SExp -> SExp
  cmp3 p q = ite (lt p q) (int (-1)) (ite (gt p q) (int 1) (int 0))

  -- -2^31 < v < 2^31, a Data.Bool
  halfWord : SExp -> SExp
  halfWord v = ite (lt v (int 2147483648)) (gt v (int (-2147483648))) (boolCon False)

  -- a case on an Integer, binding its payload to `v`
  onInteger : SExp -> String -> SExp -> SExp -> SExp
  onInteger scr v small big =
    SList [atom "case", scr, SList [atom "alt", atom (integerName "Small"), atom v, small],
                             SList [atom "alt", atom (integerName "Big"), atom v, big]]

  a, b, c, d, k, l, m, n, r, s, x, y, lo, hi, sa, ma, sb, mb, base, one : SExp
  a = lv "a"
  b = lv "b"
  c = lv "c"
  d = lv "d"
  k = lv "k"
  l = lv "l"
  m = lv "m"
  n = lv "n"
  r = lv "r"
  s = lv "s"
  lo = lv "lo"
  hi = lv "hi"
  sa = lv "sa"
  ma = lv "ma"
  sb = lv "sb"
  mb = lv "mb"
  base = int limbBase
  one = smallE (int 1)
  -- the values of Small operands `a` and `b`, inside `both`
  x = fld 1 "%%pa"
  y = fld 1 "%%pb"

  -- `small` when `a` and `b` are both Small, `big` otherwise
  both : SExp -> SExp -> SExp
  both small big = onInteger a "%%pa" (onInteger b "%%pb" small big) big

  -- a `big` helper applied to the signs and magnitudes of two Integers
  lift2 : String -> SExp -> SExp -> SExp
  lift2 f p q = hc f [hc "sign" [p], hc "mag" [p], hc "sign" [q], hc "mag" [q]]

  -- `a o b` for the comparison `o` ("lt", ...), a Data.Bool
  comparisonDef : String -> (String, SExp)
  comparisonDef o = fn o ["a", "b"] (both (o2 (o ++ "Int") x y) (o2 (o ++ "Int") (lift2 "bigCmp" a b) (int 0)))

-- `integer=checked`: the Int operations, each an error where the exact result would
-- leave 64 bits. The bounds are compared before the operation, so nothing relies on
-- the wrap, except `mul`, which checks the wrapped product by dividing it back.
export
checkedDefs : List (String, SExp)
checkedDefs =
  [ fn "plus" ["a", "b"]
      (ite (o2 "geInt" b (int 0))
         (ite (o2 "gtInt" a (o2 "subInt" (int maxInt) b)) overflowTm (o2 "plusInt" a b))
         (ite (o2 "ltInt" a (o2 "subInt" (int minInt) b)) overflowTm (o2 "plusInt" a b)))
  , fn "sub" ["a", "b"]
      (ite (o2 "geInt" b (int 0))
         (ite (o2 "ltInt" a (o2 "plusInt" (int minInt) b)) overflowTm (o2 "subInt" a b))
         (ite (o2 "gtInt" a (o2 "plusInt" (int maxInt) b)) overflowTm (o2 "subInt" a b)))
  , fn "neg" ["a"] (ite (o2 "eqInt" a (int minInt)) overflowTm (o2 "subInt" (int 0) a))
  , -- -1 apart, so that the division below never sees min / -1; the product is
    -- exact when it divides back to `a` (a wrap is off by a multiple of 2^64)
    fn "mul" ["a", "b"]
      (ite (o2 "eqInt" b (int 0)) (int 0)
         (ite (o2 "eqInt" b (int (-1))) (app (call (checkedName "neg")) [a])
            (app (lams ["%%p"] (ite (o2 "eqInt" (o2 "quotInt" (atom "%%p") b) a) (atom "%%p") overflowTm))
                 [o2 "mulInt" a b])))
  , -- Euclidean, as for Int; only min / -1 leaves the range
    fn "div" ["a", "b"]
      (ite (o2 "eqInt" b (int (-1))) (app (call (checkedName "neg")) [a]) (app (call euclidDivName) [a, b]))
  , fn "mod" ["a", "b"]
      (ite (o2 "eqInt" b (int (-1))) (int 0) (app (call euclidModName) [a, b]))
  ]
  where
  fn : String -> List String -> SExp -> (String, SExp)
  fn name params body = (checkedName name, lams (map ("%%" ++) params) body)

  o2 : String -> SExp -> SExp -> SExp
  o2 o p q = opApp o [p, q]

  ite : SExp -> SExp -> SExp -> SExp
  ite = ifThenElse

  a, b : SExp
  a = atom "%%a"
  b = atom "%%b"

||| Every helper, by name.
export
allHelperDefs : List (String, SExp)
allHelperDefs = helperDefs ++ integerDefs ++ checkedDefs
