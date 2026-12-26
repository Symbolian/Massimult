||| Idris's stdio and System.File primitives as Massimult primitives.
||| Part of the Idris 2 to LambdaBase translation (`ToLambdaBase`).
module IdrisLB.Stdio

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

%default covering

-- *** stdio and System.File

||| An Idris IO primitive as the Massimult primitives it comes to.
public export
record StdioPrim where
  constructor MkStdioPrim
  primName : String
  params : List String
  ||| What runs the effect, over `params`.
  fire : SExp
  ||| What Idris's primitive returns, when that is always the same (`()`); otherwise it
  ||| returns the value of `fire`.
  result : Maybe SExp
  ||| A call with every argument is `fire` itself rather than a call of the definition
  ||| (`saturatedStdio`): the small primitives, for which the call costs about as much as
  ||| the work. The others dispatch on a handle and chain several effects.
  inlined : Bool
  ||| The helpers (`helperDefs`) the definition calls.
  helpersUsed : List String

export
strLit : String -> SExp
strLit t = SList [atom "str", SStr t]

export
mkUnit : SExp
mkUnit = SList [atom "inj", atom "Builtin.MkUnit", nat 0, unit]

export
isInt : SExp -> Integer -> SExp
isInt x i = opApp "eqInt" [x, int i]

||| Field `i` of what the effect boxed as `v` returned (`{…, World}`, the World last).
export
field : String -> Integer -> SExp
field v i = app (SList [atom "sel", nat i]) [boxed v]

-- `System.File`'s pointers are one family, so `prim__nullAnyPtr` can test any of them
-- (`FilePtr` is an `AnyPtr`, and a `Ptr String` becomes one by `believe_me`): a failed
-- open, a standard stream by its file descriptor, a port, and a string.
export
ptrCon : String -> Integer -> List SExp -> SExp
ptrCon c i fields = SList [atom "inj", atom c, nat i, SList (atom "tuple" :: fields)]

export
nullPtr : SExp
nullPtr = ptrCon "__Idris.NullPtr" 0 []

export
stdPtr : Integer -> SExp
stdPtr fd = ptrCon "__Idris.StdPtr" 1 [int fd]

export
portPtr : SExp -> SExp
portPtr q = ptrCon "__Idris.PortPtr" 2 [q]

export
strPtr : SExp -> SExp
strPtr t = ptrCon "__Idris.StrPtr" 3 [t]

||| A case on the pointer `p`, whose field the branches read as `boxed v`.
export
onPtr : SExp -> String -> (nullB, stdB, portB, strB : SExp) -> SExp
onPtr p v nullB stdB portB strB =
  SList [atom "case", p, alt "__Idris.NullPtr" nullB, alt "__Idris.StdPtr" stdB,
         alt "__Idris.PortPtr" portB, alt "__Idris.StrPtr" strB]
  where
  alt : String -> SExp -> SExp
  alt c b = SList [atom "alt", atom c, atom v, b]

||| On a pointer `%%f`: what stdin (`StdPtr 0`) gives, what a port gives, and `other` for
||| the rest.
export
onStream : SExp -> (SExp -> SExp) -> SExp -> SExp
onStream stdinB portB other =
  onPtr (atom "%%f") "%%p" other (ifThenElse (isInt (boxed "%%p") 0) stdinB other)
        (portB (boxed "%%p")) other

export
readCharListName : String
readCharListName = "__Idris.readCharList"

-- Idris erases `IORes` (`MkIORes x w` is `x` in this IR), so these return the result
-- alone, and the World that the program passes on goes nowhere: see `letIn` for what
-- orders them. Inside one, the effects take each other's Worlds, and it forces the last
-- before it answers. `prim_getLine w` is `{eof, s, w'}`. Idris's `getLine` has no end
-- of input: it returns "" there, which is that `s`, so `eof` is not read. `putChar`
-- writes the whole code point, where Idris's writes one byte, and `getChar` reads one,
-- where Idris's reads a byte: text in and out stays whole, and ASCII is the same; the
-- end of input is 255, Idris's `getChar` there.
--
-- `System.File` on its handles (`fileDefs`): stderr and stdout write with `prim_putErr`
-- and `prim_putStr`, stdin reads with `prim_getLine` and `prim_getChar`, a port with the
-- file primitives. A line keeps its '\n', as `fgets` does: Massimult's readings strip
-- it, and the end-of-file flag right after (`prim_fileEof`, `prim_stdinEof`) says
-- whether there was one, since a line that ends the stream without one sets it. The
-- file primitives abort the run where C fails, so the failures a program checks for
-- are checked first: opening a missing file to read, or removing one, answers as C's
-- ENOENT does (`fileErrno`). Append emulates C's "a" by writing the old contents to a
-- new file first (within `prim_readAll`'s ceiling); the read-write modes are not
-- supported.
export
stdioPrims : List StdioPrim
stdioPrims =
  [ MkStdioPrim "Prelude.IO.prim__putStr" ["%%s", "%%w"]
      (opApp "prim_putStr" [atom "%%s", atom "%%w"]) (Just mkUnit) True []
  , MkStdioPrim "Prelude.IO.prim__putChar" ["%%c", "%%w"]
      (opApp "prim_putStr" [opApp "strFromCodePoint" [atom "%%c"], atom "%%w"]) (Just mkUnit) True []
  , MkStdioPrim "Prelude.IO.prim__getStr" ["%%w"]
      (app (SList [atom "sel", nat 2]) [opApp "prim_getLine" [atom "%%w"]]) Nothing True []
  , MkStdioPrim "Prelude.IO.prim__getChar" ["%%w"]
      (boxCase (app (SList [atom "sel", nat 1]) [opApp "prim_getChar" [atom "%%w"]]) "%%b"
        (ifThenElse (isInt (boxed "%%b") (-1)) (int 255) (boxed "%%b")))
      Nothing True []
  , MkStdioPrim "System.File.ReadWrite.prim__writeLine" ["%%f", "%%s", "%%w"]
      (onPtr f "%%p" (int 0)
        -- stdout first: it is the handle a program writes to most
        (ifThenElse (isInt (boxed "%%p") 1) (written (opApp "prim_putStr" [s, w]))
          (ifThenElse (isInt (boxed "%%p") 2) (written (opApp "prim_putErr" [s, w])) (int 0)))
        (written (opApp "prim_writeString" [boxed "%%p", s, w]))
        (int 0))
      Nothing False []
  , MkStdioPrim "System.File.ReadWrite.prim__readLine" ["%%f", "%%w"]
      (onStream (lineOf (opApp "prim_getLine" [w]) (\w' => opApp "prim_stdinEof" [w']))
        (\q => lineOf (opApp "prim_readLine" [q, w]) (\w' => opApp "prim_fileEof" [q, w']))
        nullPtr)
      Nothing False []
  , MkStdioPrim "System.File.ReadWrite.prim__readChar" ["%%f", "%%w"]
      (onStream (first (opApp "prim_getChar" [w])) (\q => first (opApp "prim_readChar" [q, w]))
        (int (-1)))
      Nothing False []
  , MkStdioPrim "System.File.ReadWrite.prim__readChars" ["%%n", "%%f", "%%w"]
      (boxCase (app (call concatStringsName)
                 [app (call codePointStringsName) [app (call readCharListName) [atom "%%n", f, w]]])
        "%%t" (strPtr (boxed "%%t")))
      Nothing False [readCharListName, concatStringsName, concatPairsName, codePointStringsName]
  , MkStdioPrim "System.File.ReadWrite.prim__seekLine" ["%%f", "%%w"]
      (onStream (boxCase (opApp "prim_getLine" [w]) "%%b" (int 0))
        (\q => boxCase (opApp "prim_readLine" [q, w]) "%%b" (int 0)) (int (-1)))
      Nothing False []
  , MkStdioPrim "System.File.ReadWrite.prim__eof" ["%%f", "%%w"]
      (onStream (first (opApp "prim_stdinEof" [w])) (\q => first (opApp "prim_fileEof" [q, w]))
        (int 0))
      Nothing False []
  , MkStdioPrim "System.File.Handle.prim__open" ["%%path", "%%mode", "%%w"]
      (modeIs ["r", "rb"] (ifExists (\w' => openTo "prim_openFileIn" w') (\_ => nullPtr))
        (modeIs ["w", "wb"] (openTo "prim_openFileOut" w)
          (modeIs ["a", "ab"] (ifExists appendTo (\w' => openTo "prim_openFileOut" w'))
            (opApp "error" [opApp "strAppend" [strLit "idris2-lambdabase: openFile mode ",
                              opApp "strAppend" [atom "%%mode", strLit " is not supported"]]]))))
      Nothing False []
  , MkStdioPrim "System.File.Handle.prim__close" ["%%f", "%%w"]
      (onPtr f "%%p" mkUnit mkUnit (boxCase (opApp "prim_closeFile" [boxed "%%p", w]) "%%b" mkUnit) mkUnit)
      Nothing False []
  , MkStdioPrim "System.File.ReadWrite.prim__removeFile" ["%%path", "%%w"]
      (ifExists (\w' => boxCase (opApp "prim_deleteFile" [atom "%%path", w']) "%%b" (int 0))
                (\_ => int (-1)))
      Nothing False []
  ]
  where
  f, s, w : SExp
  f = atom "%%f"
  s = atom "%%s"
  w = atom "%%w"

  -- a write, then 1, fputs's success
  written : SExp -> SExp
  written e = boxCase e "%%b" (int 1)

  -- the first field of an effect's result: a code point, a flag
  first : SExp -> SExp
  first e = app (SList [atom "sel", nat 1]) [e]

  -- a line from a reading `{eof, s, w'}`, with its '\n' unless the flag `eofAfter w'`
  -- says the stream ended right after it
  lineOf : SExp -> (SExp -> SExp) -> SExp
  lineOf reading eofAfter =
    boxCase reading "%%r"
      (ifThenElse (isInt (field "%%r" 1) 1) (strPtr (strLit ""))
        (boxCase (eofAfter (field "%%r" 3)) "%%e"
          (strPtr (ifThenElse (isInt (field "%%e" 1) 1) (field "%%r" 2)
                     (opApp "strAppend" [field "%%r" 2, strLit "\n"])))))

  modeIs : List String -> SExp -> SExp -> SExp
  modeIs ms yes no =
    ifThenElse (foldr1 (\a, b => ifThenElse a (boolCon True) b)
                 (map (\m => opApp "eqStr" [atom "%%mode", strLit m]) ms)) yes no
    where
    foldr1 : (SExp -> SExp -> SExp) -> List SExp -> SExp
    foldr1 _ [] = boolCon False
    foldr1 _ [x] = x
    foldr1 g (x :: xs) = g x (foldr1 g xs)

  -- `yes` or `no` on the World after asking whether the file exists
  ifExists : (SExp -> SExp) -> (SExp -> SExp) -> SExp
  ifExists yes no =
    boxCase (opApp "prim_fileExists" [atom "%%path", w]) "%%x"
      (ifThenElse (isInt (field "%%x" 1) 1) (yes (field "%%x" 2)) (no (field "%%x" 2)))

  openTo : String -> SExp -> SExp
  openTo o w' = boxCase (opApp o [atom "%%path", w']) "%%o" (portPtr (field "%%o" 1))

  -- C's "a" on an existing file: its contents, then a new file that starts with them
  appendTo : SExp -> SExp
  appendTo w' =
    boxCase (opApp "prim_openFileIn" [atom "%%path", w']) "%%i"
      (boxCase (opApp "prim_readAll" [field "%%i" 1, field "%%i" 2]) "%%a"
        (boxCase (opApp "prim_closeFile" [field "%%i" 1, field "%%a" 2]) "%%c"
          (boxCase (opApp "prim_openFileOut" [atom "%%path", boxed "%%c"]) "%%o"
            (boxCase (opApp "prim_writeString" [field "%%o" 1, field "%%a" 1, field "%%o" 2]) "%%v"
              (portPtr (field "%%o" 1))))))

||| The foreign functions of `System.File` and its helpers that fire nothing: the
||| standard handles, the pointer questions, and what `fileErrno`, `strerror`, `fflush`
||| and `free` answer. Every failure the definitions above can have is a missing file
||| (or a write to stdin, which C answers with EBADF instead), so `fileErrno` is ENOENT
||| as `idris2_fileErrno` returns it: 2, `FileNotFound`.
export
fileDefs : List (String, List String, SExp)
fileDefs =
  [ ("System.File.Virtual.prim__stdin", [], stdPtr 0)
  , ("System.File.Virtual.prim__stdout", [], stdPtr 1)
  , ("System.File.Virtual.prim__stderr", [], stdPtr 2)
  , ("PrimIO.prim__nullAnyPtr", [], lams ["%%f"] (onPtr (atom "%%f") "%%p" (int 1) (int 0) (int 0) (int 0)))
  , ("Prelude.IO.prim__getString", [],
      lams ["%%f"] (onPtr (atom "%%f") "%%p" (strLit "") (strLit "") (strLit "") (boxed "%%p")))
  , ("System.FFI.prim__free", [], lams ["%%f", "%%w"] mkUnit)
  , ("System.File.Error.prim__error", [], lams ["%%f", "%%w"] (int 0))
  , ("System.File.Process.prim__flush", [], lams ["%%f", "%%w"] (int 0))
  , ("System.File.Error.prim__fileErrno", [], lams ["%%w"] (int 2))
  -- the C library's text for the errors there can be, as Idris's JavaScript backend
  -- answers any other
  , ("System.Errno.prim__strerror", [], lams ["%%e", "%%w"]
      (ifThenElse (isInt (atom "%%e") 2) (strLit "No such file or directory")
        (ifThenElse (isInt (atom "%%e") 9) (strLit "Bad file descriptor")
          (opApp "strAppend" [strLit "Error code: ", opApp "intToStr" [atom "%%e"]]))))
  ]

-- Up to `%%n` code points of the stream `%%f`, a list, each read on the World of the one
-- before: `prim__readChars` forces it whole before it answers.
export
readCharListDef : SExp
readCharListDef =
  lams ["%%n", "%%f", "%%w"]
    (ifThenElse (opApp "leInt" [atom "%%n", int 0]) nilCon
      (boxCase reading "%%r"
        (ifThenElse (isInt (field "%%r" 1) (-1)) nilCon
          (consCon (field "%%r" 1)
            (app (call readCharListName)
                 [opApp "subInt" [atom "%%n", int 1], atom "%%f", field "%%r" 2])))))
  where
  ended : SExp
  ended = SList [atom "tuple", int (-1), atom "%%w"]

  reading : SExp
  reading = onStream (opApp "prim_getChar" [atom "%%w"])
              (\q => opApp "prim_readChar" [q, atom "%%w"]) ended

||| The primitive `n` called with one argument per parameter, if it is one: `tm` inlines
||| such a call, which saves the call and, for `()`, a box and the `MkUnit` it holds.
export
saturatedStdio : NamedCExp -> List NamedCExp -> Maybe StdioPrim
saturatedStdio (NmRef _ n) as =
  find (\p => p.inlined && p.primName == globalId n && length p.params == length as) stdioPrims
saturatedStdio _ _ = Nothing

||| `fire` with `args` for the parameters. `fire` binds only `%%` names, which the
||| program's own terms never have free, so it can capture nothing.
export
firedWith : StdioPrim -> List SExp -> SExp
firedWith p args = go p.fire
  where
  go : SExp -> SExp
  go e@(SAtom a) = fromMaybe e (lookup a (zip p.params args))
  go (SList xs) = SList (map go xs)
  go e = e

||| A call of `p` whose effect is `fired`: it runs the effect and returns what Idris's
||| primitive does. The box's field is not read, so its name cannot capture.
export
primCall : StdioPrim -> SExp -> SExp
primCall p fired = maybe fired (boxCase fired "%%b") p.result
