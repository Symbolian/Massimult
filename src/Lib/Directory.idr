module Lib.Directory

import Data.List
import Data.List1
import Data.String

import System.Info
%default total

public export
FileName : Type
FileName = String

public export
FilePos : Type
FilePos = (Int, Int)

export
sep : Char
sep = if isWindows then '\\' else '/'

export
dirSep : String
dirSep = cast sep

||| The library directory under a root path, and the standard library inside it.
export
libDir : String
libDir = "LambdaM"

export
stdLibDir : String
stdLibDir = "StdLib"

||| The LambdaBase (`.lbs`) library directory under a root path.
export
lbLibDir : String
lbLibDir = "LambdaB"

||| What separates the directories of a root path: `:`, on Windows `;`.
export
rootSep : Char
rootSep = if isWindows then ';' else ':'

||| The roots a root path names, in order: one directory, or several with `rootSep` between.
export
rootsOf : Maybe String -> List String
rootsOf Nothing = []
rootsOf (Just path) = filter (/= "") (forget (split (== rootSep) path))

export
fullPath : String -> List String
fullPath fp = filter (/="") $ forget $ split (==sep) fp

||| extract file name from path
export
nameFromPath: String -> String
nameFromPath fp = case fullPath fp of
                    [] => fp
                    hd :: tl => last (hd :: tl)

