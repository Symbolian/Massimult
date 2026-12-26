-- Id : Identifiers or Symbols

module Lib.Id

import Data.List1
import Data.String

import Decidable.Equality

import Lib.Other
import Lib.Pretty

import Text.PrettyPrint.Prettyprinter
%default total

public export
data Namespace : Type where
  MkNamespace : List1 String -> Namespace

export
Show Namespace where
  show (MkNamespace l) = concat (intersperse "." (forget l))

export
Eq Namespace where
  (MkNamespace a) == (MkNamespace b) = a == b

export
Ord Namespace where
  compare (MkNamespace a) (MkNamespace b) = compare a b

public export
data Id : Type where
  MkId : String -> Id

public export
FromString Id where
  fromString = MkId

export
(.str) : Id -> String
(MkId x).str = x

export
isQualified : Id -> Bool
isQualified (MkId str) =
  case forget $ split (== '.') str of
    [ a ] => False
    _     => True

export
getUnqualified : Id -> String
getUnqualified (MkId str) =
  case forget $ split (== '.') str of
    []     => error ("Lang>>getUnqualified:impossible un empty list")
    hd::tl => last (hd::tl)

export
splitQualified : Id -> (List String, String)
splitQualified (MkId str) = case forget $ split (== '.') str of
                                [id] => ([], id)
                                []   => error "Lang>>splitQualified:emptyId"
                                l@(hd::tl) => (take (length tl) l, last l)

||| Assumes that the Id is unqualified!
export
qualify : Namespace -> Id -> Id
qualify (MkNamespace nsl) id =
  case split (== '.') id.str of
    _ ::: [] => MkId (concat (intersperse "." (forget nsl ++ [id.str])))
    _ => error "qualify: violated assumption!"

export
withQualifiers : Namespace -> Id -> Id
withQualifiers (MkNamespace nsl) id =
  if isQualified id then id else MkId (concat (intersperse "." (forget nsl ++ [id.str])))

export
isUppercaseId : Id -> Bool
isUppercaseId id =
  let str = getUnqualified id
  in case strM str of
     StrCons x _ => isUpper x
     StrNil      => error "Lib.Control.Id.isUppercaseId>>impossible empty id"

export
isLowercaseId : Id -> Bool
isLowercaseId = not . isUppercaseId

export
idInjective : {x,y : String} -> (MkId x = MkId y) -> x = y
idInjective Refl = Refl

public export
Eq Id where
  (MkId s1) == (MkId s2) = s1 == s2

public export
Ord Id where
  compare (MkId s1) (MkId s2) = compare s1 s2

public export
Show Id where
  show (MkId s1) = s1

public export
Pretty Id where
  pretty (MkId s1) = pretty s1

public export
DecEq Id where
  decEq (MkId s1) (MkId s2) with (decEq s1 s2)
    decEq (MkId s1) (MkId s2) | Yes prf = Yes (cong MkId prf)
    decEq (MkId s1) (MkId s2) | No contra = No (\h : MkId s1 = MkId s2 => contra (idInjective h))
