module Lib.Extension.Data.String

import Data.Maybe
import Data.String

import Lib.Other
public export
mbSubscript0to9 : Int -> Maybe String
mbSubscript0to9 0 = Just "₀"
mbSubscript0to9 1 = Just "₁"
mbSubscript0to9 2 = Just "₂"
mbSubscript0to9 3 = Just "₃"
mbSubscript0to9 4 = Just "₄"
mbSubscript0to9 5 = Just "₅"
mbSubscript0to9 6 = Just "₆"
mbSubscript0to9 7 = Just "₇"
mbSubscript0to9 8 = Just "₈"
mbSubscript0to9 9 = Just "₉"
mbSubscript0to9 _ = Nothing

public export
mbSuperscript0to9 : Int -> Maybe String
mbSuperscript0to9 0 = Just "⁰"
mbSuperscript0to9 1 = Just "¹"
mbSuperscript0to9 2 = Just "²"
mbSuperscript0to9 3 = Just "³"
mbSuperscript0to9 4 = Just "⁴"
mbSuperscript0to9 5 = Just "⁵"
mbSuperscript0to9 6 = Just "⁶"
mbSuperscript0to9 7 = Just "⁷"
mbSuperscript0to9 8 = Just "⁸"
mbSuperscript0to9 9 = Just "⁹"
mbSuperscript0to9 _ = Nothing

intToSubscriptH : Int -> String
intToSubscriptH x = fromMaybe "" (mbSubscript0to9 x)

intToSuperscriptH : Int -> String
intToSuperscriptH x = fromMaybe "" (mbSuperscript0to9 x)

||| Assume that the Int is non-negative.
public export
intToSubscript : Int -> String
intToSubscript x =
  let d = x `div` 10 in
  let m = x `mod` 10 in
  let x = intToSubscriptH m in
  ifThenElse (d == 0) x $
    let xs = intToSubscript d in
    xs ++ x

||| Assume that the Int is non-negative.
public export
intToSuperscript : Int -> String
intToSuperscript x =
  let d = x `div` 10 in
  let m = x `mod` 10 in
  let x = intToSuperscriptH m in
  ifThenElse (d == 0) x $
    let xs = intToSuperscript d in
    xs ++ x

public export
natToSubscript : Nat -> String
natToSubscript x = intToSubscript (cast x)

public export
natToSuperscript : Nat -> String
natToSuperscript x = intToSuperscript (cast x)

export
strHead : String -> Char
strHead "" = error "Prelude.Strings: attempt to take the head of an empty string"
strHead x = assert_total $ prim__strHead x

export
stripSuffix : String -> String -> Maybe String
stripSuffix suf str =
  if isSuffixOf suf str
    then Just (pack (take (minus (length str) (length suf)) (unpack str)))
    else Nothing

export
intercalate : (sep : String) -> (xss : List String) -> String
intercalate sep xss =
  let sep = unpack sep in
  let xss = map unpack xss in
  pack (Data.List.intercalate sep xss)
