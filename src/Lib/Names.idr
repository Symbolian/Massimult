-- = Names: fresh variable names

module Lib.Names

import Data.Fin
import Data.List
import Data.Nat

import Lib.Extension.Data.List
import Lib.Extension.Data.Stream
import Lib.Id
import Lib.Other
%default total


-- === Variables for tests

||| Generator of var names (step1)
export
primVarNames : List String
primVarNames = ["x", "y", "z", "u", "v", "w"]

||| Generator of var names (step1)
export
primTypeVarNames : List String
primTypeVarNames = ["alpha", "beta", "gamma", "delta", "epsilon", "zeta"]

export
genVar : List String -> Int -> String
genVar pvn i =
  let l           = cast $ length pvn
      startIndex  = i `mod` l
      appendixNat = i `div` l
  in
      let Just (_, start, _) = splitAt pvn (cast startIndex)
             | _ => assert_total $ idris_crash "genVar"
      in if appendixNat == 0 then start else start ++ show appendixNat

export
genInts : Nat -> Stream Nat
genInts n = n :: genInts (n + 1)

||| Generator of var ids
export
genVarIds : Stream Id
genVarIds = map (MkId . (genVar primVarNames) . cast) (genInts 0)

||| Generator of var ids
export
mvarIds : Stream Id
mvarIds = map (\ i => MkId ("__" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds00 : Stream Id
mvarIds00 = map (\ i => MkId ("_00" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds01 : Stream Id
mvarIds01 = map (\ i => MkId ("_01" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds02 : Stream Id
mvarIds02 = map (\ i => MkId ("_02" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds03 : Stream Id
mvarIds03 = map (\ i => MkId ("_03" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds04 : Stream Id
mvarIds04 = map (\ i => MkId ("_04" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds05 : Stream Id
mvarIds05 = map (\ i => MkId ("_05" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of var ids
export
mvarIds2 : Stream Id
mvarIds2 = map (\ i => MkId ("_2" ++ genVar primVarNames (cast i))) (genInts 0)

||| Generator of type var ids
export
typeVarIds : Stream Id
typeVarIds = map (MkId . (genVar primTypeVarNames) . cast) (genInts 0)

||| Generator of type var ids
export
toLambdaBaseFreshVars : Stream Id
toLambdaBaseFreshVars = map (\ i => MkId ("_to_lam_base" ++ genVar primVarNames (cast i))) (genInts 0)


export
freshId : List Id -> Id
freshId ids = assert_total $ streamFind (\ e => not (elem e ids)) genVarIds
