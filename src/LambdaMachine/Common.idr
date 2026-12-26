module LambdaMachine.Common

import Lib.Id

%default total

||| Name of a constructor: Uppercase
public export
ConstrId : Type
ConstrId = Id

||| Name of a term variable: Lowercase
public export
VarId : Type
VarId = Id

||| Name of a hole: Starts with a ?
public export
HoleId : Type
HoleId = Id

||| Name of a type constant: Uppercase
public export
TypeId : Type
TypeId = Id

||| Name of a type variable: Lowercase
public export
TypeVarId : Type
TypeVarId = Id

||| Numeric index of a constructor within its data type (0-based, ascending by name).
public export
ConstrTag : Type
ConstrTag = Nat
