module Lib.Extension.Data.SortedMap

import Data.List
import Data.SortedSet

import public Data.SortedMap
public export
Map : Type -> Type -> Type
Map k v = SortedMap k v

namespace List
  public export
  delete' : SortedMap k v -> List k -> SortedMap k v
  delete' map [] = map
  delete' map (x :: xs) = delete' (delete' map x) xs

  public export
  const : Ord k => List k -> v -> SortedMap k v
  const [] _ = SortedMap.empty
  const (x :: xs) e = insert x e (const xs e)

namespace Set
  public export
  delete' : SortedMap k v -> SortedSet k -> SortedMap k v
  delete' map = delete' map . Prelude.toList

  public export
  const : Ord k => SortedSet k -> v -> SortedMap k v
  const set e = List.const (Prelude.toList set) e

export
self : Ord a => SortedSet a -> Map a a
self = SortedMap.fromList . map dup . Prelude.toList
