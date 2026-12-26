-- LambdaMachine.Annotation: Annotations for finding source positions

module LambdaMachine.Annotation

import Lib.Directory
import Me.Russoul.Text.Position
import Me.Russoul.Text.Range

%default total

-- *** Utility stuff

public export
record Ann where
   constructor MkAnn
   file : FileName
   startPos : FilePos
   endPos : FilePos

export
showPos : FilePos -> String
showPos (l, c) = show (l + 1) ++ ":" ++ show (c + 1)

export
minPos : FilePos -> FilePos -> FilePos
minPos p1 p2 =
  if p1 == (0,0)
    then p2
    else if p2 == (0,0)
      then p1
      else if fst p1 < fst p2
        then p1
        else if fst p1 > fst p2
          then p2
          else if snd p1 < snd p2
            then p1
            else p2

export
maxPos : FilePos -> FilePos -> FilePos
maxPos p1 p2 =
  if p1 == (0,0)
    then p2
    else if p2 == (0,0)
      then p1
      else if fst p1 > fst p2
        then p1
        else if fst p1 < fst p2
          then p2
          else if snd p1 > snd p2
            then p1
            else p2

export
emptyAnn : Ann
emptyAnn = MkAnn "" (0,0) (0,0)

export
mergeAnnotations : Ann -> Ann -> Ann
mergeAnnotations ann1 ann2 =
    if file ann1 == ""
      then if file ann2 == ""
        then emptyAnn
        else ann2
      else if file ann2 == ""
        then ann1
        else MkAnn (file ann1) (minPos (startPos ann1) (startPos ann2)) (maxPos (endPos ann1) (endPos ann2))

export
Eq Ann where
  (MkAnn f1 s1 e1) == (MkAnn f2 s2 e2) = f1 == f2 && s1 == s2 && e1 == e2

export
Ord Ann where
  compare (MkAnn f1 s1 e1) (MkAnn f2 s2 e2) =
    case compare f1 f2 of
      EQ => case compare s1 s2 of
        EQ => compare e1 e2
        o  => o
      o => o

export
Show Ann where
  show ann = if file ann == "" && startPos ann == (0,0) && endPos ann == (0,0)
                    then ""
                    else file ann ++ ":" ++ showPos (startPos ann) ++ "-" ++ showPos (endPos ann)

export
fromLoc : FileName -> Either Range Position -> Ann
fromLoc file (Left r) = MkAnn file (cast r.start) (cast r.end)
fromLoc file (Right p) = MkAnn file (cast p) (cast p)

export
toRange : Ann -> Range
toRange (MkAnn _ s e) = MkRange (cast s) (cast e)
