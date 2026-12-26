module LambdaMachine.SemanticToken


import Derive.Prelude
import LambdaMachine.Annotation
import Lib.Directory

%hide TT.FilePos
%language ElabReflection

public export
data SemanticTag = Local | Function | Constructor | TypeVar | TypeConstructor | Namespace | Hole | Keyword | Comment

%runElab derive "SemanticTag" [Show, Eq, Ord]

public export
record SemanticToken where
  constructor MkSemanticToken
  file : FileName
  start : FilePos
  end : FilePos
  tag : SemanticTag

%runElab derive "SemanticToken" [Show, Eq]

public export
Ord SemanticToken where
  compare (MkSemanticToken file start end tag) (MkSemanticToken file' start' end' tag') =
        compare file file'
    <+> compare start start'
    <+> compare end end'
    <+> compare tag tag'

export
tag : Ann -> SemanticTag -> SemanticToken
tag ann t = MkSemanticToken ann.file ann.startPos ann.endPos t
