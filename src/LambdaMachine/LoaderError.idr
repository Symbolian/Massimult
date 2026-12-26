-- The errors of the file loaders (LambdaMachine.LoadFile, LambdaBase.LoadFile).

module LambdaMachine.LoaderError

import LambdaMachine.Annotation

%default total

public export
data LoaderError =
        LoadError (Maybe Ann) String
      | ParseError Ann String
      | QualifierError (Maybe Ann) String
      | TypeError (Maybe Ann) String
      | CyclicDependency String
      | MissingModule Ann String

export
Show LoaderError where
  show (LoadError _ str) = "LoadError: " ++ str
  show (ParseError _ str) = "ParseError: " ++ str
  show (QualifierError _ str) = "QualifierError: " ++ str
  show (TypeError _ str) = "TypeError: " ++ str
  show (CyclicDependency str) = "CyclicDependency: " ++ str
  show (MissingModule _ str) = "MissingModule: " ++ str

export
mbAnnotation : LoaderError -> Maybe Ann
mbAnnotation (LoadError ann _) = ann
mbAnnotation (ParseError ann _) = Just ann
mbAnnotation (QualifierError ann _) = ann
mbAnnotation (TypeError ann _) = ann
mbAnnotation (CyclicDependency _) = Nothing
mbAnnotation (MissingModule ann _) = (Just ann)
