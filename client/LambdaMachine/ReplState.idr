module LambdaMachine.ReplState

import Lib.Directory
import Lib.Id
import Massimult.Job
import Massimult.Pipeline

%default total

public export
record ReplState where
   constructor MkReplState
   condFile : Maybe FileName
   condSource : Maybe String
   ||| The loaded program and what the steps have made of it; Nothing before a load
   condFront : Maybe FrontState
   frontOptions : FrontOptions
   ||| A sum: 1 count the reductions of engine Lambda, 4 trace
   debugLevel : Int
   feedback: Maybe String
   condRootPath : Maybe FileName
   ||| Modules loaded beside the program and kept whole (step 3 prunes nothing of them)
   keepModules : List Namespace
   ||| False: engine Lambda, in this program. True: engine Matrima, at an endpoint
   onEndpoint : Bool
   ||| The program of the local endpoint; Nothing leaves it to $MATRIMA_HOME and the search path
   endpoint : Maybe String
   ||| Workers at the endpoint; 0 leaves the number to it
   threads : Integer
   ||| One of the endpoint's profiles by name; "" is its default
   profile : String
   ||| Hint lines given beside the program's own
   moreHints : List String
   ||| What a job asks for at most
   limits : Limits
   quit : Bool
   -- False: the caller prints an evaluation's result itself (-t with a file), so Eval
   -- leaves it out of the feedback. Rendering is not free: a LambdaBase list is a
   -- right-nested chain of injections, each level indented further, and its text grows
   -- with the square of its length.
   renderResult : Bool
   ||| A run of a file at a service: the file that holds its standard input (Massimult.Cloud)
   jobInput : Maybe String
   ||| The report of the last evaluation that gave a value
   runReport : Maybe String
   ||| The input of a job at a service goes line by line also when it is no terminal's
   dialogue : Bool

-- 1 count-reductions | 2 calculate-memory
public export
defaultDebugLevel : Int
defaultDebugLevel = 3

export
emptyReplState : ReplState
emptyReplState = MkReplState
    Nothing
    Nothing
    Nothing
    lambdaFrontOptions
    defaultDebugLevel
    Nothing
    Nothing
    []
    False
    Nothing
    0
    ""
    []
    noLimits
    False
    True
    Nothing
    Nothing
    False
