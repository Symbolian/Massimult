module LambdaBase.EvalError

%default total

||| What an evaluation ends with when it does not end with a value.
public export
data EvalError : Type where
  RunOutOfReductions : Int -> EvalError
  ||| A memory limit was breached; the message names which memory
  ||| and how to raise it.
  RunOutOfMemory : String -> EvalError
  ||| A division primitive met a zero divisor.
  DivisionByZero : EvalError
  ||| doubleToInt of NaN, of an infinity or of a value out of range.
  InvalidConversion : EvalError
  ||| codePointAt with an index outside [0, strLength).
  IndexOutOfRange : EvalError
  ||| An index error with a message: an IOArray operation on a freed store;
  ||| the message tells it from a bad index.
  IndexError : String -> EvalError
  ||| The `error` primitive fired: the user's message.
  UserError : String -> EvalError
  ||| A file-IO primitive failed: its message.
  FileError : String -> EvalError
  ||| A socket primitive failed: its message.
  SocketError : String -> EvalError
  ||| Every process waits on a channel and main has no answer
  ||| (Control.Process).
  Deadlock : String -> EvalError
  OtherError : String -> EvalError

export
Show EvalError where
  show (RunOutOfReductions n) = "\nRun out of reductions: " ++ show n
  show (RunOutOfMemory s) = "\nRun out of memory: " ++ s
  show DivisionByZero = "\nDivision by zero"
  show InvalidConversion = "\nInvalid conversion (NaN/infinite/out of range)"
  show IndexOutOfRange = "\nIndex out of range"
  show (IndexError s) = "\nIndex out of range: " ++ s
  show (UserError s) = "\nError: " ++ s
  show (FileError s) = "\nFile error: " ++ s
  show (SocketError s) = "\nSocket error: " ++ s
  show (Deadlock s) = "\nDeadlock: " ++ s
  show (OtherError s) = "\nEvalError: " ++ s
