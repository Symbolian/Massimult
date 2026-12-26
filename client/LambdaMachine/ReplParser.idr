module LambdaMachine.ReplParser

import Data.Fin
import Data.String

import LambdaMachine.Lang
import LambdaMachine.Lexer
import LambdaMachine.Parser
import LambdaMachine.Pretty

import Lib.Directory
import Lib.Id
import Lib.Pretty

import Me.Russoul.Text.Parser

import Text.Lexer
import Text.PrettyPrint.Prettyprinter
%default covering

public export
data EvalTerm =
  BindingTerm Id Tm
  | SimpleTerm Tm

export
covering
Show EvalTerm where
  show (BindingTerm id tm) = "BindingTerm id: " ++ show id ++ " tm: " ++ show (prettyTm {ann = ()} 0 tm)
  show (SimpleTerm tm) = "SimpleTerm " ++ show (prettyTm {ann = ()} 0 tm)

public export
data SetupItem =
  DebugLevel (Maybe Integer)
  | Threads (Maybe Integer)
  | Cells (Maybe Integer)
  | Profile (Maybe String)
  | Endpoint (Maybe String)

public export
data ReplCommand : Type where
    Check  : Tm -> ReplCommand
    Load   : String -> ReplCommand
    Reload : ReplCommand
    LoadFile : FileName -> ReplCommand
    Eval : Maybe EvalTerm -> ReplCommand
    Display : String -> ReplCommand
    Compile  : ReplCommand
    Setup : SetupItem -> ReplCommand
    Engine : Maybe String -> ReplCommand
    Debug  : String -> ReplCommand
    Help : Maybe String -> ReplCommand
    Quit   : ReplCommand

export
covering
Show ReplCommand where
      show (Check tm) = "Check" ++ show (prettyTm {ann = ()} 0 tm)
      show (Load fileName) =  "Load" ++ fileName
      show Reload = "Reload"
      show (LoadFile fileName) = "LoadFile " ++ fileName
      show (Eval condTerm) = "Eval " ++
                                (case condTerm of
                                    Just tm => " (" ++ show tm ++ ")"
                                    Nothing => "main")
      show (Display arg) = "Display " ++ arg
      show Compile = "Compile"
      show (Setup arg) = "Setup"
      show (Engine eng) = "Engine " ++ show eng
      show (Debug arg) = "Debug " ++ arg
      show (Help Nothing) = "Help"
      show (Help (Just str)) = "Help " ++ str
      show Quit = "Quit"

export
exact : String -> Rule ()
exact req
    = terminal "exact" (\x => case x of
                           Ident s => if s == req then Just ()
                                                  else Nothing
                           _ => Nothing)

%hint
defaultIndentInfo : IndentInfo
defaultIndentInfo = MkIndentInfo (-1)

export
parseEvalTerm : Rule EvalTerm
parseEvalTerm = update skip >> do
      keyword "let"
      commit
      bindId <- idLower
      symbol "="
      body <- term "interactive"
      pure (BindingTerm (MkId bindId) body)
    <|> do
      tm <- term "interactive"
      pure (SimpleTerm tm)

export
setupItem : Rule SetupItem
setupItem = do
        exact "debug"
        commit
        _ <- optional (symbol "=")
        condNum <- optional intParser
        pure (DebugLevel condNum)
    <|> do
        exact "threads"
        commit
        _ <- optional (symbol "=")
        condNum <- optional intParser
        pure (Threads condNum)
    <|> do
        exact "cells"
        commit
        _ <- optional (symbol "=")
        condNum <- optional intParser
        pure (Cells condNum)
    <|> do
        exact "profile"
        commit
        _ <- optional (symbol "=")
        name <- optional (idLower <|> idUpper)
        pure (Profile name)
    <|> do
        exact "endpoint"
        commit
        pure (Endpoint Nothing)

export
filenameP : Rule ReplCommand
filenameP = do
        n <- some filename
        pure (Load (concat n))

export
command : Rule ReplCommand
command = update skip >> do
        symbol ":"
        (exact "l" <|> exact "load")
        commit
        filenameP
    <|> do
        symbol ":"
        (exact "r" <|> exact "reload")
        commit
        pure Reload
    <|> do
        symbol ":"
        (exact "ty" <|> exact "type")
        commit
        tm <- term ""
        pure (Check tm)
    <|> do
        symbol ":"
        (exact "d" <|> exact "display")
        commit
        n <- idLower
        pure (Display n)
    <|> do
        symbol ":"
        (exact "c" <|> exact "compile")
        commit
        pure Compile
    <|> do
        symbol ":"
        exact "n" <|> exact "engine"
        commit
        en <- optional idUpper
        pure (Engine en)

    <|> do
        symbol ":"
        (exact "u" <|> exact "debug")
        commit
        n <- idLower
        pure (Debug n)
    <|> do
        symbol ":"
        (exact "p" <|> exact "setup")
        commit
        si <- setupItem
        pure (Setup si)
    <|> do
        symbol ":"
        (exact "h" <|> exact "help")
        commit
        n <- optional idLower
        pure (Help n)
    <|> do
        symbol ":"
        (exact "q" <|> exact "quit")
        commit
        pure Quit
    <|> do
        symbol ":"
        (exact "e" <|> exact "eval")
        commit
        evalTerm <- optional (parseEvalTerm)
        pure (Eval evalTerm)
    <|> do
        commit
        evalTerm <- parseEvalTerm
        pure (Eval (Just evalTerm))

||| A REPL line. `:l`/`:load` and `:p endpoint` take the rest of the line verbatim: a path is not
||| a token sequence (the lexer renders `001` as `1`). A bare `:l` still goes
||| through `command` and reports the missing argument.
export
replLine : String -> Either ParseError ReplCommand
replLine inp =
  let (cmd, rest) = break isSpace (ltrim inp)
      arg = trim rest
      -- the endpoint's program is a path too: `:p endpoint=PATH`, or with a blank
      (item, value) = break (\c => c == '=' || isSpace c) arg
      path = trim (pack (dropWhile (== '=') (unpack (ltrim value))))
  in if elem cmd [":l", ":load"] && not (null arg)
       then Right (Load arg)
       else if elem cmd [":p", ":setup"] && item == "endpoint" && not (null path)
         then Right (Setup (Endpoint (Just path)))
         else map snd (runParser inp "<input>" command)
