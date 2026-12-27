# Massimult

Massimult compiles LambdaM, a typed functional language, to LambdaBase, an untyped core
language with explicit sums, products and cases.

This repository holds

- the LambdaM front end: parser, type checker, source transforms (`src/LambdaMachine`);
- the translation to LambdaBase (`src/LambdaMachine/Compile`, `src/Massimult/Pipeline.idr`)
  and the LambdaBase language itself: its terms, its text format `.lbs`, its loader
  (`src/LambdaBase`);
- a reference evaluator for LambdaBase (the engine `Lambda`);
- the client `LambdaMachine` (`client`);
- the language server (`lsp`);
- the standard library (`LambdaM/StdLib`) and examples (`LambdaM/Alg`, `LambdaM/Suite`);
- a backend for Idris 2 that writes LambdaBase (`idris_backend`).

## Build

The build needs [pack](https://github.com/stefan-hoeck/idris2-pack), which builds the Idris 2
compiler that `pack.toml` pins (pack itself needs git, Chez Scheme and the headers of GMP), a
C compiler, GNU make and the headers of GNU readline. The first build takes long, since the
compiler and the libraries are built before the client.

    pack --no-prompt build lambdamachine.ipkg     # build/exec/LambdaMachine
    pack --no-prompt build massimult-lsp.ipkg     # build/exec/massimult-lsp

[The client manual](https://symbolian.github.io/Massimult/client-manual.html#s1), section 1,
has the rest: what each part needs, the three packages, and how the client comes onto the
search path.

## Use

    build/exec/LambdaMachine -l . File.lm                 # the interactive mode with File.lm loaded; :h lists the commands
    build/exec/LambdaMachine -l . -t File.lm              # the value of main, on engine Lambda
    build/exec/LambdaMachine -l . --emitLB out File.lm    # out/<module>.lbs
    build/exec/LambdaMachine -l . -t -n Matrima File.lm   # the value of main, on engine Matrima at an endpoint

`-l` names the directory that holds `LambdaM/StdLib`; without it `$MASSIMULT_PATH` is
taken, else the current directory. Either may name several directories, with `:` between
(`;` on Windows): an import is looked for in each, in that order. The language server
looks in its workspace first, then in the directories of `$MASSIMULT_PATH`.

Engine Lambda is the reference evaluator inside this program. Engine Matrima is an endpoint: a
program that takes a job (the options and the program as LambdaBase text) and gives a result
(the value as a LambdaBase term and the figures of the run). It is found by `--endpoint`, else by
`$MATRIMA_ENDPOINT`, else as `$MATRIMA_HOME/bin/matrima-job`, else as `matrima-job` on the search
path. A name that begins with `https://` is a service: the job goes there over HTTPS (the program
`curl`), with the token of the file `$MATRIMA_TOKEN` names, else of `~/.config/matrima/token`
(`docs/client-manual`, section 5). This client is
also the reference endpoint, on engine Lambda: `LambdaMachine run --job DIR --result DIR`
(`tests/endpoint` shows a job and its result; `docs/specs/endpoint-protocol-spec` is the
contract between a client and an endpoint).
A program on engine Matrima reads its standard input in the endpoint's process: at a terminal and
with `-t File.lm < input` that is the input given; with commands piped into the interactive mode
it is not, since those commands and the program's input would share one pipe.

## Examples

`LambdaM/Alg/` and `LambdaM/Suite/` hold LambdaM programs to read and to run: sieves, sorts,
shortest paths, sums over the number types. The first line of each says what it shows, the
second what runs it; <https://symbolian.github.io/Massimult/examples.html> lists them.

    build/exec/LambdaMachine -l . -t LambdaM/Suite/Sieve1000.lm

## Documents

To read them: <https://symbolian.github.io/Massimult/>, each as a web page and as PDF, built
from this branch.

- [the client manual](https://symbolian.github.io/Massimult/client-manual.html)
  (`docs/client-manual.typ`): building, the options, the interactive mode, the two engines,
  a service;
- the two languages: [LambdaM](https://symbolian.github.io/Massimult/lambdam-language-manual.html)
  (`docs/lambdam-language-manual.typ`) and
  [LambdaBase](https://symbolian.github.io/Massimult/lambdabase-language-manual.html)
  (`docs/lambdabase-language-manual.typ`);
- their rules: [type checking](https://symbolian.github.io/Massimult/typechecking-spec.html)
  (`docs/specs/typechecking-spec.typ`) and
  [what the primitives yield](https://symbolian.github.io/Massimult/primitive-semantics-spec.html)
  (`docs/specs/primitive-semantics-spec.typ`);
- [the endpoint protocol](https://symbolian.github.io/Massimult/endpoint-protocol-spec.html)
  (`docs/specs/endpoint-protocol-spec.typ`): the job a client hands to an endpoint, its
  result, the routes of a service;
- [the way from Idris 2](docs/Idris2-to-LambdaBase.md), and
  [the design of the `.lbs` loader](https://symbolian.github.io/Massimult/lambdabase-toolchain-concept.html)
  (`docs/lambdabase-toolchain-concept.typ`).

    sh docs/build.sh        # build/docs/*.pdf; needs typst
    sh docs/site.sh         # build/site/: the web page; needs typst and perl

## Tests

    cd tests
    pack --no-prompt build tests.ipkg
    build/exec/runtests $(pwd)/../build/exec/LambdaMachine

Licence: Apache-2.0, see `LICENSE`. The authors: `AUTHORS`.
