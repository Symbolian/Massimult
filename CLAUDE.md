# CLAUDE.md

Guidance for work in this repository: the Massimult compiler from LambdaM to LambdaBase, its
client and its language server.

## Build and test

Everything is built with [pack](https://github.com/stefan-hoeck/idris2-pack); `pack.toml` pins
the Idris 2 compiler and the libraries. Always pass `--no-prompt`.

    pack --no-prompt typecheck massimult.ipkg        # the library (src/)
    pack --no-prompt build lambdamachine.ipkg        # build/exec/LambdaMachine (client/)
    pack --no-prompt build massimult-lsp.ipkg        # build/exec/massimult-lsp (lsp/)

    cd tests && pack --no-prompt build tests.ipkg
    build/exec/runtests $(pwd)/../build/exec/LambdaMachine                  # all cases
    build/exec/runtests $(pwd)/../build/exec/LambdaMachine --only NAME      # the cases whose name holds NAME

    sh docs/build.sh                                 # build/docs/*.pdf, with typst
    sh docs/site.sh                                  # build/site/: the documents' web page (HTML and PDF)

A test case is a directory under `tests/`: `run` is its script (`$1` is the client),
`expected` is what the script must print on standard output. A new case is entered in
`tests/Main.idr`. To take a changed output as the new golden, copy the case's `output` over
its `expected` after reading the difference.

## Layout

- `src/LambdaMachine/`: the LambdaM front end. Lexer and parser, the source transforms
  (`Transform/`), the checks and the type checker (`Check.idr`, `CheckWorld.idr`,
  `InferTypes.idr`), the loader with imports (`LoadFile.idr`), the lowering to LambdaBase
  (`Compile/`).
- `src/LambdaBase/`: the LambdaBase language. Terms and primitives (`Prim.idr`), the text format
  `.lbs` (`SExp.idr`), its loader (`LoadFile.idr`), the reference evaluator, engine `Lambda`
  (`NormByEval.idr`).
- `src/Massimult/`: `Pipeline.idr`, the steps from a loaded file to a value; `Job.idr` and
  `Endpoint.idr`, the job an endpoint takes and the result it gives; `Cloud.idr`, the way to an
  endpoint that is a service (HTTPS through the program `curl`, a token from a file); `Hints.idr`, the lines
  a program carries for an endpoint.
- `src/Lib/`: what the others share (paths, the state monad, UTF-8 input, pipes).
- `client/`: the client `LambdaMachine`. Its command line (`Main.idr`), the interactive mode
  (`LambdaMachine/Repl*.idr`, `Help.idr`, `Complete.idr`), the reference endpoint
  (`LambdaMachine/ServeJob.idr`).
- `lsp/`: the language server for LambdaM.
- `LambdaM/StdLib/`: the standard library, LambdaM code. `LambdaM/Alg/` and `LambdaM/Suite/`:
  the examples. Each begins with two lines, `-- Example: WHAT IT SHOWS` and `-- Engine: Lambda`
  (or `Lambda, long`, or `Matrima (WHY)`; a module without main: `-- Module: ...`); the case
  `tests/examples` checks them and runs the ones for engine `Lambda`, `docs/site.sh` makes the
  examples' page from them.
- `idris_backend/`: a code generator for Idris 2 that writes LambdaBase, a program of its own.
- `native/libs/`: the C parts the client links (`readline`, `ipc`).
- `tools/`: what a build calls (`build-id.sh`, the build a program names as its own).
- `docs/`: the manuals and the specifications (Typst; `docs/Idris2-to-LambdaBase.md`).

`massimult.ipkg` lists every module under `src/`; CI compares the list with the files, so a new
module is entered there.

## The two engines

Engine `Lambda` is the reference evaluator in this repository. Engine `Matrima` is not here:
the client reaches it through an endpoint, a program called as
`PROGRAM run --job DIR --result DIR` (`docs/specs/endpoint-protocol-spec`). The client itself
is the reference endpoint, on engine `Lambda`; `tests/endpoint` runs jobs against it. A change
to the job's form changes `Massimult.Job`, that specification and the test together.

A job has a level (`protocolVersion`; the specification, section 9): one number for all a
client and an endpoint take from each other, the operations of LambdaBase included. An
endpoint takes the levels from its oldest to its own. The case `tests/job_level` fails when
one of the files of the job changes: raise the level, with its line in the specification, when
an endpoint of the level before could misread a job or cannot do what a job now asks for;
then record with `sh tests/job_level/lock.sh --record`. A program's build (`--version`,
`tools/build-id.sh`) is shown and never compared.

## Documents

The documents are the single source of what they say; code and comments cite them by section.
A change to the language changes its manual in the same commit: `docs/lambdam-language-manual`
(LambdaM), `docs/lambdabase-language-manual` (LambdaBase), `docs/specs/typechecking-spec` (the
static semantics), `docs/specs/primitive-semantics-spec` (what each primitive yields; engine
`Lambda` is checked against it by the `roundtrip_prim_*` cases). The client manual is for the
user of the client; what a client and an endpoint exchange is
`docs/specs/endpoint-protocol-spec`.

## Conventions

- Comments are short and say what the code cannot: a reason, a rule, a reference.
- Error messages name what was found and what was expected; a golden holds them, so a changed
  message changes a test.
- Values must not depend on the engine: where engine `Lambda` runs an operation, its result is
  the specification's to the bit.
