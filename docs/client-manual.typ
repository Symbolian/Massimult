#set document(
  title: "Massimult Client Manual",
  author: "Massimult",
)

#set page(
  paper: "a4",
  margin: (x: 2.4cm, y: 2.4cm),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8pt, fill: luma(110))
      Massimult Client Manual
      #h(1fr) Version 1.0
      #v(-6pt)
      #line(length: 100%, stroke: 0.4pt + luma(200))
    ]
  },
)

#set text(font: ("New Computer Modern", "DejaVu Serif"), size: 10pt, lang: "en")
#set par(justify: true, leading: 0.62em)

#show raw: set text(font: "DejaVu Sans Mono", size: 8.6pt)

// Table cells hold long unbreakable identifiers; justifying them opens rivers.
#show table: set par(justify: false)

#show heading.where(level: 1): it => {
  v(1.1em)
  set text(size: 13pt, weight: "bold")
  it
  v(0.35em)
}
#show heading.where(level: 2): it => {
  v(0.75em)
  set text(size: 10.5pt, weight: "bold")
  it
  v(0.2em)
}
#show heading.where(level: 3): it => {
  v(0.5em)
  set text(size: 10pt, weight: "bold", style: "italic")
  it
  v(0.15em)
}

// Grammars, transcripts and examples: monospace, tinted, alignment preserved.
#let rules(body) = block(
  width: 100%,
  fill: luma(248),
  stroke: (left: 2pt + luma(190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  body,
)

// A consequence a reader must not overlook.
#let note(body) = block(
  width: 100%,
  fill: rgb(240, 245, 252),
  stroke: (left: 2.5pt + rgb(70, 120, 190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  [#text(weight: "bold", size: 8.5pt, fill: rgb(40, 80, 140))[NOTE] \ #body],
)

// The normative statement of a contract or a guarantee.
#let statement(body) = block(
  width: 100%,
  fill: luma(247),
  stroke: (left: 2.5pt + rgb(70, 120, 190)),
  inset: (x: 11pt, y: 9pt),
  radius: 2pt,
  breakable: false,
  [#set par(justify: true); #body],
)

// ─────────────────────────────────────────────────────────────────────────────

// The title block. The web page (docs/site.sh builds it with --input web=1) has no page to
// centre it on: there the same facts are a heading and a table.
#let web = sys.inputs.at("web", default: "") != ""
#let doc-title = [Massimult Client Manual]
#let doc-subtitle = [building the client, running programs, the endpoint and its jobs]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-12-27]),
  ([Status], [Reference — the implementation is the authority]),
)
#if web {
  title(doc-title)
  emph(doc-subtitle)
  table(columns: 2, ..doc-facts.flatten())
} else {
  align(center)[
    #v(1.2cm)
    #text(size: 19pt, weight: "bold", doc-title)
    #v(0.25em)
    #text(size: 12pt, style: "italic", fill: luma(80), doc-subtitle)
    #v(1.0em)
    #block(
      width: 66%,
      stroke: (top: 0.5pt + luma(180), bottom: 0.5pt + luma(180)),
      inset: (y: 7pt),
    )[
      #set text(size: 9.5pt)
      #grid(
        columns: (auto, 1fr),
        column-gutter: 10pt,
        row-gutter: 3pt,
        align: (right, left),
        ..doc-facts.map(((k, v)) => (text(fill: luma(100), k), v)).flatten(),
      )
    ]
    #v(0.9cm)
  ]
}

This manual is for the user of the client `LambdaMachine`: how to build it,
how to run a program with it, what its two engines are, and what travels
between the client and an endpoint. The languages have their own reports:
`docs/lambdam-language-manual` (LambdaM), `docs/lambdabase-language-manual`
(LambdaBase), `docs/specs/typechecking-spec` and
`docs/specs/primitive-semantics-spec` (the rules); the way from Idris 2 is
`docs/Idris2-to-LambdaBase.md`.

= 1. Building

== 1.1 What is needed

- #link("https://github.com/stefan-hoeck/idris2-pack")[pack], the package
  manager of Idris 2. Its `INSTALL.md` says how it is installed; it needs
  `git`, `bash`, Chez Scheme and the headers of GMP. An Idris 2 compiler need
  not be there: pack builds the one that `pack.toml` pins, and the libraries
  named there, when it is first called in this directory;
- a C compiler and GNU make;
- the headers of GNU readline, for the interactive mode.

Three more are needed for a part only:

- `curl`, where the endpoint is a service (section 6);
- `jq`, for the tests (section 7);
- `typst` and `perl`, for the documents (`sh docs/build.sh`,
  `sh docs/site.sh`).

On Debian and Ubuntu the packages are named `git`, `build-essential`,
`chezscheme`, `libgmp-dev`, `libreadline-dev`, `curl` and `jq`. Continuous
integration builds and tests on Ubuntu 24.04 with Chez Scheme 9.5.4; version
10.3 is in use as well.

== 1.2 The programs

#rules[
```
pack --no-prompt build lambdamachine.ipkg     # build/exec/LambdaMachine
pack --no-prompt build massimult-lsp.ipkg     # build/exec/massimult-lsp
```
]

`LambdaMachine` is the client, `massimult-lsp` the language server for
LambdaM (section 8). The backend for Idris 2 is a program of its own under
`idris_backend/`; `docs/Idris2-to-LambdaBase.md`, section 7, builds it.

The first build takes long: pack builds the compiler and the libraries
before the client. In continuous integration, installing pack and the first
build take about twenty minutes together; a later build takes what has
changed. `--no-prompt` lets pack run the client's own build step, the `make`
of its two C parts under `native/libs/`, without asking.

There are three packages, each a file in this directory and a name in
`pack.toml`:

#table(
  columns: (auto, auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [file], [name], [what it holds],
  [`massimult.ipkg`], [`massimult`], [the library, `src/`: the front end, LambdaBase, the reference evaluator],
  [`lambdamachine.ipkg`], [`lambdamachine`], [the client, `client/`],
  [`massimult-lsp.ipkg`], [`massimult-lsp`], [the language server, `lsp/`],
)

`pack build` and `pack typecheck` take the file; the commands of pack that
install take the name, and are not the way to the client (1.4). The library
has no program;
`pack --no-prompt typecheck massimult.ipkg` checks it alone.

A build leaves the starter `build/exec/LambdaMachine` and beside it the
directory `build/exec/LambdaMachine_app`, with the program and its C parts:
the two belong together. The program runs under Chez Scheme and names it by
the path it had at the build, so a machine that only runs the client needs
Chez Scheme at the same place; to build there is the surer way.

A first run shows that the client works; this one prints the primes up to
1000 (section 2 has the options):

#rules[
```
build/exec/LambdaMachine -l . -t LambdaM/Suite/Sieve1000.lm
```
]

== 1.3 The library path

A program imports modules of the standard library, `LambdaM/StdLib`. `-l DIR`
names the directory that holds `LambdaM/StdLib`; without it `$MASSIMULT_PATH`
is taken, else the current directory. Either may name several directories,
with `:` between (`;` on Windows): an import is looked for in each, in that
order, after the directory of the file that imports it. The LambdaM manual,
section 4, has the rules in full; a `.lbs` file's imports are looked for under
`LambdaB/` of the same directories.

== 1.4 The client on the search path

This manual writes `LambdaMachine` for the client; after a build that is
`build/exec/LambdaMachine`. The starter finds its program beside itself, also
through a link, so a link in a directory of the search path is enough. The
directory of pack's own programs, `~/.local/bin`, is one:

#rules[
```
ln -s "$(pwd)/build/exec/LambdaMachine" ~/.local/bin/LambdaMachine
export MASSIMULT_PATH="$(pwd)"       # the library path (1.3)
```
]

With both, `LambdaMachine -t File.lm` runs in any directory, and a new build
is in use at once. The second line belongs in the shell's profile, with the
directory written out. The language server is linked the same way.

#note[
`pack --no-prompt install-app lambdamachine` is no way to the same end. It
builds the client and writes a starter of its own to `~/.local/bin`, which
asks pack for the program's place at each call. For this package, which
`pack.toml` gives as a directory, pack (as of March 2026) names a new place at
every call, so that starter never finds the program: it says that the package
is not built or not installed, in this directory as in any other.
]

= 2. Running a program

#rules[
```
LambdaMachine -l . File.lm                 # the interactive mode, File.lm loaded
LambdaMachine -l . -t File.lm              # the value of main, on engine Lambda
LambdaMachine -l . -t -n Matrima File.lm   # the value of main, at an endpoint
LambdaMachine -l . --emitLB out File.lm    # out/<module>.lbs
```
]

A file is LambdaM source (`.lm`) or LambdaBase text (`.lbs`); both load the
same way. With `-t` the client evaluates `main`, prints its value and ends:
with status 0 when there is a value, with status 1 when the file does not
load, the program is refused or the evaluation ends with an error. Without
`-t` it starts the interactive mode (section 3). `--emitLB DIR` alone writes
the program and ends.

What a program writes with `putStr` appears on the client's standard output
as it runs, and what it reads comes from the client's standard input, on both
engines. The value of `main` is printed after that, with the types of the
program: a LambdaBase source has none, so its value is printed as a
LambdaBase term with the constructors' names.

== 2.1 Options

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [option], [meaning],
  [`-t`, `--test`], [evaluate `main`, print its value and end],
  [`-l DIRS`, `--RootPath DIRS`], [the library path (1.3)],
  [`-n ENGINE`, `--engine ENGINE`], [`Lambda`, the default, or `Matrima` (section 4)],
  [`--endpoint NAME`], [the endpoint: a program, or the `https` address of a service (4.2)],
  [`--threads N`], [workers at the endpoint; 0 leaves the number to it],
  [`--profile NAME`], [one of the endpoint's profiles],
  [`--hint TEXT`], [a line for the endpoint, beside those the program's files carry (the LambdaBase manual, section 12); may be given several times. What a line says is the endpoint's own matter.],
  [`--limit KEY=N`], [what a run at the endpoint may take at most: `core-seconds`, `wall-seconds`, `memory-kib`, `cells`, `output-bytes` or `value-bytes`; may be given several times],
  [`--emitLB DIR`], [write the program as LambdaBase, `DIR/<module>.lbs`: a `.lm` file as its front end leaves it, a `.lbs` file as loaded],
  [`--keepModule MODULE`], [load this module beside the program and keep all its functions, whether `main` reaches them or not; may be given several times],
  [`--letTuples`], [a `let` of several bindings becomes one tuple],
  [`--stdlibDigest`], [print the digest of the standard library under the library path and end],
  [`--debug N`], [a sum: 1 reports the counts of a run, 4 traces],
  [`-v`, `--version`; `-h`, `--help`], [the version; the list of the options],
)

= 3. The interactive mode

Without `-t` the client reads commands. A line that is no command is an
expression: it is evaluated in the scope of the loaded file and its value
printed. Tab completes the commands, their arguments and the file names after
`:l`; the last hundred lines are kept in `~/.lm_history`.

#table(
  columns: (auto, auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [short], [long], [what it does],
  [`:l FILE`], [`:load`], [load a file],
  [`:r`], [`:reload`], [load the current file again],
  [`:e [EXPR]`], [`:eval`], [evaluate `main` of the file, or an expression],
  [`:ty EXPR`], [`:type`], [the type of an expression],
  [`:n [ENGINE]`], [`:engine`], [show the engine, or switch to one; the file is loaded again],
  [`:c`], [`:compile`], [compile without evaluating],
  [`:d ITEM`], [`:display`], [show a representation: `t` the type environment, `o` the LambdaBase program as lowered, `p` the transformed program, `b` the LambdaBase program, `br` the term that came back, `r` the result],
  [`:p ITEM[=N]`], [`:setup`], [show or set a parameter: `debug`, `threads`, `cells` (the most cells a run at the endpoint may take), `profile`, `endpoint`],
  [`:u STAGE`], [`:debug`], [run one stage of the way to LambdaBase or back and show what it gives; `:h u` lists the stages, `:u eval` is the evaluation with its report],
  [`:h [TOPIC]`], [`:help`], [the commands; `:h d`, `:h p`, `:h u`, `:h n` the pages of those four],
  [`:q`], [`:quit`], [end],
)

After an evaluation on engine `Matrima` the report names the figures of the
run: the rewrites, the transport steps and the workers.

#note[
With commands piped into the interactive mode, a program on engine `Matrima`
cannot read its own input from that pipe: the commands and the program's
input would share it. At a terminal, and with `-t File.lm < input`, the
program reads what is given.
]

= 4. Engines

== 4.1 Lambda

Engine `Lambda` is the reference evaluator of LambdaBase inside the client.
It needs nothing else, and it defines what a program's value is: the other
engine agrees with it to the bit wherever both run an operation.

It runs the pure operations, files, standard input and output, sockets and
the clock. It does not run the stores, the regions and the processes
(`Data.IOArray`, `Data.IORef`, `Control.ST`, `Control.Process`): a program
that reaches one is refused before it starts. It has no rule for the tuple
operations of `Data.Array` either: such a program ends with an error where it
applies one. And it evaluates an argument before the call, so the infinite
structures of `Data.Stream` are not for it. It is an evaluator to check
values with, not one to measure.

#table(
  columns: (1.5fr, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [library module], [runs on],
  [`Data.Array`, and the tuple operations `tupleGet`, `tupleSet`, … themselves], [`Matrima`],
  [`Data.IOArray`, `Data.IORef`], [`Matrima`],
  [`Control.ST`, `Data.STArray`, `Data.STRef`], [`Matrima`],
  [`Control.Process`, `Control.Process.Pool`, `Control.Process.Sync`], [`Matrima`],
  [`Data.Stream`], [`Matrima`; on `Lambda` a `Delay` is computed at once, so an infinite stream is never finished],
  [every other module: the data types, the numbers, `Data.String`, `Data.SortedMap`, `Control.Error`, `Control.PrimIO`, `Control.Socket`, `Control.Clock`], [both],
)

== 4.2 Matrima

Engine `Matrima` is the parallel machine. The client does not contain it: it
reaches it through an _endpoint_, which takes a job (the options and
the program as LambdaBase text) and gives back a result (the value as a
LambdaBase term and the figures of the run). An endpoint is a program of the
same machine or a service (section 6): a name that begins with `https://` is
a service, any other a program. The endpoint is

+ what `--endpoint` names (in the interactive mode `:p endpoint=NAME`),
+ else what `$MATRIMA_ENDPOINT` names,
+ else the program `$MATRIMA_HOME/bin/matrima-job`,
+ else the program `matrima-job` on the search path.

`--threads`, `--profile`, `--hint` and `--limit` go to the endpoint with the
job. What it applied of the limits comes back with the result.

Four things can come back in place of a value:

- _The endpoint refused the job_: it does not speak the client's protocol,
  has no profile of that name, or does not take the program. The message
  names the reason.
- _The evaluation ended with an error_ of the program: the error's name
  (`docs/specs/primitive-semantics-spec`, the appendix) and, where the text
  is the program's own, its text. An error the endpoint has no text for
  comes with an incident number to quote.
- _The endpoint ended the run_: a limit was reached (`quota`, `time`,
  `memory`, `output`) or the run was cancelled.
- _The endpoint needs modules whole_: it names them, the client loads the
  program again with these modules kept (as `--keepModule` does) and sends it
  once more. The user sees only the value.

When the endpoint cannot be started the client says so and ends with
status 1.

== 4.3 What runs without an endpoint

Everything but engine `Matrima`: loading and type checking, the interactive
mode, evaluation on engine `Lambda`, `--emitLB`, the language server and the
Idris 2 backend. A service needs an account; an endpoint of one's own machine
needs its program. The client is also an endpoint itself, on engine `Lambda`
(5.6), so the way a job travels can be tried without any other program.

The examples under `LambdaM/Alg` and `LambdaM/Suite` say in their second line
what runs them: `Engine: Lambda` is a program this client runs alone,
`Engine: Matrima` one whose run needs an endpoint.

= 5. The job

This section is the contract between a client and an endpoint, for the
writer of either. `src/Massimult/Job.idr` reads and writes the files,
`src/Massimult/Endpoint.idr` calls a local endpoint, and `tests/endpoint`
shows a job and its results.

== 5.1 The call

#rules[
```
PROGRAM run --job DIR --result DIR
```
]

The endpoint reads the job from the one directory and writes the result into
the other; both exist when it is called. It ends with status 0 when it has
written a result, whatever the result says. Its standard streams are the
client's: what the program of the job prints appears as it runs, and what it
reads is the client's input.

#rules[
```
job directory      options.json   the options
                   program.lbs    the program
result directory   result.json    the status, the figures
                   value.lbs      the value, when the status is ok
```
]

Program and value travel as LambdaBase text, never inside JSON.

== 5.2 options.json

#rules[
```
{
  "protocol": 1,
  "client": "0.4.0",
  "stdlib": "9f0c…",
  "threads": 0,
  "profile": "",
  "hints": [],
  "roots": ["Data.Bool"],
  "limits": {"wall-seconds": 60, "cells": 100000000}
}
```
]

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [key], [meaning],
  [`protocol`], [the version of this form, 1. An endpoint refuses another one.],
  [`client`], [the client's version, a text],
  [`stdlib`], [the digest of the client's standard library (`--stdlibDigest` prints it), or `""`. An endpoint that holds library code of its own uses it only for a client with the same library.],
  [`threads`], [workers; 0 leaves the number to the endpoint],
  [`profile`], [one of the endpoint's profiles by name; `""` is its default],
  [`hints`], [the lines for the endpoint that the program's files carry (the LambdaBase manual, section 12), each as its text alone; those of the source first, then those of `--hint`. What they say is the endpoint's own matter.],
  [`roots`], [the modules the program holds whole (`--keepModule`, or what the endpoint asked for)],
  [`limits`], [what the run may take at most, each key optional: `core-seconds`, `wall-seconds`, `memory-kib`, `cells`, `output-bytes`, `value-bytes`. A key that is left out leaves that limit to the endpoint.],
)

The form is closed: an endpoint refuses a key it does not know, and a number
that is not whole where a count stands.

== 5.3 program.lbs

One LambdaBase module in format 2 (`docs/lambdabase-language-manual`, section
13) with a `(main NAME)` header and no imports: the program is whole, the
functions of the standard library that it reaches included, and those of the
modules named in `roots`. It carries no lines for the endpoint; they are in the options.

== 5.4 result.json

#rules[
```
{
  "status": "ok",
  "figures": {"reduction-ms": 0.41, "wall-ms": 12.7, "core-seconds": 0,
              "rewrites": 94, "transport": 0, "threads": 1, "memory-kib": 0},
  "limits": {}
}
```
]

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [key], [meaning],
  [`status`], [`ok`: a value came back, in `value.lbs`. `error`: the evaluation ended with an error of the program. `killed`: the endpoint ended the run. `needs-modules`: the program has to come again with the modules of `needs` whole. `refused`: the endpoint did not take the job.],
  [`error`], [with `error` and `refused`: `name`, the name of the evaluation error or a code of the endpoint (`protocol`, `profile`, `job`, …); `text`, optional, the program's own text or the reason of a refusal; `incident`, optional, a number under which the endpoint kept the details],
  [`killed`], [with `killed`: `quota`, `time`, `memory`, `output` or `cancelled`],
  [`needs`], [with `needs-modules`: the modules, by name],
  [`figures`], [of a job that ran: `reduction-ms`, the time of the reduction alone; `wall-ms`, the time of the whole job at the endpoint; `core-seconds`; `rewrites` and `transport`, the steps of the evaluation; `threads`, the workers; `memory-kib`],
  [`limits`], [the limits that applied, with the keys of the options],
)

This form is closed too: a client refuses a key or a status it does not
know.

== 5.5 value.lbs

One LambdaBase term, the normal form of `main`, in the term syntax of the
program. The client reads it back with the types of the program, which never
left it. Three forms occur in a value only
(`docs/lambdabase-language-manual`, section 13.4): `(double-bits HEX)` for a
double that has no numeral, `(handle KIND N)` for a file, a socket or a store
that the value still holds, and `(hole <function>)` where the value is a
function.

== 5.6 The reference endpoint

The client is an endpoint on engine `Lambda`:

#rules[
```
LambdaMachine run --job DIR --result DIR
LambdaMachine -t -n Matrima --endpoint build/exec/LambdaMachine File.lm
```
]

It has its default profile only and applies no limits; of the figures it
knows the rewrites and the times. An error of the program ends its run
without a name, since engine `Lambda` ends with a message. It is there to
check a client and to show the form; `tests/endpoint` runs a job by hand, the
three refusals, and the answers of an endpoint that asks for modules, ends a
run and names an error.

= 6. A service

A service is an endpoint behind an address: it takes the same job over HTTPS,
runs it when its turn in the service's one queue has come, and charges the
CPU time of the run to an account.

#rules[
```
LambdaMachine -l . -t -n Matrima --endpoint https://HOST/v1 File.lm
MATRIMA_ENDPOINT=https://HOST/v1 LambdaMachine -l . -n Matrima File.lm
```
]

== 6.1 The token

An account has a _token_, 64 hex digits, which the service's operator hands
out; whoever holds it spends the account's quota. The client reads it from the
file `$MATRIMA_TOKEN` names, else from `~/.config/matrima/token`. The file
must be readable by its owner alone (`chmod 600`); the client refuses another
one. The token never stands on a command line: the client passes it to its
transport in a file of the job's own directory, which it removes with the job.

The transport is the program `curl`, which must be installed. The client holds
it to `https`; which certificates it trusts is curl's own matter
(`CURL_CA_BUNDLE` names another bundle).

== 6.2 What a job at a service may do

A job at a service runs a stranger's program beside other accounts' jobs, so
it has less than at an endpoint of one's own machine:

- _No file, no socket, no sleep._ A program that holds one of these operations
  is refused before it runs (`prim_openFileIn: a job of this service has no
  files, no sockets and no sleep`). Standard output and the clock stay.
- _Standard input comes with the job._ With `-t File.lm` the client sends its
  standard input along, read to its end before the job leaves, unless it is a
  terminal; a job has no other input. In the interactive mode a job gets none.
- _Limits._ `GET /capabilities` names the largest limits a job can ask for
  (`--limit`, `--threads`) and what a job gets where it asks for nothing. At
  its limit a run ends: the result has the status `killed` with the cause
  (`quota`, `time`, `memory`, `output`, `cancelled`), and the output so far
  stays.
- _One job an account._ While an account has a job that is not done, a second
  one is refused.

== 6.3 What a job costs

A job is charged the CPU time of its whole run in core-seconds: reading the
program, compiling it, the reduction on all its workers, reading the value
back. Waiting in the queue costs nothing. Every end charges, a refusal by the
runner and a kill included. The result's figure `core-seconds` is what was
charged; `GET /account` shows the quota and what is used.

== 6.4 The routes

All under the service's address, each with the header `Authorization: Bearer
TOKEN`. A job that is not the caller's does not exist for him.

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [route], [answer],
  [`GET /capabilities`], [`protocols`, `profiles`, `largest` (the largest limits and workers), `defaults`, `max-program-bytes`, `max-stdin-bytes`],
  [`POST /jobs`], [a multipart form with the parts `options` and `program` (5.2, 5.3) and, if the job has input, `stdin`. 202 with `{"id": ..., "position": ...}`; 400 not a job; 401 no account for the token; 402 the quota is used up; 411 no length; 413 too large; 429 the account has a job that is not done],
  [`GET /jobs/ID?wait=S`], [`state` (`queued`, `running`, `done`), `position` (the jobs before this one), `core-seconds`, and `result` (5.4) when the job is done. With `wait` the answer comes when the job is done, or after S seconds (60 at most)],
  [`GET /jobs/ID/output?from=N`], [the bytes the program wrote to its standard output, from byte N],
  [`GET /jobs/ID/value`], [the value's term (5.5), of a job with the status `ok`],
  [`DELETE /jobs/ID`], [ends the job; the time used is charged],
  [`GET /account`], [`name`, `quota-core-seconds`, `used-core-seconds`, `job-core-seconds` (the most one job may take)],
)

An id is 32 hex digits; the client checks the form before it puts one into an
address. The client's own way through the routes: it posts the job, asks for
its state with `wait=30` until it is done, after each answer fetches the
output since the last byte and writes it to its standard output, and at the
end reads the result and, if there is one, the value.

= 7. Tests

#rules[
```
cd tests
pack --no-prompt build tests.ipkg
build/exec/runtests $(pwd)/../build/exec/LambdaMachine
build/exec/runtests $(pwd)/../build/exec/LambdaMachine --only roundtrip_io
```
]

Each directory under `tests/` is a case: `run` is its script, `expected` what
it must print. `--only` takes a part of a case's name.

= 8. The language server

`massimult-lsp` is a language server for LambdaM over standard input and
output (its sources are in `lsp/`). It gives diagnostics, hover (the type at
a position) and semantic tokens. It keeps every open document's text and
analyses it unsaved, an open import included; the editor sends the whole text
on each change. Imports are looked for in the workspace first, then in the
directories of `$MASSIMULT_PATH`.

Positions are counted in UTF-16 units, the protocol's default. An editor that
counts code points sets
`MASSIMULT_LSP_SEMANTIC_TOKEN_OFFSET_ENCODING=codepoint` in the server's
environment. `tests/lsp_protocol` runs a session against the server.
