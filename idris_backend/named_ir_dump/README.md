# NamedCExp / NamedDef inspection tool

This external Idris 2 backend compiles an Idris program to the compiler's
erased **Cases** representation and prints its `NamedCExp` entry expression and
the transitive closure of `NamedDef` definitions referenced from it. This
reachability phase follows function references, constructed values, and
constructor case alternatives, removing compiler support definitions that the
program does not use. The output is an indented constructor tree, so nodes such
as `NmApp`, `NmConCase`, `MkNConAlt`, and `MkNmFun` remain visible instead of
being converted to another target language.

Reachability is static. Every alternative of a reachable case expression is
retained because the selected alternative can depend on a runtime value.
Select `--cg named-ir-all` to retain the original, unfiltered `namedDefs` list
provided by Idris.

Select `--cg named-ir-generated` to run reachability and replace the reachable
`MkNmCon` definition records with indexed synthetic declarations named
`_generated_name_0`, `_generated_name_1`, and so on. Constructor ownership is
read from the Idris context before rendering. At the Cases stage, `MkNmCon`
retains no field types, so this phase emits the constructor names only.
The complete phase and its codegen hooks live in `src/GeneratedData.idr`.

Select `--cg named-ir-functions` for the fourth phase. It preserves the fully
qualified Idris names of reachable `MkNmFun` definitions and renders their
function equations, references, and case expressions. This phase and its
codegen hooks live in `src/GeneratedFunctions.idr`.

To produce all four stages for the example from the Massimult root:

```sh
# Original compiler output, including unreachable support definitions.
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir-all \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/dump \
  idris_backend/examples/OnePlusOne.idr -o OnePlusOne.dump1

# Same IR after the static reachability phase.
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/dump \
  idris_backend/examples/OnePlusOne.idr -o OnePlusOne.dump2

# Reachable IR with MkNmCon definitions combined into a data declaration.
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir-generated \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/dump \
  idris_backend/examples/OnePlusOne.idr -o OnePlusOne.dump3

# Generated data and function definitions.
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir-functions \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/dump \
  idris_backend/examples/OnePlusOne.idr -o OnePlusOne.dump4
```

The tool itself is entirely Idris. Chez is used only to build the tool's
executable; inspected programs are lowered only to Idris's Cases IR.

## Build

Use the same pinned Idris compiler as Massimult:

```sh
cd idris_backend/named_ir_dump
idris2 --build named-ir-dump.ipkg
cd ../..
```

The compiler API was tested with Idris 2 revision
`0e9b01d0400593fa99b320c56f6e77406a4eb968` (`0.8.0-0e9b01d04`).

## Write the IR to a file

From the Massimult root:

```sh
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/named_ir_dump/build/dumps \
  idris_backend/examples/OnePlusOne.idr -o OnePlusOne.named-ir
```

Then inspect it with:

```sh
less idris_backend/named_ir_dump/build/dumps/OnePlusOne.named-ir
```

The file begins with the compiler-provided entry expression, followed by
exports and the reachable definitions. Definitions are sorted by their
structural Idris `Name` for repeatable output.

## Print the IR in the terminal

The normal Idris execution hook writes the same dump to standard output:

```sh
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg named-ir \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  idris_backend/examples/OnePlusOne.idr --exec main
```

For a quick compiler-provided compact dump, stock Idris also accepts
`--dumpcases FILE`. That output uses the compiler's one-line `Show NamedDef`
format. This tool additionally labels and expands the separate entry
`NamedCExp`, displays the exact `NamedCExp`/`NamedDef` constructors, and includes
definition source locations.

The IR is already type-erased and case-compiled. Source dependent types and
proofs that Idris erased will therefore not appear in it.

## Translate to Massimult LambdaBase

`--cg lambda-base` (`src/ToLambdaBase.idr`, with its parts under `src/IdrisLB/`:
`docs/Idris2-to-LambdaBase.md` 4.9) translates the reachable program
into a Massimult LambdaBase program, untyped, so it does not have to be
Hindley-Milner typable the way LambdaM source would. Massimult reads the file
and runs it:

```sh
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg lambda-base \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/named_ir_dump/build/lb \
  idris_backend/examples/LambdaBaseDemo.idr -o LambdaBaseDemo.lbs

./build/exec/LambdaMachine -t idris_backend/named_ir_dump/build/lb/LambdaBaseDemo.lbs
```

For a program whose `Integer` or `Nat` values can pass 2^63, add
`--directive integer=exact` to the codegen's command line (see below):

```sh
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg lambda-base --directive integer=exact \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/named_ir_dump/build/lb \
  idris_backend/examples/BigInteger.idr -o BigInteger.lbs
```

### From the Idris REPL

Leave out the `-o` and you get the Idris REPL, with `lambda-base` as the
codegen. Choose it with `--cg` at startup: `:set cg lambda-base` does not
parse, because of the hyphen.

```sh
./idris_backend/named_ir_dump/build/exec/idris2-named-ir \
  --cg lambda-base \
  --source-dir idris_backend/examples \
  --build-dir idris_backend/named_ir_dump/build/idris \
  --output-dir idris_backend/named_ir_dump/build/lb \
  idris_backend/examples/Interp.idr
```

```text
Interp> :exec main          -- print the .lbs program for main
Interp> :c Interp main      -- write it to <output-dir>/Interp.lbs
Interp> :r                  -- reload after editing the source, then :c again
```

- `:exec` prints the program, it does not run it; running is Massimult's job.
- `:c` takes a bare name (`:c Interp.lbs main` does not parse), and the codegen
  adds `.lbs`. Massimult reads a file as LambdaBase only by that extension.
  Without `--output-dir`, Idris writes to `exec/` under the build directory.
- The expression need not be `main`: `:c Small (pure (eval (Lit 3)))`
  translates just that expression and what it reaches.

Then, in another shell:

```sh
./build/exec/LambdaMachine -t idris_backend/named_ir_dump/build/lb/Interp.lbs
```

### The file format

```text
file ::= (lambdabase 1 (main NAME) (func NAME term) ...)
term ::= NAME                      variable
       | (call NAME)               top-level function
       | (lam (NAME ...) term)     nested abstraction
       | (app term term ...)       left-nested application
       | (y N) | (sel N)
       | (tuple term ...)
       | (inj NAME N term)         constructor NAME with index N
       | (case term (alt TAG NAME term) ...)   TAG is a NAME or _
       | (int N) | (double D) | (str "...") | (op NAME) | (world) | (hole NAME)
```

A `NAME` is a bare symbol or a string; `;` starts a comment; strings use the
escapes `\"`, `\\`, `\n`, `\t`, `\r` and `\xHEX;`. `op` names are those of
`LambdaBase.Prim.getPrimOp`. The main function must be qualified and end in
`.main`; the codegen calls it `__IdrisEntry.main`. Massimult's reader is
`src/LambdaBase/SExp.idr`; it also reads format 2 (a module header and imports),
and the language report is `docs/lambdabase-language-manual`.

### How the translation works

- Each `MkNmFun` becomes a `func`. Calls stay `call`s, recursion included:
  nothing is rewritten into `Y`, because only LambdaM programs go through
  Massimult's Steps 1-7.
- A constructor's index is its position among all constructors of its data
  type, in declaration order. That list comes from the type's `TCon` in the
  context, because unused constructors are missing from `namedDefs`. Idris's
  shared `_builtin.NIL`/`CONS` and `NOTHING`/`JUST` shapes form fixed
  families.
- Every `case` has one branch per constructor, in that order. Missing
  constructors get the default; if several do, the default is bound once, as a
  thunk. A branch binds the whole payload, and the fields are 1-based `sel`s.
- A constant `case` becomes a chain of `eqInt`/`eqStr`/`eqDouble` tests.
  Idris comparisons return `Int`, Massimult's return `Data.Bool`, so each
  comparison is converted.
- `Int` and `Int64` map to Massimult's 64-bit `Int`, and by default so does
  `Integer`, which then wraps. `Nat` compiles to `Integer`, so it wraps too.
  The codegen warns when `Integer` arithmetic is reachable, and reports a
  literal outside the 64-bit range. `Char` is its code point. Euclidean
  `div`/`mod` are helper functions built from `quotInt`/`modInt`, and `reverse`
  on a `String` is one built from `strTake`/`strDrop`.
- `--directive integer=exact` makes `Integer` exact. A value below 2^62 in
  magnitude stays a machine `Int` (`__IdrisInteger.Small`); a larger one is a
  sign and a list of base-10^9 limbs (`__IdrisInteger.Big`). Helper functions
  `__IdrisInteger.*` do the literals, arithmetic, Euclidean `div`/`mod`,
  comparisons, constant cases, casts and `show`; an operation with a Small
  literal operand (`n - 1`, `2 * x`, `n <= 1`), or on two variables, is written
  in place instead, and a constant case on a variable (a `Nat` pattern) cases on
  it once.
- `--directive integer=checked` keeps `Integer` the 64-bit `Int` but stops the
  run with an error where `+`, `-`, `*`, negation, `div` or `mod` would leave
  it: no wrong values, at a comparison or two per operation. A result that would print as
  an `Integer` prints as its representation, so `show` it in `main`. A cast
  from `String` still reads the numeral with `strToInt`, so it is exact only
  within 64 bits (the codegen warns). `integer=int` restores the default.
- `Delay`/`Force` become a lambda and an application to `()`. Erased values
  and types become `()`.
- `putStr`, `putStrLn`, `putChar` and `getLine` run on `prim_putStr` and
  `prim_getLine`; `getLine` returns `""` at end of input, as Idris's does.
  `getChar` runs on `prim_getChar`, and `System.File` on the standard streams and on
  files (open to read, write or append, close, line and character reads, `fEOF`,
  writes, `removeFile`, so `readFile`, `writeFile` and `exists` too), on the file
  primitives and the four Massimult has for this: `prim_getChar`, `prim_stdinEof`,
  `prim_readChar`, `prim_fileEof` (`StdioStderr.lbs`, `StdioChars.lbs`, `FileOps.lbs`).
  A call
  with every argument is the primitive itself, not a call of its definition. Idris
  erases `IORes` and does not thread the World: `a >> b` is
  `\w => let act = a w in b w`, in order only because its `let` is strict. So in
  a program that reaches stdio, the `let`s Idris generates to sequence effects
  (`act` from inlining `io_bind`, `eff` from an erased case on `MkIORes`) are
  written as a `case` on a box (a case forces its constructor's fields, read or
  not). Every other `let` stays a lazy redex, since forcing those costs parallel
  speedup on engine Matrima. `StdioRoutes.lbs`
  covers each way of sequencing, against the output of a native build; re-check it
  after moving to a new Idris compiler, because those two names are the compiler's
  own.
- `unsafePerformIO` in pure code fires where a native build fires it
  (`StdioUnsafe.lbs`). A `let`, argument or operand that refers to a function that
  can reach a World mint is evaluated first, left to right (Idris leaves the order
  of operands open, and Chez picks per expression). If such a function exists, the
  entry point makes one World at run time and evaluates the top-level constants that
  reach a mint, once each, every one after those it reads; those functions take both
  as a parameter, as do those that only need a World for an erased value
  (`StdioRuntime.lbs`). The World keeps a mint from being a closed term, which engine Matrima
  evaluates once however often its function runs, and the engines have no store for the
  constants. One case differs from a native build: a function that does not itself
  reach a mint, calling a closure it was handed inside an argument that is then
  ignored (`direct f x = ignoreArg (f x)`, with `f = noisy "x"`). The lazy engines
  never run that call, so its effect does not fire; values are still right. `map`
  and `foldr` over such a closure do fire, but `foldr`'s in another order: a native
  build evaluates its recursive call first, so the last element prints first
  (`Traced.lbs`). Closing either would mean forcing nearly every argument, which
  costs the parallel speedup.
- `pack`, `unpack` (so `words`, `lines`, ...) and `cast` from `String` to a number
  are supported (`WordFreq.lbs`, `StdinNumbers.lbs`).
- What has no Massimult counterpart becomes a runtime `error` call, so the
  program still translates as long as that code is never reached. Each kind is
  reported on stderr and in the file's header comments. That covers the other
  foreign functions (the read-write modes and the rest of `System.File`), external
  primitives (IORef, arrays), bit operations, fixed-width
  `Int8`-`Int32`/`Bits*` arithmetic and casts, and `exp`, `log`, `pow` and
  trigonometry on `Double`.

The answer has no types to read it back with. Idris compiles `Bool` and other
enumerations to `Int`, and pairs to the same `_builtin.CONS` shape as lists,
so `True` prints as `1` and a pair as `CONS a b`.
