#set document(
  title: "LambdaBase in the toolchain — files and loading",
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
      LambdaBase in the toolchain — files and loading
      #h(1fr) Concept, version 0.2
      #v(-6pt)
      #line(length: 100%, stroke: 0.4pt + luma(200))
    ]
  },
)

#set text(font: ("New Computer Modern", "DejaVu Serif"), size: 10pt, lang: "en")
#set par(justify: true, leading: 0.62em)

#show raw: set text(font: "DejaVu Sans Mono", size: 8.4pt)

// Table cells hold long identifiers; justifying them opens rivers.
#show table: set par(justify: false)

#show heading.where(level: 1): it => {
  v(1.1em)
  set text(size: 13pt, weight: "bold")
  it
  v(0.35em)
}
#show heading.where(level: 2): it => {
  v(0.7em)
  set text(size: 10.5pt, weight: "bold")
  it
  v(0.2em)
}

// Grammars, command lines and layouts: monospace, tinted, alignment preserved.
#let rules(body) = block(
  width: 100%,
  fill: luma(248),
  stroke: (left: 2pt + luma(190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  body,
)

// A consequence of the design that an implementer must not overlook.
#let note(body) = block(
  width: 100%,
  fill: rgb(240, 245, 252),
  stroke: (left: 2.5pt + rgb(70, 120, 190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  [#text(weight: "bold", size: 8.5pt, fill: rgb(40, 80, 140))[NOTE] \ #body],
)

// An open choice this note does not settle.
#let decision(body) = block(
  width: 100%,
  fill: rgb(252, 246, 236),
  stroke: (left: 2.5pt + rgb(190, 120, 40)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  [#text(weight: "bold", size: 8.5pt, fill: rgb(140, 80, 20))[DECISION] \ #body],
)

// ─────────────────────────────────────────────────────────────────────────────

// The title block. The web page (docs/site.sh builds it with --input web=1) has no page to
// centre it on: there the same facts are a heading and two paragraphs.
#let web = sys.inputs.at("web", default: "") != ""
#let doc-title = [LambdaBase in the toolchain]
#let doc-subtitle = [Files and loading of
  `.lbs` programs: a loader like LambdaM's, and a writer]
#let doc-facts = [Concept · version 0.2 · 2026-11-01 · this edition 2026-12-24 \
  Not a specification; §3 to §6 were implemented on the day, §8 stays open]
#if web {
  title(doc-title)
  emph(doc-subtitle)
  parbreak()
  doc-facts
} else {
  align(center)[
    #v(1.2cm)
    #text(size: 19pt, weight: "bold", doc-title)
    #v(0.25em)
    #text(size: 12pt, style: "italic", fill: luma(80), doc-subtitle)
    #v(1em)
    #text(size: 9.5pt, doc-facts)
    #v(1cm)
  ]
}

= 1. What this note is

LambdaBase is the untyped middle of the language tower (its report, since 2026-11-30, is
`docs/lambdabase-language-manual`): every LambdaM program
passes through it, and since October 2026 the Idris 2 backend in
`idris_backend/named_ir_dump` writes it directly, as an S-expression file with the suffix
`.lbs`. The client ran such a file, but through a side door:
a suffix test in its main program, outside the loader and the REPL. This note is
the concept for making `.lbs` a first-class source kind:

- a loader in the style of `LambdaMachine/LoadFile.idr`, with imports resolved on a library
  path (§3, §4), one entry point for every file kind (§5), and a writer that turns any LambdaM
  program into a `.lbs` file (§6).

It is a design, not a specification. Version 0.1 preceded the code; version 0.2 records what
was implemented the same day (§3 to §6, with the deviations noted in §9; the function names
of §2 to §6 are the design's, those of the implementation are in §9 and in the manual). A
chapter on measuring translated programs, §7 of the note, is not part of this edition; the
section numbers are kept.

One decision was taken before the design began and is not reopened here:

- *Imports.* The format grows a module header and an import form (§3), resolved like LambdaM's
  imports. The flat, self-contained file the generator writes today stays readable.

Anchors are `file :: function`. Idris files are named relative to `src/`.

= 2. Before: the side door

A `.lbs` file was one flat program: `(lambdabase 1 (main NAME) (func NAME term) ...)`, every
function reachable from `main` listed and sorted, no header and no imports. The reader checked
the version, that `main` is a qualified name ending in `.main` (its qualifier becomes the main
namespace), that no function is defined twice and that every `(call f)` names a function of
the same file. The client's main program recognised the suffix, read the file and evaluated
it, on a path of its own beside the one a LambdaM file takes.

What this left out, each a defect of the side door rather than of the format:

#table(
  columns: (1fr, 2fr),
  stroke: 0.4pt + luma(170),
  inset: 5pt,
  [*Defect*], [*Where*],
  [No `:l`], [`LambdaMachine/LoadFile.idr :: loadAny` accepted `lm` only; `:l x.lbs`
    answered "Unknown file extension lbs". Completion offered no `.lbs`.],
  [Two dispatch sites], [The main program decided the file kind by suffix; the REPL never saw
    the file.],
  [`-l` unused], [Nothing was resolved against the root path.],
  [A stub program], [The client fabricated an empty LambdaM program around the functions so
    that the steps reading the main module's name worked; its state had no explicit source
    kind.],
  [No imports], [Every call had to be defined in the file; a library of
    LambdaBase functions could not exist.],
)

= 3. The file format, version 2

#rules[
```
file   ::= (lambdabase 2 (module NAME) header* (func NAME term) ...)
header ::= (import NAME)        another .lbs module, found by the loader
         | (main NAME)          the entry: required in the client's file,
                                forbidden in an imported module
term   ::= as in version 1:
           NAME, (call NAME), (lam (NAME ...) t), (app t t ...), (y N),
           (sel N), (tuple t ...), (inj NAME N t),
           (case t (alt TAG NAME t) ...), (int N), (double D), (str "..."),
           (op NAME), (world), (hole NAME)
```
]

Rules:

- `(module Ns)` names the module. Its functions carry fully qualified names, as before
  (`Fibs.fibs`, `Prelude.Types.take`); the module name is not prefixed to them. It is the name
  an `(import Ns)` elsewhere refers to and the name the loader turns into a path (§4).
- The program is one global function table: the union of the tables of all loaded modules.
  A `(call f)` resolves against that union; a function defined in two modules is an error
  naming both files. Imports are therefore not scoping, only loading: the generator's fully
  qualified names make the LambdaM qualifier pass unnecessary.
- A version 1 file, `(lambdabase 1 (main N) ...)`, reads as a module named by `main`'s
  qualifier, with no imports. Nothing the generator writes has to change.
- The generator keeps writing one flat version 1 file: the reachable closure of `main`.
  Emitting one module per Idris module, with imports, is an open item (§8); the format allows
  it.

#note[
The `(main NAME)` header is the only thing that distinguishes an entry file from a library
module. A module with a `main` imported by another file is an error ("imported module
`Ns` declares a main"), so that a library cannot smuggle an entry and so that the loader's
notion of "the main module" stays the file on the command line, as in LambdaM.
]

= 4. The loader: `LambdaBase/LoadFile.idr`

A new module mirroring `LambdaMachine/LoadFile.idr`, reusing its error type and its shape.
The table names the LambdaM function each piece corresponds to.

#table(
  columns: (1fr, 1.9fr),
  stroke: 0.4pt + luma(170),
  inset: 5pt,
  [*LambdaM loader*], [*LambdaBase loader*],
  [`importCandidates`: `Data/List.lm` beside the main file, then its `StdLib/`, then
    `LambdaM/` and `LambdaM/StdLib/` under the root], [`Ns/Name.lbs` beside the main file (the
    base path is the file's directory minus the module-name components), then `LambdaB/` and
    `LambdaB/StdLib/` under the root. A new `lbLibDir = "LambdaB"` beside `libDir` in
    `Lib/Directory.idr`. The root is `-l`, then `MASSIMULT_PATH`, then `.`, as for LambdaM.],
  [`withImports`: breadth-first over the import list with `importsDone`],
  [The same loop; each import is read and parsed, its `(import ...)` headers
    queued.],
  [`sortModules`: depth-first, `CyclicDependency`, `MissingModule`],
  [The same walk. LambdaBase needs no order (one table), but a cycle is still refused, for
    symmetry with LambdaM and because a cycle is always a mistake in a generated library.],
  [`LoaderError`: `LoadError`, `ParseError Ann`, `CyclicDependency`, `MissingModule`],
  [Reused unchanged. The reader's `line N: ...` messages become
    `ParseError (MkAnn file (n, 0) (n, 0)) msg`; I/O failures `LoadError`. `QualifierError` and
    `TypeError` cannot occur.],
  [`programFromModules` → `Program`],
  [`LBLoaded`: the main module's namespace and main's `Id`, the merged `LBProgram`, the list of
    files loaded (for `:l` reload and error messages).],
  [`processProgramSequencing`, `qualify`, `check`, `inferProgControl`, `runMainProgram`],
  [Nothing: no desugaring, no qualifier pass, no types. The three checks of the old reader run
    once more over the merged table: `main` defined, no duplicates, every call defined.],
)

The reader keeps its two responsibilities apart: it parses one file into a module
(header, imports, functions; no cross-file checks), and the loader merges and checks. The old
reader did both because there was one file; splitting it is the first change.

An IO `main` stays what the generator writes, a `PrimIO.unsafePerformIO` wrapper around the
Idris `main`. LambdaM's `runMainProgram` (the `MkIO`/`MkIORes` case that mints the World) has
no LambdaBase twin, and the Idris backend needs none; see §8.

= 5. One entry for every file kind

The point of the loader is that the client has one path for every source, and the suffix is
read in one place.

- `LambdaMachine/LoadFile.idr :: loadAny` dispatches `"lbs"` to the new loader, beside `"lm"`.
  `LoaderResult` gains a field for an `LBLoaded`.
- The client's state records the source kind and the main module beside the program, so the
  stub LambdaM program goes; what read the main module's name from it takes the new field.
- Evaluation dispatches on the kind: a LambdaBase source enters after the lowering, a LambdaM
  source runs the whole front end.

Consequences, one line each:

- The main program loses its suffix check; `-t` and the REPL share the load. The exit status 1
  on failure and the `-l` root come with it.
- `:l x.lbs` works; completion accepts and offers `lbs`; a reload after `:n` goes through the
  loaded file as for `.lm`.
- `:d` on a LambdaBase source prints the program with `LambdaBase/Pretty.idr`; the type
  environment answers "not available for a LambdaBase source".
- `; %autopar` lines of the file travel with the program, as the `-- %autopar` lines of a
  LambdaM source do (the LambdaBase manual, section 12).
- The language server stays LambdaM-only; a `.lbs` file has line numbers but no spans.

= 6. A writer, and the tests

`LambdaBase/SExp.idr` gets a writer, the inverse of the reader, in
version 2 with the module header, and the client a flag `--emitLB DIR` that writes the
program after the lowering (the first point where the LambdaBase program exists), one file
named after the main module. Three uses:

- *Round trips.* `.lm` → `.lbs` → the same value on every engine: a
  test of the reader, the writer and the loader with every program the suite already has.
- *A library.* A hand-written or emitted `LambdaB/StdLib/` whose modules an `.lbs` file imports;
  the generator's Prelude functions can be compared against LambdaM's.
- *Diffs.* The translation of an Idris port and LambdaM's compile of the same algorithm, side by
  side as text.

Test pools: `roundtrip_idris_lambdabase` unchanged (its eight files stay version 1). A new pool
`lambdabase_loader`: an import beside the main file; an import from `LambdaB/`; a missing
module; a cycle; a function defined in two modules; an imported module with a `main`; a
version 1 file; `:l` in the REPL followed by `:n` and a re-evaluation. And `--emitLB` round
trips.

= 7. Measuring translated programs

Not part of this edition (§1).

= 8. Open items

- *Per-module emission.* The generator could write one version 2 module per Idris module,
  with imports, instead of the reachable closure; the Prelude then becomes a library under
  `LambdaB/` shared by every translated program.
- *Constructor families in the file.* With them an engine's readback could name constructors
  and `:d` output becomes readable.
- *An IO main without `unsafePerformIO`.* Closed for the Idris backend on 05.11.2026: no
  twin of `runMainProgram`. Idris erases `IORes`, so `main` returns its result alone, no final
  World is dropped, and the last effect is the value `main` evaluates to. The World is not
  threaded by Idris either, one token reaches every effect, so a second mint by an
  `unsafePerformIO` adds no second chain; the order comes from forcing the `let`s Idris
  generates to sequence effects, and from forcing what can reach a mint (the backend's
  `README.md`). A loader-applied twin could only serve hand-written `.lbs` files, which have
  no such need yet.
- *The language server* for `.lbs`: diagnostics by line only.

= 9. What was implemented, and where it differs

Landed on 2026-11-01, in this order: the loader (§4: `LambdaBase/LoadFile.idr`, the error type
moved to `LambdaMachine/LoaderError.idr` so both loaders share it), `loadAny` (§5), the source
kind, the main program without suffix checks, the pool `lambdabase_loader`;
`writeLBModule` and `--emitLB` (§6); the documents.

Deviations from the design above:

- The reader's single-file record became `LBModule` (name, imports, main, functions,
  and the calls with their lines); the cross-file checks moved to the loader as planned.
- The entry file's "beside" directory is simply its directory: generated files do not follow
  the module path, so no module-name components are dropped from it.
- `--emitLB` names the file after the main module (`FibonacciBin.lbs` for `Fibonacci.lm`,
  whose module is `FibonacciBin`), not after the source file.
- A LambdaBase source in the REPL evaluates from the loaded program each time.
- The error messages of the two error cases in `roundtrip_idris_lambdabase` now carry the
  loader's prefix (`LoadError:`, `ParseError:`); both goldens were re-recorded.

#v(0.5em)
#line(length: 100%, stroke: 0.4pt + luma(200))
#v(0.3em)
#text(size: 9pt)[Companions: `docs/lambdabase-language-manual` (the language report),
`docs/Idris2-to-LambdaBase.md` (the translation and the format today).]
