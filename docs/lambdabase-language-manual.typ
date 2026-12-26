#set document(
  title: "LambdaBase Language Manual",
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
      LambdaBase Language Manual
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
#let doc-title = [LambdaBase Language Manual]
#let doc-subtitle = [a report on the intermediate language accepted by the repository]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-12-24]),
  ([Status], [Reference — the implementation is the authority; section 17 is a design, not implemented]),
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

This report gives a description of LambdaBase (LambdaB; files with the suffix
`.lbs`), the untyped intermediate language of Massimult. Every LambdaM program
is lowered into it (steps 1 to 6b of the compiler, `src/Massimult/Pipeline.idr`), and a
compiler for another language may write it directly, as the Idris 2 backend in
`idris_backend/named_ir_dump` does. The report is written for the implementor
of such a binding: it says what a `.lbs` file may contain, what the loader
checks, what the engines guarantee, and what a binding must guarantee in return.

The report follows the style of the LambdaM Language Manual: lexical matters,
the file and its modules, names, terms, data, evaluation, the primitive
operations, effects, derived forms, the compilation pipeline and its
tools, libraries, a chapter for the author of a binding, and examples. The
implementation is the authority: the term type in `src/LambdaBase/Lang.idr`,
the reader and the writer in `src/LambdaBase/SExp.idr`, the loader in
`src/LambdaBase/LoadFile.idr`, the reference evaluator in
`src/LambdaBase/NormByEval.idr`. Code anchors are written
`file :: function`, Idris paths relative to `src/`. The semantics of the
primitive operations are not repeated here: they are
`docs/specs/primitive-semantics-spec`. Section 17 is not a description but the design of
the next version, dated and marked as not implemented.

= 1. Overview

LambdaBase is an untyped lambda calculus with named top-level functions,
products (tuples with selectors), sums (constructors with an index and a
payload, taken apart by `case`), the recursion primitives `Y_n`, literals for
machine integers, doubles and strings, the primitive operations of the
machine, and the World token of the effects. A program is a set of named
functions, one of them `main`; a file holds one module of such functions as a
single S-expression.

Two producers write it. The compiler writes it for every LambdaM program --
`--emitLB` shows the result as a file (section 13) -- and a binding writes it
for programs of another language. One consumer reads it: the loader of
section 4 builds the program, which then runs as a lowered LambdaM program
does: on engine `Lambda`, the reference evaluator inside the client, or on
engine `Matrima`, at an endpoint (section 8).

Much of LambdaM is absent on purpose, and section 11 gives the derived form
of each: there are no types and no type checker; no patterns beyond the one
variable a `case` alternative binds; no `let`, no local recursion other than
through `Y_n`; no laziness construct; no characters, no booleans, no arrays
and no records as forms of their own. A binding writes the few forms of
section 6 and chooses its own data representations (section 7); what the
engines check is listed in section 8, what nobody checks in section 4.6.

The design history is `docs/lambdabase-toolchain-concept` (§1 to §2: why the
file became a source kind of its own; §9: what the implementation changed),
and `docs/Idris2-to-LambdaBase.md` §2 says why a backend targets LambdaBase
rather than LambdaM. The present LambdaBase is not Scott-encoded: constructors
and cases are explicit forms, and the engines match on an index.

= 2. Notation

In grammar fragments, `...` denotes repetition, square brackets denote an
optional part, and alternatives are separated by `|`. The metavariables are
`NAME` for a name (section 3), `NS` for a dotted module name, `N` for a
natural number written in decimal, `D` for a double, `TAG` for a constructor
name or `_`, and `term` for a term of section 6.

Engines are written as the `-n` option spells them: `Lambda` and `Matrima`.
A printed result is quoted as the client prints
it in batch mode (`-t`), the value on the last line (section 8.6).

A note of the form "(since 2026-11-08)" dates a behaviour that changed; the
specification of record is the code at the time of reading.

= 3. Lexical Structure

A `.lbs` file is text in UTF-8 holding one S-expression. Whitespace separates
tokens; `(` and `)` delimit lists; a comment begins with `;` and extends to
the end of the line. Nothing but whitespace and comments may follow the
closing parenthesis of the program (`text after the program`).

An *atom* is a run of characters up to the next whitespace, `(`, `)`, `"` or
`;` (`LambdaBase/SExp.idr :: isDelimiter`). There is no other lexical rule
for atoms: `%_7barg_3a0_7d`, `%%v0`, `__Idris.Box`, `Ex.Rec.sumUp` and
`1e9` are all atoms. A *string* is double-quoted and takes exactly the
escapes `\"`, `\\`, `\n`, `\t`, `\r` and `\xHEX;` (a code point in
hexadecimal, terminated by `;`); any other character after a backslash is an
error (`unknown escape \c`, `bad \x escape`), and a raw newline inside a
string is allowed and counts as a line. A `NAME` is an atom or a string, so a
name that holds a delimiter is written as a string; the writer of section 13
does the same.

Numbers are not tokens of their own: `(int N)` and `(double D)` take an atom
and read it as a number (section 6.7). There is no literal for a character,
a boolean, a unit or a list; section 11 gives their forms.

The reader (`LambdaBase/SExp.idr :: parseLBModule`) reports every error with
the file and, where it has one, the line of the offending form, as the
loader prints it:

#rules[
```
ParseError: Bad.lbs: line 2: unknown form
ParseError: Bad.lbs: line 2: unknown primitive operation frob
ParseError: Bad.lbs: line 7: expected (alt TAG NAME term)
ParseError: Bad.lbs: line 3: unterminated string
ParseError: Bad.lbs: line 9: missing )
ParseError: Bad.lbs: text after the program
```
]

The reader's messages are `unexpected end of file`, `unexpected )`,
`missing )`, `unterminated string`, `bad \x escape`, `unknown escape \c`,
`text after the program`, `expected a name`, `expected a number, got X`,
`bad integer X`, `bad double X`, `unknown primitive operation X`,
`unknown form`, `expected (alt TAG NAME term)`, `expected (func NAME term)`,
and the header messages of section 4. An application that is not written
with `app` -- `((lam (x) x) (int 1))` -- and any form the grammar of section 6
does not list, the retired `(par term)` among them, are `unknown form`.

One kind of comment is read separately, line by line: a line that holds
`; %autopar` and a text travels with the program to where it runs (section
12).

= 4. Programs, Modules And The Loader

A file is one module. The program is the union of the entry module and of
every module it imports, directly or not: one table of named functions, in
which `main` is looked up.

== 4.1 Format 2

#rules[
```
file   ::= (lambdabase 2 (module NS) item ...)
item   ::= (import NS)              another module, found by the loader
         | (main NAME)              the entry function: NS.main exactly
         | (func NAME term)         a named function
```
]

The `module` form comes first; after it the items may appear in any order
(`LambdaBase/SExp.idr :: headers`). A function's name is any `NAME`: it is
not checked against the module's namespace, and by convention it is the
qualified name `NS.f`. A `NAME` with an empty component (`a..b`) is a
`bad module name` where a module name is expected.

#rules[
```
(lambdabase 2
  (module Ex.OnePlusOne)
  (main Ex.OnePlusOne.main)
  (func Ex.OnePlusOne.main (app (op plusInt) (int 1) (int 1))))
```
]

== 4.2 Format 1

#rules[
```
file   ::= (lambdabase 1 (main NAME) (func NAME term) ...)
```
]

Format 1 is one flat program without imports: the `main` form is the third
element of the list and only `func` forms follow it. The module's name is the
qualifier of the main function, which must therefore be a qualified name
ending in `.main`; the message otherwise is
`the main function must be a qualified name ending in .main, got X`. This
is the format the Idris 2 backend writes
(`docs/Idris2-to-LambdaBase.md` §5), with the entry `__IdrisEntry.main`. A
format 1 file cannot be imported, since it declares a main (section 4.3).
Both formats are read; a binding written today should write format 2. A
version other than 1 or 2 is `unsupported format version (expected 1 or 2)`,
and so is a format 1 file whose third element is not `(main NAME)`.

== 4.3 The Main Function

The entry file declares its main function with `(main NAME)`; in format 2
the name must be `NS.main` for the module's `NS`
(`the main function must be NS.main, got X`; a second declaration is
`main declared twice`). The declared function must be defined somewhere in
the program. An imported module may not declare a main. The loader's
messages:

#rules[
```
LoadError: NoMain.lbs: no (main NAME): the main function Loader.NoMain.main
  is not declared
LoadError: Main.lbs: the main function Loader.Main.main is not defined
LoadError: imported module Loader.HasMain declares a main (Loader/HasMain.lbs)
```
]

The main function is a plain function of the table whose body is the value
of the program (section 8.1). It has no type and takes no argument: an
effectful program mints its own World inside it (section 10).

== 4.4 Imports And Their Resolution

`(import NS)` names a module to load. The module `A.B` is the file `A/B.lbs`,
searched in this order, the first existing file winning
(`LambdaBase/LoadFile.idr :: importCandidates`):

#rules[
```
<entry dir>/A/B.lbs                   beside the entry file
<entry dir>/StdLib/A/B.lbs
<root>/LambdaB/A/B.lbs                the library root
<root>/LambdaB/StdLib/A/B.lbs
```
]

Here `<entry dir>` is the directory of the entry file, whatever module name
that file declares, and every import of every module -- the imports of an
imported module included -- resolves against it. `<root>` is the `-l` option,
else `$MASSIMULT_PATH`, else the current directory
(`Main.idr :: getRoot`); the directory name `LambdaB` is
`Lib/Directory.idr :: lbLibDir`. The same roots serve LambdaM programs with
`LambdaM/` in place of `LambdaB/`.

Imports are loaded breadth-first, every module once
(`LambdaBase/LoadFile.idr :: loadImports`); the imported file must declare the
module it was imported as. A cycle in the import graph is refused after all
files are read (`LambdaBase/LoadFile.idr :: cycleCheck`).

#rules[
```
MissingModule: Module Loader.Nowhere not found; searched: Loader/Nowhere.lbs,
  StdLib/Loader/Nowhere.lbs, root/LambdaB/Loader/Nowhere.lbs,
  root/LambdaB/StdLib/Loader/Nowhere.lbs
LoadError: Lib/Nat.lbs declares module Lib.Natural, imported as Lib.Nat
CyclicDependency: Loader.CycA
```
]

(The first message is one line; it is wrapped here.)

== 4.5 The Merged Program

The functions of all modules form one table
(`LambdaBase/LoadFile.idr :: loadLBFile`). Imports load modules; they do
not scope names: a function is
visible to every module once any module has loaded it, and `(call NAME)`
refers to the table, not to the importing module. Two definitions of one
name are refused, and so is a call to a name no module defines; the latter
carries the file and line of the call:

#rules[
```
LoadError: Dup.lbs: functions defined twice: [Loader.Util.twice]
ParseError: Undefined.lbs: line 6: call to undefined function Loader.Util.thrice
```
]

The order of functions in a file and of modules in the program has no
meaning: a function may call any other, itself included, wherever it is
defined (section 6.1).

== 4.6 What The Loader Does Not Check

The loader checks the three things above -- one main, no duplicate, every
call defined -- and nothing else. In particular it does not check:

- *free variables*: a bare `NAME` that no enclosing `lam` or `alt` binds is
  accepted and fails later, on `Lambda` with `eval: unbound variable x`; an
  endpoint refuses the program;
- *arities*: a function or a primitive applied to too many or too few
  arguments;
- *constructors*: that a name always carries the same index, that a payload
  has the arity its cases expect, or that a `case` has an alternative for
  every index its scrutinee can carry (section 6.6);
- *the World*: that an effect's World is used once (section 10);
- *namespaces*: that a function's name begins with its module's name.

#statement[
*Well-formed program.* A program a binding emits satisfies, beyond what the
loader checks: every function body is closed, every `(call f)` names a
function of the table, every `inj` of a type uses that type's numbering,
every `case` lists an alternative for every index its scrutinee can carry,
and every payload is a `(tuple ...)`. The engines assume these and do not
diagnose their violation beyond the texts above.
]

= 5. Names

A name is qualified by convention, `NS.f` for a function and `NS.C` for a
constructor; the dots carry no meaning for the engines, and the one place the
loader reads them is the main function's qualifier (section 4.3). A
variable is any `NAME` bound by a `lam` parameter list or by an `alt`; the
innermost binding wins. The compiler renames every variable after loading
(`LambdaBase/Lang.idr :: canonicalizeLBVars`: `x`, `y`, `z`, `u`, `v`, `w`,
`x1`, ...), so a variable's spelling carries no meaning either; only the
names of functions and of constructors survive into the reports, the
rewrites and the printed result.

A top-level function is referred to as `(call NAME)`; a bare `NAME` is
always a variable. The one exception is the self-reference of a `Y`-shaped
definition, where the function's own name is a lambda parameter (section
11.9).

*Names the toolchain uses.* The compiler and an endpoint make names of their
own. The compiler's begin with one underscore and a letter (`_to_lam_base…`);
an endpoint may keep further names for itself. One name is known by its meaning,
`PrimIO.unsafeCreateWorld`, the World mint of the Idris route (section 10.2).

*The Idris 2 backend's conventions*, as one worked example
(`docs/Idris2-to-LambdaBase.md` §4.2): top-level functions keep their
qualified Idris names; a local is `%` followed by the escaped Idris name
(`%_7barg_3a0_7d`); a name the translator makes begins with `%%` (`%%v0`,
`%%box0`, `%%delay`); its helpers live in `__Idris.*` and `__IdrisBool.*`;
its entry is `__IdrisEntry.main`.

#statement[
*Name hygiene.* A binding does not define functions whose names begin with
one underscore and a letter. An endpoint may refuse a program that defines a
name it keeps for itself.
]

#note[
Nothing diagnoses a clash with these names.
]

= 6. Terms

#rules[
```
term ::= NAME                                  a variable
       | (call NAME)                           a function of the table
       | (lam (NAME ...) term)                 abstraction, curried
       | (app term term ...)                   application, left-nested
       | (y N)                                 the recursion primitive Y_N
       | (sel N)                               the selector of the N-th field
       | (tuple term ...)                      a product; (tuple) is unit
       | (inj NAME N term)                     constructor NAME with index N
       | (case term (alt TAG NAME term) ...)   TAG is a NAME or _
       | (int N) | (double D) | (str "...")    literals
       | (op NAME)                             a primitive operation
       | (world)                               the World token
       | (hole NAME)                           a hole
```
]

Each form is one constructor of `LambdaBase/Lang.idr :: LBTm`: `LVar`,
`LCall`, `LAbs` (nested once per parameter), `LApp` (nested once per
argument), `LY`, `LSelect`, `LTuple`, `LInj`, `LCase`, and `LPrim` for the
literals, the operations, the World and the hole.

== 6.1 Variables And Calls

A `NAME` on its own is a variable, bound by the nearest enclosing `lam` or
`alt` that lists it. `(call NAME)` is the function of that name in the
program's table; it may name any function, defined before or after the
caller in any module, the caller itself included, so recursion and mutual
recursion need nothing more than calls (section 11.9). The engines resolve a
call when it is applied; a call that is never applied costs nothing.

== 6.2 Abstraction And Application

`(lam (x y) t)` is the curried abstraction `LAbs x (LAbs y t)`; `(lam () t)`
is `t`. `(app f a b)` is the left-nested application `LApp (LApp f a) b`;
`(app f)` is `f`. Application is always written with `app`: a list whose head
is a term, `((lam (x) x) (int 1))`, is not a form (`unknown form`). The
engines are curried throughout: a function or a primitive may be applied to
fewer arguments than it takes, and the partial application is a value; one
applied to more arguments than it takes applies the result to the rest, and
a datum applied to anything is an error
(`applyVal: primitive data is not applicable` on `Lambda`, an `OtherError`
at an endpoint).

== 6.3 The Recursion Primitive

`(y N)` is the fixed-point primitive of arity `N`, with `N` counting the
function itself:

#rules[
```
(app (y n) f a1 ... a_{n-1})  -->  (app f (app (y n) f) a1 ... a_{n-1})
```
]

It fires only once all `n` arguments are present
(`LambdaBase/NormByEval.idr :: applyValWith`); with fewer it
is a partial application. The lowering of a LambdaM program writes a
recursive function of `k` parameters as
`(app (y k+1) (lam (f x1 .. xk) body))`, the function's own name as the
first parameter (section 11.9); a
binding may do the same or use `call`.

== 6.4 Tuples And Selectors

`(tuple t1 ... tn)` builds a product of `n` fields; `(tuple)` is the unit
value. The fields are not evaluated when the tuple is built: a tuple is lazy
in its elements on every engine but `Lambda` (section 8.3). `(app (sel i) t)`
is the `i`-th field of the tuple `t`, counted from 1; an index outside the
tuple is an error (`applyVal: VSelect index out of bounds` on `Lambda`, an
error of the run at an endpoint). The
selector is the only way a `case` alternative reaches the fields of a payload
(section 6.6). The tuple operations of the machine, `tupleGet` and its
siblings, index the same tuples from 0 (section 9.6).

== 6.5 Injections

`(inj C k p)` is the value of constructor `C` with index `k` and payload `p`.
The payload is a `(tuple ...)` of the constructor's fields, `(tuple)` for a
nullary constructor; the engines and the readback expect that shape
(section 4.6). Building an injection forces its payload: the fields are
evaluated to full normal form before the constructor is a value, on
every engine. That makes `inj` the one way to demand a value whose result is
not otherwise needed (section 10.3); a bare `tuple` does not.

The name `C` is kept with the value and printed by the readback (section
8.6); the engines dispatch on `k` alone (section 6.6). A type is nothing but
the numbering a program uses for its constructors (section 7).

== 6.6 Case

`(case s (alt T1 x1 e1) ... (alt Tn xn en))` evaluates the scrutinee `s` to
a constructor value of index `k` and continues with the alternative at
position `k`, counted from 0, binding its variable `xk` to the whole payload
tuple (`LambdaBase/NormByEval.idr :: lookupBranch`). The tag `Tk` is
informational: it is the constructor's name for the reader, `_` where there
is none, and no engine compares it with the scrutinee's. There is no default alternative: a program that can meet index
`k` lists `k + 1` alternatives, and one that meets an index beyond its last
alternative fails (`eval: no matching branch` on `Lambda`, an error of the
run at an endpoint). The fields of the
payload are read with selectors inside the alternative:

#rules[
```
(case s
  (alt Ex.Shape.Circle c (app (op mulInt) (app (sel 1) c) (app (sel 1) c)))
  (alt Ex.Shape.Rect r (app (op mulInt) (app (sel 1) r) (app (sel 2) r))))
```
]

The scrutinee must evaluate to a constructor value. A datum -- a machine
integer, a string -- is refused: `eval: LCase scrutinee is not an injection`
on `Lambda`, an `OtherError` at an endpoint. A branch on a number goes through a comparison, whose result is a
constructor (section 7.3):

#rules[
```
(case (app (op eqInt) n (int 0))
  (alt Data.Bool.False f  ...)      -- index 0: the comparison is false
  (alt Data.Bool.True t   ...))     -- index 1: it is true
```
]

#statement[
*Case and injection.* For every `case`, the alternatives cover every index
the scrutinee can carry, in index order; every `inj` of one type uses that
type's numbering; a comparison's `case` puts the false alternative first;
every payload is a `(tuple ...)`.
]

#note[
A `case` forces its scrutinee and, through the injection, the fields of the
constructor it takes apart. Nothing else in a program forces a value: a
tuple does not, a function argument does not until the function needs it.
To run an effect whose World no later term reads, wrap the World in an
injection and take it apart (section 10.3):
`(case (inj Done 0 (tuple w)) (alt Done d result))`.
]

== 6.7 Literals

`(int N)` is a machine integer, 64-bit two's complement; `N` is a decimal
numeral with an optional sign, and a value outside the range wraps
(`(int 9223372036854775808)` reads as `-9223372036854775808`). `(double D)`
is an IEEE binary64 double, `D` a decimal numeral with an optional fraction
and exponent (`0.5`, `1.5e-3`, `-5e-1`). `(str "...")` is a string of
Unicode code points with the escapes of section 3. Section 8.6 says how each
prints.

#note[
The double reader keeps the sign of a zero: `(double -0.0)` is `-0.0`, a value
of its own (`1.0 / -0.0` is `-inf.0`). There is no literal for an infinity or a NaN:
`(app (op divDouble) (double 1.0) (double 0.0))` is `+inf.0`.
]

== 6.8 Primitive Operations

`(op NAME)` is the primitive operation of that name, one of the 113 lexemes
of `LambdaBase/Prim.idr :: prims` (section 9); any other name is
`unknown primitive operation NAME`. An operation is applied like a function,
`(app (op plusInt) (int 1) (int 1))`, forces its arguments and fires when it
has them all (section 8.3); a partial application is a value. `error` is an
operation: `(app (op error) (str "boom"))`.

== 6.9 The World

`(world)` is the World token the effects thread (section 10). A program
that performs effects mints it exactly once; the engines do not check that.

== 6.10 Holes

`(hole NAME)` is the placeholder of an unfinished LambdaM program, kept so
that a lowered program can be written and read back. Engine `Lambda`
prints it as the string `"_NAME"`; an endpoint refuses a program that holds
one. A binding has no use for it.

= 7. Constructors And Data

== 7.1 A Type Is A Numbering

A datum of a user type is an injection: a name, an index and a payload tuple
(section 6.5). The type behind it exists only as the numbering of its
constructors the program uses, consistently, in every `inj` and in the order
of alternatives of every `case`; no file declares it, no table in the
toolchain holds it, and nothing checks it (section 4.6). Two producers
number differently, and both are fine, since a program only has to agree
with itself:

- The lowering of a LambdaM program numbers a type's constructors in the
  alphabetical order of their qualified names
  (`Massimult/Pipeline.idr :: setConstructorIndexes`,
  `LambdaMachine/Lang.idr :: constructorsInCanonicalOrder`): `Data.List.Cons`
  0 and `Nil` 1; `Data.Maybe.Just` 0 and `Nothing` 1; `Num.Nat.S` 0 and `Z` 1;
  `Num.BinPos.I` 0, `O` 1, `U` 2; `Num.BinNat.Pos'` 0 and `Zero'` 1;
  `Num.BinInt.Neg` 0, `Pos` 1, `Zero` 2.
- The Idris 2 backend numbers in declaration order and uses the shapes of
  its own compiler: `_builtin.NIL` 0 and `_builtin.CONS` 1 for lists and
  pairs, `_builtin.NOTHING` 0 and `_builtin.JUST` 1, `Prelude.Basics.False`
  0 and `True` 1, `Builtin.MkUnit` 0 (`docs/Idris2-to-LambdaBase.md` §4.4).

A binding chooses its numbering per type and uses it everywhere. The names
matter in one place only: the readback prints them (section 8.6).

== 7.2 Unit And Tuples

The unit value is `(tuple)`; a pair is `(tuple a b)`; a record is a tuple or
a one-constructor injection, as the binding prefers (section 11). The Idris
backend writes its unit as `(inj Builtin.MkUnit 0 (tuple))` and erased
arguments as `(tuple)`; both are values the engines accept anywhere.

== 7.3 Booleans

One numbering is fixed by the machine: a comparison operation (`eqInt`,
`ltStr`, `geDouble`, ...) returns a constructor value of index 0 for false
and index 1 for true, named `Data.Bool.False` and `Data.Bool.True` on the
engines that carry names (`docs/specs/primitive-semantics-spec` §2,
`LambdaBase/NormByEval.idr :: fireVal`). A binding's own boolean type must
therefore be numbered false 0, true 1 to be taken apart by the same `case`
as a comparison; its names are free. The reverse direction is a `case` on
the comparison yielding whatever the binding wants (the Idris backend yields
`(int 0)` and `(int 1)` and tests them with `eqInt t 1`).

#statement[
*Booleans.* False has index 0 and True index 1, with empty payloads. A `case`
on a comparison lists the false alternative first.
]

== 7.4 Names Carry No Meaning

No engine interprets the name of a constructor: a program means what its
indices say. The World mint of the Idris route is the one function known by
its name (section 5).

#note[
The same constructor name used with two indices, or two names with one
index in one `case`, is detected nowhere; the program runs with the indices
and the readback prints the names.
]

= 8. Evaluation

== 8.1 The Value Of A Program

The meaning of a program is the value of its main function: a closed term
of the table, evaluated and printed. There is no `IO` type and no entry
convention beyond that; an effectful program is one whose main function
mints a World and threads it (section 10).

== 8.2 Engines

The client runs a LambdaBase program on two engines, chosen with `-n`:

- `Lambda`: the reference evaluator, normalisation by evaluation
  (`LambdaBase/NormByEval.idr :: nbeEvalProg`), in the client process. It is
  call-by-value: an application evaluates its argument before the body
  (`LambdaBase/NormByEval.idr :: evalWith`), so an argument nobody needs is
  still evaluated. A type error ends the process:
  `ERROR: eval: LCase scrutinee is not an injection`,
  `ERROR: applyVal: error: boom`.
- `Matrima`: the parallel machine, at an endpoint (section 13.4); lazy,
  call-by-need. `--threads` asks for its workers. An error is a result of the
  job, by the name of its case (`docs/specs/primitive-semantics-spec`, the
  appendix).

The tuple operations, the stores, the ST regions and the processes (sections
9.6 to 9.9) run on engine `Matrima` only; engine `Lambda` refuses a program
that holds a store, a region or a process operation before the run:

#rules[
```
prim_stWorld is not supported on engine Lambda: a program with a store or
  with processes (Data.IOArray, Data.IORef, Control.ST, Control.Process)
  runs on engine Matrima
```
]

(One line, wrapped here; the first word is the operation found.)

== 8.3 What Every Engine Guarantees

- *Strict primitives.* An operation forces its operands left to right, each
  to a head normal form, and fires once it has all of them; its result is
  bit-exact across the engines (`docs/specs/primitive-semantics-spec` §1).
  The operands an operation writes into a tuple or a store are the
  exception (sections 9.6 and 9.7).
- *Injections force their payload.* The fields of a constructor are in full
  normal form once the constructor is a value (section 6.5).
- *Tuples are lazy.* A tuple's fields are evaluated when selected, not when
  the tuple is built (`Lambda` excepted, which evaluates everything it
  meets).
- *A case forces its scrutinee* to a constructor value and nothing else.
- *Evaluation order is demand.* On every engine but `Lambda` a term is
  evaluated when a primitive, a case, an injection or the result needs it.
  A program whose value needs no diverging or failing term terminates with
  that value on the lazy engines; on `Lambda` an argument that fails, fails
  the program (section 16, example 6).

#statement[
*Strict primitives and forcing.* A binding may rely on: an operation's
operands are forced, left to right, before it fires; an injection's fields
are forced when it is built; nothing else is forced until demanded. It may
not rely on the order in which two independent demands are served.
]

== 8.4 Sharing

Engine `Matrima` is call-by-need: an argument is evaluated at most once,
however often the function uses it. A function without parameters -- a
constant applicative form -- is evaluated once per run and its value shared
by every use, so a closed term that performs an effect performs it once
(section 10.2). `Lambda` shares nothing it has not bound.

== 8.5 Tuple Operations

The six tuple operations of section 9.6 index a tuple from 0 with an `Int`,
cost one reduction each whatever its size, and bound a tuple to 65534
fields. They are the one place where an operation does not evaluate every
operand: an index, a length and a tuple are evaluated, the value `tupleSet`
and `tupleNew` write is stored as it is, and the value a store operation of
section 9.7 writes is evaluated to full normal form before it is stored.

== 8.6 The Printed Result

The client prints the value of main as a LambdaM term: a machine integer in
decimal, a double as section 9's `doubleToStr` writes it, a string in double
quotes, a tuple as `{a, b}`, a constructor by its unqualified name applied to
its fields (`Just 5`, `CONS 1 NIL`, `O (I U)`). A LambdaBase source has no
types, so the numbers of LambdaM's library types print as the constructors
they are: `1 + 1` on `Num.BinPos` prints `O U`, never `2`.

A function in the value prints as a lambda term on `Lambda` and as
`<function>` from an endpoint. A constructor that an endpoint built at run
time may come back without its name, as `inj` followed by its index
(`inj0 5`); with the types of a LambdaM source the client names it again. A
handle -- a port, a socket, a store, a channel -- in the result is an error.

= 9. Primitive Operations

The 113 operations a program may name with `(op NAME)` are the lexemes of
`LambdaBase/Prim.idr :: prims`, their arities `arityPrimitive`. The
semantics of every operation -- wrapping, rounding, the numerals, the
errors -- are `docs/specs/primitive-semantics-spec`, by the section given
with each group; this section gives the lexemes, the operand and result
shapes, and the remarks a binding needs. Types are written as LambdaM
would, `{a, World}` for a tuple result, `Bool` for the constructor value of
section 7.3; `a` is any value.

#table(
  columns: (1.3fr, 2.6fr, 0.5fr, 1.1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [group], [lexemes], [count], [semantics],
  [machine integers], [`plusInt` .. `geInt`, `quotInt` .. `ushiftRInt`], [18], [spec §1–3],
  [doubles], [`plusDouble` .. `strToDouble`], [19], [spec §4–6],
  [strings], [`strLength` .. `strToInt`], [14], [spec §5, §7],
  [errors], [`error`], [1], [spec §9],
  [files], [`prim_openFileIn` .. `prim_fileEof`], [10], [spec §8.2],
  [standard IO], [`prim_putStr` .. `prim_stdinEof`], [5], [spec §8.1],
  [sockets], [`prim_sockListen` .. `prim_sockClose`], [7], [spec §8.3],
  [tuples], [`tupleLength` .. `tupleNew`], [6], [spec §11],
  [IOArray], [`prim_ioArrayNew` .. `prim_ioArrayThawRange`], [12], [spec §12],
  [ST regions], [`prim_stWorld` .. `stArraySame`], [14], [spec §13],
  [processes], [`prim_spawn` .. `prim_sleep`], [7], [spec §14],
)

The tuples, the stores, the regions and the processes run on engine
`Matrima` only (section 8.2); every other group runs on both engines.

== 9.1 Machine Integers

#rules[
```
plusInt, subInt, mulInt    : Int -> Int -> Int         -- wrapping
quotInt, remInt, modInt    : Int -> Int -> Int         -- division by 0: error
andInt, orInt, xorInt      : Int -> Int -> Int         -- on the bit pattern
shiftLInt, shiftRInt, ushiftRInt : Int -> Int -> Int   -- count clamped [0, 64]
eqInt, neInt, ltInt, leInt, gtInt, geInt : Int -> Int -> Bool
```
]

== 9.2 Doubles

#rules[
```
plusDouble, subDouble, mulDouble, divDouble : Double -> Double -> Double
eqDouble, neDouble, ltDouble, leDouble, gtDouble, geDouble
                           : Double -> Double -> Bool  -- NaN compares False
sqrtDouble, floorDouble, ceilDouble, roundDouble, truncDouble
                           : Double -> Double
intToDouble                : Int -> Double
doubleToInt                : Double -> Int             -- error: NaN, inf, range
doubleToStr                : Double -> String          -- shortest round trip
strToDouble                : String -> Double          -- 0.0 for no numeral
```
]

== 9.3 Strings

Counts and indices are code points. A string is immutable; a literal is
`(str "...")`.

#rules[
```
strLength                  : String -> Int
codePointAt                : Int -> String -> Int      -- error outside [0, n)
strFromCodePoint           : Int -> String             -- error: no scalar value
strTake, strDrop           : Int -> String -> String   -- the count clamps
strAppend                  : String -> String -> String
eqStr, neStr, ltStr, leStr, gtStr, geStr : String -> String -> Bool
intToStr                   : Int -> String
strToInt                   : String -> Int             -- 0 for no numeral
```
]

== 9.4 Errors

#rules[
```
error                      : String -> a
```
]

`(app (op error) (str msg))` ends the computation with the message, which is
forced first. An endpoint reports it as the error `UserError`
(`Error: msg`), `Lambda` as `ERROR: applyVal: error: msg`. It is the one way
a program fails on purpose; there is no catch.

== 9.5 Files, Standard IO, Sockets

Every effect takes the World last and returns it, alone or as the last field
of a tuple (section 10.1). `Port` and `Socket` are opaque handles the opens
return; `1`/`0` flags are machine integers.

#rules[
```
prim_openFileIn            : String -> World -> {Port, World}
prim_openFileOut           : String -> World -> {Port, World}  -- truncates
prim_closeFile             : Port -> World -> World
prim_readLine              : Port -> World -> {Int, String, World}
                                                     -- eof flag 1/0, the line
prim_readAll               : Port -> World -> {String, World}
prim_writeString           : Port -> String -> World -> World
prim_fileExists            : String -> World -> {Int, World}
prim_deleteFile            : String -> World -> World
prim_readChar              : Port -> World -> {Int, World}     -- -1 at the end
prim_fileEof               : Port -> World -> {Int, World}

prim_putStr                : String -> World -> World
prim_getLine               : World -> {Int, String, World}     -- as readLine
prim_putErr                : String -> World -> World
prim_getChar               : World -> {Int, World}             -- -1 at the end
prim_stdinEof              : World -> {Int, World}

prim_sockListen            : Int -> World -> {Socket, Int, World}
prim_sockAccept            : Socket -> World -> {Socket, World}
prim_sockConnect           : String -> Int -> World -> {Socket, World}
prim_sockSend              : Socket -> String -> World -> World
prim_sockRecvLine          : Socket -> World -> {Int, String, World}
prim_sockRecvAll           : Socket -> World -> {String, World}
prim_sockClose             : Socket -> World -> World
```
]

Standard IO is the client's on both engines; files and sockets are opened
where the program runs -- by the client on `Lambda`, by the endpoint on
`Matrima`. A failure (a missing file, a closed port) ends the computation
with the error `FileError` or `SocketError` at an endpoint and ends the
process on `Lambda`. The details are the LambdaM manual's section 8.5 and
8.6 and the spec's §8.

== 9.6 Tuples

#rules[
```
tupleLength                : Tuple -> Int
tupleGet                   : Tuple -> Int -> a           -- error outside [0, n)
tupleSlice                 : Tuple -> Int -> Int -> Tuple -- start, len; a copy
tupleSet                   : Tuple -> Int -> a -> Tuple  -- the value stays lazy
tupleSetRange              : Tuple -> Int -> Tuple -> Int -> Int -> Tuple
                                            -- dst dstStart src srcStart len
tupleNew                   : Int -> a -> Tuple            -- n in [0, 65534]
```
]

== 9.7 Stores: IOArray

A mutable store in the World chain; its handle is a value of its own kind.
The value written is evaluated to full normal form first.

#rules[
```
prim_ioArrayNew            : Int -> a -> World -> {IOArray, World}
prim_ioArrayRead           : IOArray -> Int -> World -> {a, World}
prim_ioArrayWrite          : IOArray -> Int -> a -> World -> World
prim_ioArrayFreeze         : IOArray -> World -> {Tuple, World}   -- a copy
prim_ioArrayThaw           : Tuple -> World -> {IOArray, World}   -- a copy
prim_ioArrayCopy           : IOArray -> Int -> IOArray -> Int -> Int -> World
                             -> World                   -- dst ds src ss len
ioArrayLength              : IOArray -> Int                        -- pure
prim_ioArrayFree           : IOArray -> World -> World
ioArraySame                : IOArray -> IOArray -> Bool            -- pure
prim_ioArrayExchange       : IOArray -> Int -> a -> World -> {a, World}
prim_ioArrayFreezeRange    : IOArray -> Int -> Int -> World -> {Tuple, World}
prim_ioArrayThawRange      : Tuple -> Int -> Int -> World -> {IOArray, World}
```
]

== 9.8 Stores: ST Regions

A region's token `STWorld` is a value of its own, minted by `prim_stWorld`,
never the World; the operations are the IOArray ones over the token, and
`prim_stClose` ends the region, freeing its stores and returning the value
(which it does not force).

#rules[
```
prim_stWorld               : STWorld                               -- the mint
prim_stArrayNew            : Int -> a -> STWorld -> {STArray, STWorld}
prim_stArrayRead           : STArray -> Int -> STWorld -> {a, STWorld}
prim_stArrayWrite          : STArray -> Int -> a -> STWorld -> STWorld
prim_stArrayFreeze         : STArray -> STWorld -> {Tuple, STWorld}
prim_stArrayThaw           : Tuple -> STWorld -> {STArray, STWorld}
prim_stArrayCopy           : STArray -> Int -> STArray -> Int -> Int -> STWorld
                             -> STWorld
stArrayLength              : STArray -> Int                        -- pure
prim_stArrayFree           : STArray -> STWorld -> STWorld
prim_stClose               : STWorld -> a -> a
prim_stArrayExchange       : STArray -> Int -> a -> STWorld -> {a, STWorld}
prim_stArrayFreezeRange   : STArray -> Int -> Int -> STWorld -> {Tuple, STWorld}
prim_stArrayThawRange     : Tuple -> Int -> Int -> STWorld -> {STArray, STWorld}
stArraySame                : STArray -> STArray -> Bool            -- pure
```
]

== 9.9 Processes And Channels

#rules[
```
prim_spawn                 : (World -> World) -> World -> World
prim_chanNew               : World -> {Chan, World}
prim_chanSend              : Chan -> a -> World -> World        -- never blocks
prim_chanRecv              : Chan -> World -> {a, World}        -- parks
prim_chanTryRecv           : Chan -> World -> {Int, a, World}   -- flag 1/0
prim_clock                 : World -> {Int, World}              -- nanoseconds
prim_sleep                 : Int -> World -> World
```
]

A spawned process is a World chain of its own, started from a fresh World;
a message is sent in full normal form. The LambdaM library modules of the
manual's sections 14.6 to 14.11 show the operations in use.

= 10. Effects And The World

== 10.1 The World

An effect is a primitive operation that takes the World as its last operand
and returns the World, alone or as the last field of its result tuple
(section 9.5): `(app (op prim_putStr) (str "x\n") w)` is the World after the
write, `(app (op prim_getLine) w)` a tuple `{flag, line, world}`. The order
of effects is the order of the World chain, on every engine: an effect fires
when its World operand is a value, and that World is the result of the
effect before it. Nothing else orders effects.

`(world)` is the token at the start of a chain. A program mints it once,
in its main function, and passes it down; every effect of the program hangs
on that one chain.

== 10.2 The Entry

The main function is a value (section 8.1), so an effectful program applies
its action to the World itself:

#rules[
```
(func Ex.Hello.main (app (call Ex.Hello.run) (world)))
(func Ex.Hello.run (lam (w0) ...))
```
]

Two precedents. The Idris backend writes `__IdrisEntry.main` as
`(app (call PrimIO.unsafePerformIO) (call X.main))` over its own
`PrimIO.unsafeCreateWorld = (lam (f) (app f (world)))`
(`docs/Idris2-to-LambdaBase.md` §4.7). The LambdaM compiler rewrites a
`main : IO t` at load time into the one World mint
(`LambdaMachine/Transform/RunMain.idr :: runMainTm`), which the lowering
turns into the same shape: the `IO` constructor taken apart, its action
applied to `(world)`, the result's value selected.

The World must come from a parameter, not from a closed term the program
shares: on engine `Matrima` a function without parameters is evaluated once
(section 8.4), so `(func Ex.once (app (op prim_putStr) (str "x") (world)))`
prints `x` once however many times it is called, while
`(lam (w) (app (op prim_putStr) (str "x") w))` prints it once per World it
is given.

== 10.3 Demanding An Effect

An effect fires when something demands its World. The last effect of a
program, whose World no later effect reads, is demanded only if the value of
main depends on it; a program that computes its value from pure data and
drops the World never runs that effect on engine `Matrima`. The way to
demand it is the forcing of an injection (section 6.5): wrap the World in a
constructor and take it apart.

#rules[
```
(case (inj Ex.Hello.Done 0 (tuple w2))
  (alt Ex.Hello.Done d (str "done")))
```
]

A `tuple` does not do this, since tuples are lazy; the Idris backend's
`__Idris.Box` is the same device (`docs/Idris2-to-LambdaBase.md` §4.7,
"Forcing a value: the box").

== 10.4 Linearity

A World is used once. Two effects reading one World are ordered by nothing:
the engines may perform them in any order, once, or not as the program
meant. The LambdaM
compiler checks this for LambdaM programs (`LambdaMachine/CheckWorld.idr`);
for a `.lbs` program nothing checks it, and a binding guarantees it.
Dropping a World is allowed; the last one of a program is always dropped.

#statement[
*Linear World.* Every World value a binding emits is consumed by exactly one
effect or returned, except the last one of a chain, which is dropped. The
World of a chain is a parameter of the functions that extend it, never a
closed term. The engines do not check this.
]

== 10.5 Refusals

The stores of section 9.7 and 9.8 and the processes of section 9.9 run on
engine `Matrima` only (section 8.2); there, an IOArray and an ST region may
hold no World in a stored value, and a message may carry none -- the LambdaM
compiler checks that too, the `.lbs` route does not.

== 10.6 Stores, Regions, Processes

An IOArray is a handle in the World chain; its operations are effects like
any other. An ST region has a token of its own: `(op prim_stWorld)` mints
it, the `prim_stArray*` operations thread it, and
`(app (op prim_stClose) token value)` ends the region, frees what it left
and returns the value, so
a region is a pure function from the outside. A process is a World chain of
its own: `(app (op prim_spawn) action w)` starts `action` on a fresh World
and returns the parent's; channels carry messages between chains. The
operations are section 9.7 to 9.9.

= 11. Derived Forms

LambdaBase has no `let`, no `if`, no characters, no booleans, no lists, no
records, no arrays and no laziness. A binding writes them as follows; the
LambdaM lowering writes the same forms (`--emitLB` shows them, section 13).

== 11.1 Let

A local binding is an applied lambda: `let x = e in b` is

#rules[
```
(app (lam (x) b) e)
```
]

Several bindings nest. The argument `e` is shared under call-by-need on
engine `Matrima` and evaluated at once on `Lambda`.

== 11.2 If And Booleans

`if c then t else e` is a `case` on the boolean `c`, false first:

#rules[
```
(case c (alt Data.Bool.False f e) (alt Data.Bool.True t t))
```
]

A boolean value is the constructor of index 0 or 1 with an empty payload
(section 7.3): `(inj Data.Bool.True 1 (tuple))`. A boolean stored as a
machine integer is turned back into one with `(app (op eqInt) b (int 1))`.

== 11.3 Characters

A character is its code point as a machine integer: `(int 65)` for `A`.
`strFromCodePoint` and `codePointAt` convert (section 9.3); a character
compares with `eqInt`.

== 11.4 Unit, Options, Lists

The unit value is `(tuple)`. An option is a type of two constructors
(`Data.Maybe.Just` 0 with one field, `Data.Maybe.Nothing` 1 with none, in
the LambdaM numbering). A list is `Cons` with two fields and `Nil` with
none, in the namespace and numbering the binding chooses:

#rules[
```
(inj Ex.Seq.Cons 0 (tuple (int 1) (inj Ex.Seq.Nil 1 (tuple))))
```
]

== 11.5 Records

A record is a tuple, read with selectors, or a one-constructor injection,
read with a one-alternative `case`; the injection forces its fields when it
is built (section 6.5), the tuple does not.

== 11.6 Arrays

An array is a tuple indexed at run time by the operations of section 9.6,
0-based, at most 65534 fields; `tupleNew` makes one, `tupleSet` is a
functional update, `tupleGet` reads. A mutable array is a store (section
10.6).

== 11.7 Laziness

A delayed term is a function of the unit, forced by applying it:

#rules[
```
(lam (u) e)             delay e
(app l (tuple))         force l
```
]

This is not memoised: every force of `(lam (u) e)` evaluates `e` again. The
LambdaM lowering writes `Delay e` as `(app (call Internal.Lazy.delay) e)`
with `delay = (lam (x u) x)`, so `e` is an argument and is shared under
call-by-need (`LambdaMachine/Transform/EliminateLazy.idr`); a binding that
wants a thunk evaluated once writes the same.

== 11.8 Strings

A string is a value, not a list of characters; `Data.String` of the LambdaM
library builds lists, substrings and comparisons on the operations of
section 9.3, and a binding carries its own helpers (the Idris backend's
`__Idris.unpackOnto` and `__Idris.concatStrings`).

== 11.9 Recursion

A function calls itself, or another one, with `(call f)`; the table resolves
the call at run time, and forward references, self-recursion and mutual
recursion need nothing more (section 6.1). This is the form the Idris
backend writes.

The LambdaM lowering writes a recursive function of `k` parameters through
the recursion primitive, with the function's own name as the self
parameter (the one place a function's name is a variable, section 5):

#rules[
```
(func Ex.Rec.sumUpY
  (app (y 2)
    (lam (Ex.Rec.sumUpY n)
      ... (app Ex.Rec.sumUpY (app (op subInt) n (int 1))) ...)))
```
]

The mutual blocks of a LambdaM program are lowered to calls between their
members in the form `--emitLB` writes, so both producers meet an endpoint in
the same shape.

= 12. Lines For The Endpoint

A program may carry lines for the endpoint that runs it: comment lines of the
file that hold `;`, optional spaces, `%autopar`, a space and a text
(`Massimult/Hints.idr :: pragmaLines`). The lines may stand anywhere in the
file, before `(lambdabase` included; they belong to the whole program, the
entry file's lines first, then its imports' in load order
(`LambdaBase/LoadFile.idr`). The client does not interpret them: it sends
them with the program, and `--hint TEXT` adds one from the command line.
Engine `Lambda` reads none.

What such a line says is no part of the language. It is an endpoint's own
matter; no program needs one, and the value of a total program does not
depend on any.

The writer keeps them: `--emitLB` writes the lines of the source, the
`-- %autopar` lines of a LambdaM source among them, at the head of the file.

= 13. Compilation Pipeline And Tools

== 13.1 The Steps

The lowering of a LambdaM program ends where a `.lbs` file begins
(`Massimult/Pipeline.idr :: compileToLambdaBase`):

#rules[
```
1    unliterate              number literals become constructors of their type
1.7  eliminateLazy           Lazy, Delay and Force become functions of the unit
2    removePatterns          patterns become cases and selections
3    removeUnused            what main does not reach goes
4    setConstructorIndexes   every constructor gets its index
6    removeRecursion         recursion through the Y primitive, or by name
6b   toLambdaBaseProgram     the named functions of the program
```
]

A loaded `.lbs` program enters after these steps. Engine `Lambda` takes
main's body from the table (step 8, `toLambdaBase`) and evaluates it; an
endpoint takes the whole table and has steps of its own. The value is read
back by steps 15 and 16 (`normalizeLambda`, `toLambdaMachine`); step 18,
which reads numbers back by their LambdaM types, has nothing to read for a
`.lbs` program and does not run (section 8.6).

== 13.2 The Command Line

The options that matter for a `.lbs` file (`--help` has them all):

#rules[
```
LambdaMachine [-l ROOT] [-n ENGINE] [-t] [--emitLB DIR] [--keepModule M]
              [--endpoint PROGRAM] [--threads N] [--profile NAME]
              [--hint TEXT] [--limit KEY=N] FILE.lbs
```
]

`-l ROOT` is the library root of section 4.4; `-n` the engine, `Lambda` or
`Matrima`; `-t` evaluates main, prints the value and exits (exit code 1 when
the file does not load or the evaluation fails). The suffix selects the
loader, so the extension is written. For engine `Matrima`, `--endpoint`
names the endpoint's program (section 13.4), `--threads` asks for its
workers, `--profile` for one of its profiles, and `--limit` says what the run
may take at most.

`--emitLB DIR` writes the loaded program as one format 2 file
`DIR/<main module>.lbs` (`Main.idr :: emitLB`,
`LambdaBase/SExp.idr :: writeLBModule`): for a LambdaM program the program
after steps 1 to 6b, all
modules flattened into one, no imports; for a `.lbs` program the merged
program as loaded. Names holding a delimiter are written as strings, a
`Y`-shaped recursion as the lowering made it; comments are not kept, the
lines for the endpoint are (section 12). `--keepModule M` keeps a module whole in the
written program, where otherwise only what main reaches is written. The
file loads again.

#note[
`--emitLB` on a LambdaM program is the quickest way to see how the compiler
writes any construct a binding has to produce: write the construct in a
`.lm` file and read the file the option writes.
]

== 13.3 The REPL

`:l FILE.lbs` loads a file (the extension is required: a bare name is
taken for a `.lm` file); `:r` reloads it, `:n ENGINE` switches the engine
and reloads. `:e` evaluates main (`:e expr` answers
`a LambdaBase source evaluates its main only`), `:c` compiles without
running. `:d b` shows the
LambdaBase program as the pretty-printer writes it
(`LambdaBase/Pretty.idr`: `\ x . body`, `Y2`, `{a, b}`, `'1` for a selector,
`Inj C {..}`, `case s of C x => .. | ..`; not readable by the loader);
`:d br` the value read back. `:u tolambdabase` runs the program through that
step and shows it.

== 13.4 A Job And Its Value

For engine `Matrima` the client sends the program to an endpoint as a job: a
directory with `options.json` and `program.lbs`, the merged program as one
format 2 module with every function on one line (`Massimult/Job.idr`,
`LambdaBase/SExp.idr :: writeLBModuleFlat`). The result is `result.json`
and, for a run that ended with a value, `value.lbs`: one term on one line,
main's normal form. A value is written with the forms of section 6 that data
needs -- `inj`, `tuple`, `int`, `double`, `str` -- and three that only a
value has:

#rules[
```
(double-bits HEX)     a double by the 16 hex digits of its bits: a NaN or an
                      infinity, which have no numeral
(handle KIND N)       a port, a socket or a channel of the run; KIND is
                      port, socket or chan
(hole <function>)     in the place of a function
```
]

`LambdaBase/SExp.idr :: writeTerm` and `readTerm` write and read a value; the
reader takes `(double-bits HEX)` in a program too. `tests/endpoint` shows a
job and its result as they are written, and the README says how the client
finds an endpoint.

= 14. Libraries

There is no LambdaBase standard library. The LambdaM library is not
available as `.lbs` modules, and a binding ships its runtime -- its number
tower, its lists, its string helpers, its World mint -- in its own files:
the Idris backend inlines every helper into the one file it writes
(`__Idris.*`), a binding that writes format 2 may keep them in modules of
their own and import them (section 4.4). `<root>/LambdaB/` and
`<root>/LambdaB/StdLib/` are the places the loader searches for shared
modules. Section 17 proposes the library.

= 15. Writing A Binding

The checklist of a binding, each item with the section that states the
rule.

- *The file.* Format 2 (section 4.1); one entry module whose main function
  is `NS.main` (4.3); runtime modules imported by name, found beside the
  entry file or under `LambdaB/` of the root (4.4); qualified function
  names, every call to a function the program defines, no function defined
  twice (4.5); every body closed (4.6).
- *Constructs.* The table below maps the constructs of a typical
  intermediate representation to the forms of section 6.
- *Data.* One numbering per type, used in every injection and every case
  (7.1); booleans false 0, true 1 (7.3); payloads always tuples
  (6.5); a case with one alternative per index, in order (6.6).
- *Recursion.* `(call f)` for every reference to a function of the table,
  the `Y` form only where a local recursion cannot be lifted (11.9).
- *Effects.* The World minted once, in main (10.2); threaded as a parameter
  through every effect, each World used once (10.4); the last effect
  demanded through an injection (10.3); no store, region or process outside
  engine `Matrima` (8.2).
- *Names.* Out of the reserved shapes (5).
- *Testing.* `Lambda` first: a free variable, a case on a datum, an unforced
  effect and a type error show there as `ERROR:` lines (8.2); then engine
  `Matrima` at an endpoint; the same value on both.
  `tests/roundtrip_idris_lambdabase/run` is the scheme the Idris route uses.

#table(
  columns: (1.1fr, 2.2fr, 0.5fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [construct], [LambdaBase form], [section],
  [variable], [`x`], [6.1],
  [global function], [`(call NS.f)`], [6.1],
  [lambda], [`(lam (x y) body)`], [6.2],
  [application], [`(app f a b)`], [6.2],
  [let], [`(app (lam (x) body) e)`], [11.1],
  [local recursion], [`(app (y n+1) (lam (f x1 .. xn) body))`, or lifted], [11.9],
  [constructor], [`(inj NS.C k (tuple a b))`], [6.5],
  [case], [`(case s (alt NS.C x e) ...)`, every index, in order], [6.6],
  [field], [`(app (sel i) x)`, from 1], [6.4],
  [integer, character], [`(int n)`, the code point], [6.7, 11.3],
  [double, string], [`(double d)`, `(str "...")`], [6.7],
  [boolean], [index 0 false, 1 true; a comparison's case], [7.3],
  [unit, tuple, record], [`(tuple)`, `(tuple a b)`, or an injection], [7.2, 11.5],
  [array], [a tuple and the tuple operations], [11.6],
  [lazy value], [`(lam (u) e)`; forced by `(app l (tuple))`], [11.7],
  [error], [`(app (op error) (str "msg"))`], [9.4],
  [effect], [`(app (op prim_...) args w)`, the World last], [10.1],
  [entry], [`(func NS.main (app (call NS.run) (world)))`], [10.2],
)

#note[
The pitfalls met on the Idris route: a recursive call built as a thunk
rather than an active call is evaluated where it stands, so the parallelism
of a translation depends on the shape of its calls
(`docs/Idris2-to-LambdaBase.md` §4.3); and an endpoint may evaluate a closed
program before the run it reports, so the figures of a closed benchmark can
be zero: a timed program takes its size from something it reads.
]

= 16. Examples

Each example is a complete file. The results are those of engine `Lambda`
and of engine `Matrima` at an endpoint; where they differ, the text says so.

== 16.1 One Plus One

#rules[
```
; 1 + 1 on the machine integer
(lambdabase 2
  (module Ex.OnePlusOne)
  (main Ex.OnePlusOne.main)
  (func Ex.OnePlusOne.main (app (op plusInt) (int 1) (int 1))))
```
]

The value is `2` on every engine. The same program as the Idris 2 backend
writes it, in format 1, is `tests/roundtrip_idris_lambdabase/OnePlusOne.lbs`:
its entry is `__IdrisEntry.main`, it carries the backend's `PrimIO`
helpers, and its value is the binary number `O U`, since the Idris program
adds on the ported `BinPos` type.

== 16.2 A Type And Its Case

#rules[
```
; a type of two constructors, numbered by this program: Circle 0, Rect 1
(lambdabase 2
  (module Ex.Shape)
  (main Ex.Shape.main)
  (func Ex.Shape.area
    (lam (s)
      (case s
        (alt Ex.Shape.Circle c
          (app (op mulInt) (int 3)
            (app (op mulInt) (app (sel 1) c) (app (sel 1) c))))
        (alt Ex.Shape.Rect r
          (app (op mulInt) (app (sel 1) r) (app (sel 2) r))))))
  (func Ex.Shape.main
    (app (op plusInt)
      (app (call Ex.Shape.area) (inj Ex.Shape.Circle 0 (tuple (int 2))))
      (app (call Ex.Shape.area)
        (inj Ex.Shape.Rect 1 (tuple (int 3) (int 4)))))))
```
]

The value is `24` (twelve and twelve). The readback names constructors
where it can:

#rules[
```
; how a result prints: constructors built at run time and a constant one
(lambdabase 2
  (module Ex.Readback)
  (main Ex.Readback.main)
  (func Ex.Readback.just (lam (x) (inj Data.Maybe.Just 0 (tuple x))))
  (func Ex.Readback.none (lam (u) (inj Data.Maybe.Nothing 1 (tuple))))
  (func Ex.Readback.main
    (tuple (app (call Ex.Readback.just) (int 5))
           (app (call Ex.Readback.none) (tuple))
           (inj Data.Maybe.Just 0 (tuple (str "five"))))))
```
]

The value is `{Just 5, Nothing, Just "five"}` on `Lambda`. From an endpoint
the first field may come back as `inj0 5`: a constructor the machine built
at run time carries no name (section 8.6).

== 16.3 Recursion, Both Ways

#rules[
```
; recursion by name (sumUp) and by the Y primitive (sumUpY)
(lambdabase 2
  (module Ex.Rec)
  (main Ex.Rec.main)
  (func Ex.Rec.sumUp
    (lam (n)
      (case (app (op eqInt) n (int 0))
        (alt Data.Bool.False f
          (app (op plusInt) n
            (app (call Ex.Rec.sumUp) (app (op subInt) n (int 1)))))
        (alt Data.Bool.True t (int 0)))))
  (func Ex.Rec.sumUpY
    (app (y 2)
      (lam (Ex.Rec.sumUpY n)
        (case (app (op eqInt) n (int 0))
          (alt Data.Bool.False f
            (app (op plusInt) n
              (app Ex.Rec.sumUpY (app (op subInt) n (int 1)))))
          (alt Data.Bool.True t (int 0))))))
  (func Ex.Rec.main
    (app (op plusInt)
      (app (call Ex.Rec.sumUp) (int 10))
      (app (call Ex.Rec.sumUpY) (int 10)))))
```
]

The value is `110` on both engines.

== 16.4 Effects In Order

#rules[
```
; two effects in order: the World minted in main, threaded, and demanded
(lambdabase 2
  (module Ex.Hello)
  (main Ex.Hello.main)
  (func Ex.Hello.main (app (call Ex.Hello.run) (world)))
  (func Ex.Hello.run
    (lam (w0)
      (app (lam (w1)
             (app (lam (w2)
                    (case (inj Ex.Hello.Done 0 (tuple w2))
                      (alt Ex.Hello.Done d (str "done"))))
                  (app (op prim_putStr) (str "two\n") w1)))
           (app (op prim_putStr) (str "one\n") w0)))))
```
]

Both engines print `one`, then `two`, then the value `"done"`. The two
`let`s thread the World; the injection at the end demands `w2`, and with it
both writes. Without it the value `"done"` needs no World, and engine
`Matrima` prints nothing.

== 16.5 A Library Module

Three files: the entry, a module beside it, and one under the library root.

#rules[
```
demo/Main.lbs
demo/Demo/Util.lbs
demo/root/LambdaB/StdLib/Lib/Nat.lbs
```
]

#rules[
```
(lambdabase 2
  (module Demo.Main)
  (import Demo.Util)
  (import Lib.Nat)
  (main Demo.Main.main)
  (func Demo.Main.main
    (app (call Demo.Util.twice) (call Lib.Nat.succ) (int 3))))
```
]

#rules[
```
(lambdabase 2
  (module Demo.Util)
  (func Demo.Util.twice (lam (f x) (app f (app f x)))))
```
]

#rules[
```
(lambdabase 2
  (module Lib.Nat)
  (func Lib.Nat.succ (lam (n) (app (op plusInt) n (int 1)))))
```
]

From `demo/`, `LambdaMachine -l root -t -n Lambda Main.lbs` prints `5`;
from any other directory, `-l demo/root` and the path of `Main.lbs` do the
same, since the imports resolve against the entry file's directory and the
root given. The pool `tests/lambdabase_loader` is this layout with every
error of section 4 beside it.

== 16.6 Strictness

#rules[
```
; an argument nobody needs: a lazy engine never evaluates it
(lambdabase 2
  (module Ex.Strict)
  (main Ex.Strict.main)
  (func Ex.Strict.main
    (app (lam (x) (int 1)) (app (op error) (str "boom")))))
```
]

The value is `1` on engine `Matrima`;
`Lambda` evaluates the argument first and ends with
`ERROR: applyVal: error: boom` (section 8.3).

== 16.7 The Loader's Errors

The pool `tests/lambdabase_loader` pins the six, each followed by
`No compiler state found` and an exit code of 1:

#rules[
```
MissingModule: Module Loader.Nowhere not found; searched: Loader/Nowhere.lbs,
  StdLib/Loader/Nowhere.lbs, root/LambdaB/Loader/Nowhere.lbs,
  root/LambdaB/StdLib/Loader/Nowhere.lbs
CyclicDependency: Loader.CycA
LoadError: Dup.lbs: functions defined twice: [Loader.Util.twice]
LoadError: imported module Loader.HasMain declares a main (Loader/HasMain.lbs)
ParseError: Undefined.lbs: line 6: call to undefined function Loader.Util.thrice
LoadError: NoMain.lbs: no (main NAME): the main function Loader.NoMain.main
  is not declared
```
]

(The first and the last message are one line each; they are wrapped here.)

= 17. Towards The Next Version

This section is a design, dated 2026-11-30, and nothing in it is
implemented: sections 1 to 16 describe the language, this one what it
lacks for a binding and how the lack could be removed. Each proposal gives
its motivation in the terms of the sections above, the forms, their
meaning, what in the toolchain changes, and what stays open. The proposals
build on each other in the order given.

== 17.1 P1: Declared Data Types And Checked Cases

*Motivation.* A type is a numbering no file states (section 7.1): a
binding must repeat the numbering in every injection and every case, the
loader checks none of it (section 4.6), a mistake surfaces as a wrong
value or an error far from its cause, and an endpoint returns `inj0` for
what the program called `Just` (section 8.6).

*Forms.* A module may declare types; a `case` may name its alternatives
and carry a default:

#statement[
```
item   ::= ... | (data NAME (NAME N) ...)      a type and its constructors
                                               with their arities, numbered
                                               by position from 0
term   ::= ... | (case term (alt TAG NAME term) ... [(else NAME term)])
```
]

*Meaning.* A declared constructor has the index its position gives; an
`inj` of a declared name must carry that index and a payload of the
declared arity, a `case` whose alternatives name declared constructors of
one type is reordered by index, its `else` alternative expanded over the
indices it does not list, and refused if it lists a constructor of another
type. Undeclared constructors keep today's meaning, so a program without
`data` forms is unchanged, and the Idris backend's output loads as it is.
The value carries the index as before; the client maps it back to
the declared name of the type the scrutinee was declared with, so the
printed result names every constructor the program declared.

*Changes.* The reader (`LambdaBase/SExp.idr`: the `data` item, the `else`
alternative, the reordering); the loader (a constructor table merged like
the function table, the four checks: closedness of every function, one
index and arity per declared name, payload arities at `inj` and at the
alternatives, case completeness without `else`), with error texts in the
style of section 4; `LBModule` and `LBLoaded` grow the table; the writer
writes the declarations the lowering knows from the LambdaM data
declarations, so `--emitLB` output declares its types; the readback
names the constructors of a declared type. The specs gain the `data` item
in `docs/lambdabase-toolchain-concept` §3 and this manual's sections 4, 6
and 7.

*Open.* Whether a declared type may be split across modules (no, by this
proposal: one `data` form per type, in one module); whether the loader
refuses a program that mixes declared and undeclared constructors in one
`case` (yes); whether the arity check applies to the `Y`-shaped output of
the lowering (it does, since the payload shapes are the same).

== 17.2 P2: One Format, Binding Sugar

*Motivation.* Two formats are read and the backend still writes the older
one (section 4.2); the forms a binding needs most often -- a local binding,
a local recursion, a delayed value -- have no form of their own and are
written as applications that the reader cannot tell from any other
(section 11), so a thunk written as a lambda is not memoised (section
11.7).

*Forms.* Format 2 becomes the only format written; the reader accepts
format 1 for a transition and refuses it afterwards. Four reader-level
forms, lowered by the reader to today's core:

#statement[
```
term ::= ... | (let ((NAME term) ...) term)     -> nested (app (lam ..) ..)
             | (letrec ((NAME (lam ...)) ...) term)
                                                -> (y n+1) per binding, or
                                                   lifting to the table
             | (delay term)             -> (app (call Internal.Lazy.delay) term)
             | (force term)                     -> (app term (tuple))
```
]

*Meaning.* `let` binds in sequence, each binding seeing the ones above it;
`letrec` binds functions that may refer to each other and to themselves, in
the `Y` shape of section 11.9; `delay` makes a
thunk the engines evaluate at most once (the lowering's own form, section
11.7), `force` applies it. The writer writes the four forms back where it
can recognise them.
The Idris backend writes format 2 with a `module` form named after its
entry module, and `let` and `delay` for `NmLet` and `NmDelay`
(`docs/Idris2-to-LambdaBase.md` §4.3).

*Changes.* The reader and the writer (`LambdaBase/SExp.idr`), the
`Internal.Lazy.delay` function added to the table by the loader when a
`delay` occurs, as `LambdaMachine/Transform/EliminateLazy.idr` adds it to a LambdaM program; the
backend's printer (`idris_backend/named_ir_dump/src/ToLambdaBase.idr`); the
golden files of `tests/roundtrip_idris_lambdabase` regenerated; `--emitLB` writing one file per module with its imports, the
open item of `docs/lambdabase-toolchain-concept` §8, which this manual's
section 13 then describes as the default.

*Open.* Whether `letrec` lifts to the table (new names, visible in
reports) or stays local through `(y n)` (no new names); the date after which format 1
is refused; whether `(char N)` is worth a form (no: a code point stays an
integer, section 11.3).

== 17.3 P3: An Effectful Entry Convention

*Motivation.* An effectful program mints the World itself and nothing
checks that it does so once, or threads it linearly (section 10.4): the two
properties the LambdaM compiler guarantees for its programs
(`LambdaMachine/CheckWorld.idr`) are the binding's responsibility on the
`.lbs` route, and a mistake is an effect performed twice, once, or not at
all.

*Forms.*

#statement[
```
item   ::= ... | (main-io NAME)      the entry: a function of the World that
                                     returns (tuple value World)
```
]

*Meaning.* With `(main-io NAME)` the program's value is the first field of
the tuple `NAME` returns when applied to the World the client mints
(`LambdaMachine/Transform/RunMain.idr :: runMainTm` does the same for a
LambdaM `main : IO t`); `(world)` is then refused in the file, so a program
has one chain by construction. A linearity check over LambdaBase refuses a
`lam` or `alt` variable bound to a World value and used twice, a World
stored in a store or sent in a message, with the texts of the LambdaM
check (`World w is used 2 times`): the check needs no types, since a World
is recognisable as the result of an effect, a `world` form or a parameter
the chain enters through, and it runs after the loader on the merged
program.

*Changes.* The reader and the loader (the item, the refusal of `world`
under it); the loaded state wrapping the entry as
`runMainTm` does; a `CheckWorldLB` pass over `LBTm` modelled on
`CheckWorld.idr`; the Idris backend emitting `(main-io X.main)` over its
`%%runtime` entry; this manual's section 10.

*Open.* Whether a `(main NAME)` program that writes `(world)` stays
allowed beside `main-io` (yes, for a transition; the check then applies
to it as well), and whether the check is a warning or a refusal in its
first version.

== 17.4 P4: A LambdaBase Standard Library

*Motivation.* Every binding carries its own number tower, lists and
helpers (section 14), and a port of a LambdaM program to another language
reproduces LambdaM's number types clause by clause.

*Forms.* None new: `LambdaB/StdLib/` under the repository root holds the
LambdaM library emitted module by module -- `Num.Nat`, `Num.BinPos`,
`Num.BinNat`, `Num.BinInt`, `Data.Bool`, `Data.List`, `Data.Maybe`,
`Data.String`, `Control.PrimIO`, the stores and the processes -- as format
2 files with their imports and their `data` declarations (P1), written by
`--emitLB` per module (P2) from the `.lm` sources, and regenerated by a
`make` target that diffs the result against the tree.

*Meaning.* A binding imports `Num.BinNat` or `Data.List` and gets the
library's numbering, names and functions; a result on the library's types
prints by name on every engine; a port that keeps its own types declares
them as before.

*Changes.* Beyond P1 and P2: the loader's `StdLib`
search already in place (section 4.4); `tests/lambdabase_loader` gaining a
program on the library; the Idris backend given the choice to emit calls
into the library instead of its inline `__Idris.*` helpers where a
function corresponds; the manual's section 14 rewritten.

*Open.* Which modules the first version emits (the number tower, the four
data modules and `Control.PrimIO`); whether the library is checked in or
generated at build time (checked in, so that a binding needs no LambdaM
sources); how a binary number type of the Idris route relates to `Num.BinNat`
(a second family until the port imports the library).

== 17.5 Open Items Outside The Proposals

- The double reader's sign (section 6.7) and the absence of an infinity
  and a NaN literal: a reader of the numerals the spec's §6 defines.
- The `hole` form (section 6.10), of no use to a binding and refused by an
  endpoint: drop it from the format, or keep it for the REPL alone.
- A language server for `.lbs` files (`docs/lambdabase-toolchain-concept`
  §8).
- The Idris backend's `Integer` as a wrapping machine integer
  (`docs/Idris2-to-LambdaBase.md` §8); with P4 it maps to `Num.BinInt`.

#v(0.5em)
#line(length: 100%, stroke: 0.4pt + luma(200))
#v(0.3em)
#text(size: 9pt)[Companions: `docs/lambdam-language-manual` (the source
language), `docs/lambdabase-toolchain-concept` (the design of the loader and
the benchmark column), `docs/Idris2-to-LambdaBase.md` (the Idris 2 backend,
a binding in use),
`docs/specs/primitive-semantics-spec` (the operations),
`docs/massimult-operation-manual`
(the client and its options).]
