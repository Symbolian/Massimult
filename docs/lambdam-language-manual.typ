#set document(
  title: "LambdaM Language Manual",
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
      LambdaM Language Manual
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
#let doc-title = [LambdaM Language Manual]
#let doc-subtitle = [a report on the language accepted by the repository]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-12-24]),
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


This report gives a description of LambdaM (or Lambda Machine), 
the typed functional machine language used by Massimult.

The report follows the style of a language report: it separates lexical
matters, syntax, static semantics, derived forms, and the standard library.
The implementation in `src/LambdaMachine/Lang.idr`,
`src/LambdaMachine/Parser.idr`, and the transformations in
`src/LambdaMachine/Transform/` are the authority for this document. The
overview in section III of "Massimult: A Novel Parallel CPU Architecture
Based on Combinator Reduction" is used as historical and explanatory
background, but that paper is not fully current. In particular, the present
LambdaBase is no longer accurately described as a Scott-encoding-only
intermediate language; it has explicit products, sums, cases, injections,
selectors and recursion primitives. Its own report is
`docs/lambdabase-language-manual`.

= 1. Overview

LambdaM is a small, strict-on-syntax, non-strict-in-spirit, functional
language. It is intended as a compiler target and as a practical source
language for experiments with parallel combinator reduction. A LambdaM
program consists of modules. A module contains imports, algebraic data type
declarations, function declarations, optional type annotations, optional
`using` declarations, and optional `mutual` blocks.

The core of the language is the Hindley-Milner typed lambda calculus with:

- algebraic data types,
- pattern matching in function clauses and `case`,
- local recursive bindings with `let`,
- anonymous functions,
- tuples and arrays,
- integer, string, crash, and world literals,
- holes,
- `if` as a derived form over `Data.Bool.Bool`,
- `do` notation as a derived form over `bind`,
- idiom brackets as a derived form over `pure` and `ap`.

There are no type classes. Overloaded-looking names and numeric literals are
resolved by qualification and `using` declarations.

= 2. Notation

In grammar fragments, `...` denotes repetition, square brackets denote an
optional part, and alternatives are separated by `|`. Identifiers beginning
with lowercase letters are written as `var`. Identifiers beginning with
uppercase letters are written as `Con` or `Type`.

The implementation uses indentation to delimit blocks. In the grammar below,
indented subforms must begin in the same column and must be indented farther
than their parent form.

= 3. Lexical Structure

Whitespace separates tokens except where tokens are already delimited by
punctuation. A line comment begins with `--` and extends to the end of the
line.

Identifiers have an alphabetic or underscore initial character, followed by
letters, digits, underscores, or apostrophes. A lowercase identifier starts
with a lowercase letter or `_`; an uppercase identifier starts with an
uppercase letter.

The reserved words are:

#rules[
```
data let in where do using if then else case of import module mutual
```
]

The punctuation and symbolic tokens include:

#rules[
```
, ; . : ( ) < > { } [ ] = | \ * ' - / # ! $
=> -> <- #[ [| |]
```
]

Integer literals are unsigned decimal numerals. Double literals require
digits on both sides of a decimal point and allow an exponent (`3.14`,
`1.5e-3`). String literals are double-quoted; the escape set is `\\` `\"`
`\n` `\t` (any other backslash sequence is a parse error), and any raw
character except `"` may appear. The primitive-operation names (`plusInt`,
`strAppend`, `error`, ...) are reserved words. Section 8 defines the
primitive types and their operations. Holes begin with `?`, for example `?x`.

= 4. Programs And Modules

A source file is a module.

#rules[
```
module Module.Name
import Imported.Module
...
declaration
...
```
]

The `module` declaration is required. Imports refer to `.lm` files. If
`import Data.List` appears, the loader tries, in order, `Data/List.lm` and
`StdLib/Data/List.lm` relative to the main program's base directory (its path
minus the segments of its module name), then `<root>/LambdaM/Data/List.lm` and
`<root>/LambdaM/StdLib/Data/List.lm`, where `<root>` is the `-l` option, else
`$MASSIMULT_PATH`, else the current directory. The first existing file wins, so
a program-local module shadows the standard library; the error for a missing
module lists every path searched.

The program entry point is the top-level function `main` of the main module.
Imported modules are loaded and sorted before type checking. Cyclic module
dependencies are rejected.

= 5. Names And Qualification

Each module forms a namespace. A name may be written either unqualified:

#rules[
```
map
List
Cons
```
]

or qualified by module path:

#rules[
```
Data.List.map
Data.List.List
Data.List.Cons
```
]

Unqualified global names must be found unambiguously among the current module
and its imports, unless a `using` declaration supplies a disambiguation
context. Local variables introduced by patterns, lambdas, `let`, or `do`
binders shadow global names.

Qualified local variables are illegal. Type names and constructor names in
user declarations are also declared unqualified and are qualified by the
current module during loading.

= 6. Declarations

== 6.1 Data Declarations

An algebraic data type declaration has the form:

#rules[
```
data Type a ... = Constructor type ... | Constructor type ... | ...
```
]

The type name and constructor names begin with uppercase letters. Type
variables begin with lowercase letters.

Examples:

#rules[
```
data Bool = True | False

data Maybe a = Nothing | Just a

data List a = Cons a (List a) | Nil
```
]

A constructor may take zero or more fields. Recursive and polymorphic data
types are allowed.

== 6.2 Function Declarations

A function declaration has the form:

#rules[
```
name pattern ... = expression
```
]

An optional type declaration may immediately precede the defining clause:

#rules[
```
name : type
name pattern ... = expression
```
]

Multiple clauses with the same name may be used for pattern matching:

#rules[
```
length : List a -> BinNat
length Nil = 0
length (Cons _ xs) = Num.BinNat.succ (length xs)
```
]

Clauses are checked and compiled as pattern matching definitions. The coverage
checker inserts internal crash clauses for missing cases, and warnings are
reported by the loader.

*Forward declarations.* A standalone type annotation without an immediately
following definition clause is a _forward declaration_:

#rules[
```
name : type
```
]

A forward declaration pre-installs the named function's type in the type
environment so that later definitions of the same name can be written in any
order within the module:

#rules[
```
-- Forward declaration: bar is declared before foo is defined.
bar : BinNat -> BinNat

foo : BinNat -> BinNat
foo x = bar (succ x)

bar x = x
```
]

The type scheme pre-installed by a forward declaration is used when the
corresponding `MkFunc` clause is type-checked, so no extra annotation is
needed on the defining clause.

If a forward declaration has no matching definition by the end of the module
the loader issues an `UnmatchedForwardDecl` warning. Forward declarations are
not allowed inside `mutual` blocks; use the inline `name : type` syntax there.

*Shadowing.* A module's own definition shadows an imported one of the same
name throughout the module, above its definition too. A use above the
definition therefore needs the forward declaration (or a `mutual` block);
without it the type checker reports the use before the definition and the
import it shadows.

== 6.3 Mutual Declarations

A `mutual` block contains function declarations that may refer to each other.

#rules[
```
mutual
  even Z = True
  even (S n) = odd n
  odd Z = False
  odd (S n) = even n
```
]

Within a `mutual` block each clause may carry an inline type annotation
immediately before it:

#rules[
```
mutual
  even : BinNat -> Bool
  even Z = True
  even (S n) = odd n
  odd : BinNat -> Bool
  odd Z = False
  odd (S n) = even n
```
]

Only function declarations are accepted inside a `mutual` block. `using`
declarations are not allowed there, and standalone forward declarations
(`name : type` without a following clause) are not accepted — use the
inline annotation form instead.

How a block compiles depends on the engine. For engine `Matrima`, which
resolves a call between functions at run time, the members stay separate
functions that call each other directly (a member that calls itself gets its own
fixed point); this is the form `--emitLB` writes. For engine `Lambda` the block
becomes one function with a selector argument that dispatches to the member, at
the cost of that dispatch per call.

== 6.4 Using Declarations

The `using` declaration is a declaration-level disambiguation and numeric
literal directive:

#rules[
```
using [ name, ... | PreferredNum ]
using [ name, ... ]
using [ | PreferredNum ]
```
]

`PreferredNum` is one of:

#rules[
```
Nat BinNat BinInt BinPos BinRat Ternary Int
```
]

At declaration level, `using` affects declarations that follow it in the same
module. The names in a `using` declaration are qualified during loading and
then added to the disambiguation context. A later entry for the same
unqualified name replaces the older one.

Examples:

#rules[
```
using [ | BinNat ]

main : BinNat
main = plus 1000 1000
```
]

#rules[
```
using [ Num.BinNat.plus | BinNat ]

main : BinNat
main = plus 1 1
```
]

The first example selects `BinNat` as the preferred representation for
integer literals after the declaration. The second also makes the unqualified
name `plus` refer to `Num.BinNat.plus`.

= 7. Types

Types are variables, type constructors, and function types.

#rules[
```
type = var
     | Type
     | Type type ...
     | type -> type
     | (type -> type)
     | (Type type ...)
```
]

Function arrows associate to the right:

#rules[
```
a -> b -> c
```
]

means:

#rules[
```
a -> (b -> c)
```
]

The implementation contains primitive kinds for:

#rules[
```
Num.Int.Int
Num.Double.Double
Num.Nat.Nat
Data.Bool.Bool
Data.String.String
Internal.Unit
Internal.Tuple
Internal.Array
Control.PrimIO.World
Internal.Lazy
```
]

Section 8 describes the primitive kinds `Num.Int.Int`, `Num.Double.Double`,
and `Data.String.String` together with their built-in operations.
`Internal.Lazy a`, written `Lazy a`, is the type of a suspended computation
(section 10.18).

Three syntactic sugar forms are available in type position:

#rules[
```
[a]       -- sugar for List a  (requires import Data.List)
{a, b}    -- sugar for Tuple a (Tuple b Unit)
#[a]      -- sugar for Array a
```
]

`[a]` desugars to `List a`. `{a, b, c}` desugars to the same right-nested
`Tuple` form described in section 10.7. `#[a]` desugars to `Array a`, the
homogeneous array of section 10.8: exactly one element type, since an array's
length is not part of its type.

Examples:

#rules[
```
length   : [a] -> BinNat
fst      : {a, b} -> a
swapPair : {a, b} -> {b, a}
```
]

Most source programs use the library types in `LambdaM/`, for example
`Num.Nat.Nat`, `Num.BinNat.BinNat`, `Data.Bool.Bool`, `Data.List.List`, and
`Data.Maybe.Maybe`.

= 8. Primitive Types And Functions

LambdaM has three machine-level primitive types with strict built-in
operations — `Num.Int.Int`, `Num.Double.Double`, `Data.String.String` — plus
the terminating `error` primitive and the six tuple operations that index the
homogeneous array `Array a` (section 8.7). The operation names are reserved words: they need no import,
cannot be shadowed, and are available in every module. Every operation forces
its arguments left to right before it fires; forcing is what sequences the
work, so `mulInt 0 e` still evaluates `e`. The one exception is the value a
tuple operation writes, which stays lazy (section 8.7).

Two rules hold throughout. First, primitive results are bit-exact across
the engines — a program produces the same value on engine `Lambda` and on
engine `Matrima`, and the test suite enforces this.
Second, "evaluation error" below means the computation terminates: an
endpoint reports the error by its name, engine `Lambda` ends with a message.

Comparisons return `Data.Bool.Bool`; a program that consumes a comparison
result must `import Data.Bool`.

== 8.1 Machine Integers: Num.Int.Int

`Int` is the 64-bit two's-complement machine integer. Arithmetic wraps
silently on overflow; the unbounded-exact alternative is `Num.BinInt`.
Integer literals become `Int` when the expected type says so (an annotation,
an `Int`-typed operation, or `using [ | Int]`). There are no negative
literals; write `subInt 0 n`.

#rules[
```
plusInt, subInt, mulInt      : Int -> Int -> Int    -- wrapping
quotInt                      : Int -> Int -> Int    -- truncates toward zero
remInt                       : Int -> Int -> Int    -- sign of the dividend
modInt                       : Int -> Int -> Int    -- divisor's sign (floored)
andInt, orInt, xorInt        : Int -> Int -> Int    -- on the 64-bit pattern
shiftLInt                    : Int -> Int -> Int    -- wrapping
shiftRInt                    : Int -> Int -> Int    -- arithmetic: sign fills
ushiftRInt                   : Int -> Int -> Int    -- logical: zeros fill
eqInt, neInt, ltInt, leInt, gtInt, geInt : Int -> Int -> Bool
intToDouble                  : Int -> Double        -- exact to 2^53,
                                                    --   rounded above
intToStr                     : Int -> String        -- plain decimal
strToInt                     : String -> Int
```
]

Division by zero is an evaluation error. A shift count (the second argument)
is clamped into [0, 64]: `shiftLInt 1 64` is 0, `shiftRInt (subInt 0 8) 64`
is -1, and a negative count shifts by 0.

`strToInt` reads a string as Idris's `cast` does: a decimal integer (an
optional sign, leading zeros allowed) is its value, wrapped to 64 bits like
arithmetic; a numeral with a point or an exponent (`6.6`, `-1.5e3`, `.5`)
and a ratio (`7/2`) truncate toward zero; a string that is no numeral
(`""`, `"abc"`, `" 1"`) is 0. Section 8.2 gives the numerals. Only an
infinite or NaN numeral (`+inf.0`, `1e400`) is an evaluation error, since it
has no integer.

== 8.2 Floating Point: Num.Double.Double

`Double` is IEEE-754 binary64 with native IEEE semantics. Literals require
digits on both sides of the dot and allow an exponent: `3.14`, `1.5e-3`,
`120.0e2` — but not `.5`, `3.`, or a leading minus. Integer literals never
become doubles; convert explicitly with `intToDouble`.

#rules[
```
plusDouble, subDouble, mulDouble, divDouble : Double -> Double -> Double
eqDouble, neDouble, ltDouble, leDouble,
  gtDouble, geDouble : Double -> Double -> Bool
sqrtDouble   : Double -> Double   -- correctly rounded (bit-exact everywhere)
floorDouble  : Double -> Double
ceilDouble   : Double -> Double
roundDouble  : Double -> Double   -- ties-to-even: roundDouble 2.5 = 2.0
truncDouble  : Double -> Double   -- toward zero
doubleToInt  : Double -> Int      -- truncates toward zero
intToDouble  : Int -> Double
doubleToStr  : Double -> String
strToDouble  : String -> Double
```
]

Arithmetic never errors: `divDouble 1.0 0.0` is `+inf.0`, `divDouble 0.0 0.0`
is `+nan.0`, and every comparison involving a NaN is `False`. `doubleToInt`
of a NaN, an infinity, or a value outside [-2^63, 2^63) is an evaluation
error. `sqrtDouble` of a negative number is `+nan.0` (a value, not an error).

Doubles print — via `doubleToStr` and in evaluation results — as the shortest
decimal that reads back to exactly the same double, in these forms:

#rules[
```
1500.0    1000000000.0        -- fixed while the magnitude is moderate
1.23e10   1e-4   6.02e23      -- exponent form otherwise (no + sign)
+inf.0    -inf.0   +nan.0   -0.0
5e-324|1                       -- subnormals carry an |N precision suffix
```
]

`strToDouble` reads a string as Idris's `cast` does, from these numerals:

#rules[
```
numeral  = sign? (digits ('.' digit*)? | '.' digits) exponent? width?
         | sign? digits '/' digits        -- a ratio
         | ('+' | '-') ('inf.0' | 'nan.0')
exponent = [eEsSfFdDlL] sign? digits      -- any marker means 'e'
width    = '|' digits                     -- a precision suffix, ignored
```
]

Parsing is correctly rounded, so `strToDouble (doubleToStr x)` is exactly
`x`. A string that is no numeral — one with whitespace, `_`, a hex prefix
or a leading `#` — is `0.0`, never an error. The primitive-semantics spec
(section 6) has the grammar in full.

== 8.3 Strings: Data.String.String

`String` is an immutable sequence of Unicode codepoints (stored as UTF-8).
Literals are double-quoted; the escape set is `\\`, `\"`, `\n`, `\t`, and any
other character after a backslash is a parse error. Any raw character except
`"` may appear directly.

All counts and indices are codepoints, never bytes. Counts come first, like
`Data.List.take`:

#rules[
```
strLength        : String -> Int
codePointAt      : Int -> String -> Int     -- error outside [0, strLength s)
strFromCodePoint : Int -> String            -- error on non-scalar values
strTake, strDrop : Int -> String -> String  -- clamp the count, never error
strAppend        : String -> String -> String
eqStr, neStr, ltStr, leStr, gtStr, geStr : String -> String -> Bool
intToStr, strToInt, doubleToStr, strToDouble   -- see 8.1 and 8.2
```
]

Comparisons are codepoint-lexicographic — a total order, independent of any
locale. The `Data.String` library module (section 14) builds `substring`,
safe indexing, list conversions, and a `SortedMap`-ready `compare` on top of
these.

== 8.4 Errors: error

#rules[
```
error : String -> a
```
]

`error` terminates the computation and surfaces its message, which may be
computed at runtime (`error (strAppend "bad value: " (intToStr n))`). The
result type is fresh at every use, so an `error` call fits any context. The
message is forced strictly before the computation stops.

At an endpoint the run ends with the error `UserError` and its message;
engine `Lambda` ends its process with the message. `*Crash "msg"` (section
10.17) is sugar for `error "msg"`.

`error` is for unrecoverable situations; there is no catch. For recoverable
errors use `Control.Error`'s `Either`-based `throw`/`catch` combinators
(section 14).

== 8.5 Files: the IO primitives

File IO is built on strict primitives that thread a *World* token
(`Control.PrimIO.World`): every operation takes the world as its LAST
argument and returns a new world -- the world data dependency is the effect
order, on both engines. Programs use the `IO` monad of `Control.PrimIO`
(section 14) rather than these primitives directly. The one World is minted
by the compiler, which runs a `main : IO a` (section 14.2); no expression of
the language produces a World, so a program has exactly one chain.

*The World is linear.* A binder of type `World` -- a parameter, a pattern
variable, a `let` -- is used at most once; the loader rejects a program that
uses one twice (`World w is used 2 times`), since two effects on one world
would be ordered by nothing. Dropping a world is allowed (the compiler's run
of `main` drops the last one), and a use per branch of an `if` or `case` is
one use.
The check is on binders whose inferred type is `World`; a world passed
through a polymorphic function (`dup x = {x, x}`) is not seen.

#rules[
```
prim_openFileIn   : String -> World -> {Port, World}
prim_openFileOut  : String -> World -> {Port, World}   -- creates + truncates
prim_closeFile    : Port -> World -> World              -- flushes
prim_readLine     : Port -> World -> {Int, String, World}
prim_readAll      : Port -> World -> {String, World}
prim_writeString  : Port -> String -> World -> World    -- flushes
prim_fileExists   : String -> World -> {Int, World}     -- 1/0
prim_deleteFile   : String -> World -> World
prim_readChar     : Port -> World -> {Int, World}       -- a code point, -1 at the end
prim_fileEof      : Port -> World -> {Int, World}       -- 1 iff a read hit the end
```
]

`Port` (`Control.PrimIO.Port`) is an opaque handle minted by the opens
(monotone from 1, never reused per run); a port escaping into `main`'s result
is an error. `prim_readLine` returns the EOF flag first: 1 iff zero bytes were
read at end of file (the string is then `""`), else 0 and the line with one
trailing `'\n'` stripped (no CRLF translation). `prim_readAll` reads the rest
of the stream and errors on files over 524,272 UTF-8 bytes (the engine string
ceiling) -- on both engines. Text only: input files must be valid UTF-8.

*Where effects run.* On engine `Lambda`, in the client's process; on engine
`Matrima`, in the endpoint's -- relative paths resolve against the working
directory of the process that evaluates (an endpoint on the same machine is
started in the client's).
Writes flush before returning their world, so a subsequent read of the same
path observes the bytes regardless of engine or process.

*Failures abort* (R7RS raise analogue): opening a missing file, using a
closed port, deleting a missing file. An endpoint reports the error
`FileError` with the message; engine `Lambda` ends its process.
`prim_fileExists` is the recoverable probe; `Either`-based wrappers
are planned. Unclosed ports are flushed and closed when the evaluation ends,
an error's end included.

*Standard IO.* `prim_putStr : String -> World -> World`,
`prim_getLine : World -> {Int, String, World}` (readLine's EOF discipline),
`prim_getChar : World -> {Int, World}` (one code point, -1 at the end),
`prim_stdinEof : World -> {Int, World}` (C's `feof` on stdin) and
`prim_putErr : String -> World -> World` are the CLIENT's on both engines:
a program that runs at an endpoint still writes to the client's standard
output and error and reads its standard input. `Control.PrimIO` wraps them as `putStr`/`putStrLn`/`putErr` and
`getLine : IO (Maybe String)`. In the REPL a program-level `getLine` reads
the same stdin the REPL prompt uses -- batch (`-t`) mode is the supported
path for interactive programs.

*Effects and evaluation order.* A program performs exactly the effects
reachable by the world chain from the world that `main`'s result demands, in
world-dependency order; `bind` and `seq` sequence, nothing else does.
Undefined behaviour: using a world twice, discarding a world mid-chain, or
consuming a raw primop-result binding twice -- engines may then perform an
effect zero, one, or two times, in engine-dependent order. Engine `Matrima`
runs an effectful program in parallel too: the effects still happen one at a
time and in world order, while the program's pure work is shared out as
usual. A socket wait -- `accept`, `connect`, `send`, `recvLine`, `recvAll` --
holds up its own chain only: every other chain and the pure work run on
(section 14.11). On abnormal
termination, the completed effects are the world-chain prefix the engine
happened to demand.

== 8.6 Sockets: the TCP primitives

TCP sockets follow the same World discipline. Programs use the wrappers of
`Control.Socket` (section 14.3) rather than these primitives directly.

#rules[
```
prim_sockListen   : Int -> World -> {Socket, Int, World}  -- 0 = ephemeral
prim_sockAccept   : Socket -> World -> {Socket, World}    -- blocks
prim_sockConnect  : String -> Int -> World -> {Socket, World}
prim_sockSend     : Socket -> String -> World -> World
prim_sockRecvLine : Socket -> World -> {Int, String, World}
prim_sockRecvAll  : Socket -> World -> {String, World}    -- to peer close
prim_sockClose    : Socket -> World -> World
```
]

`Socket` (`Control.Socket.Socket`) is an opaque handle like `Port`, in its
own handle space (monotone from 1, never reused per run); a socket escaping
into `main`'s result is an error. `prim_sockListen` binds and listens on a
local TCP port -- port `0` requests an ephemeral port, and the actually bound
port is returned as the tuple's `Int`, which is what makes self-contained
loopback programs (and their golden tests) collision-free.
`prim_sockRecvLine` follows `prim_readLine`'s EOF discipline, with the
orderly peer close playing the end-of-file role; `prim_sockRecvAll` reads
until the peer closes. Payloads are UTF-8 text under the 524,272-byte string
ceiling; multibyte codepoints are reassembled before decoding, on every
engine. The empty send is a no-op.

*Where effects run.* On engine `Lambda`, in the client's process; on engine
`Matrima`, where the program runs (unlike stdio, which is the client's) -- so
there the machine that runs the job is the network peer, and `localhost`
names it.

*Failures abort*: an endpoint reports the error `SocketError`
(`Socket error: ...`); engine `Lambda` ends its process. There are no
recoverable probes yet.

*Blocking.* `prim_sockAccept`, `prim_sockRecvLine` and `prim_sockRecvAll`
block their chain until their event arrives, and a blocked operation cannot
be interrupted. Within one world chain: `connect` before
`accept` is safe (the handshake completes via the listen backlog), every recv
must be preceded by its matching send (incl. the `'\n'` terminator), a
`recvAll` by the peer's close, and unread in-flight bytes must stay well
under the kernel socket buffer (64 KB is safe) -- larger transfers need a
peer in another process.

== 8.7 Arrays: the tuple operations

The homogeneous array `Array a` (section 10.8) is a tuple indexed at run
time. Its six operations take 0-based `Int` indices and cost one reduction
each, whatever the size of the array:

#rules[
```
tupleLength   : Array a -> Int
tupleGet      : Array a -> Int -> a                  -- error outside [0, n)
tupleSlice    : Array a -> Int -> Int -> Array a     -- start, len; a copy
tupleSet      : Array a -> Int -> a -> Array a       -- functional update
tupleSetRange : Array a -> Int -> Array a -> Int -> Int -> Array a
                                     -- dst dstStart src srcStart len
tupleNew      : Int -> a -> Array a                  -- n in [0, 65534]
```
]

Unlike the operations above they are not strict in every argument: the
array and the indices are forced, the value `tupleSet` or `tupleNew` writes
is stored unevaluated. An index or range outside the array, or a size
outside `[0, 65534]`, is an evaluation error ("Index out of range"). Section
10.8 gives the semantics, `Data.Array` (section 14.5) the library layer.

= 9. Patterns

Patterns are variables, constructor patterns, or the structured forms for
tuples and lists.

#rules[
```
pattern = var
        | Constructor
        | (Constructor pattern ...)
        | { pattern, ... }
        | #[ pattern, ... ]
        | []
        | [ pattern, ... ]
        | [ pattern, ... | pattern ]
```
]

Patterns appear in function clause heads, lambda arguments, `case`
alternatives, and `let` bindings.

The underscore `_` is an ordinary lowercase identifier at parse time. A later
transformation replaces wildcard occurrences with fresh generated names.

Constructor names in patterns are resolved through the import and `using`
context. Patterns bind variables in the scope of the clause body, lambda body,
case alternative body, or `let` body.

== 9.1 Constructor Patterns

A nullary constructor matches that constructor:

#rules[
```
Nothing => 0
```
]

An applied constructor pattern must be parenthesised in nested positions:

#rules[
```
length (Cons _ xs) = Num.BinNat.succ (length xs)
```
]

In `case` alternatives and in function clause heads, constructor arguments may
be written directly after the constructor without parentheses:

#rules[
```
case mx of
  Nothing  => 0
  Just x   => x
```
]

== 9.2 Tuple Patterns

Tuple patterns use braces and match a tuple value component by component:

#rules[
```
{ pattern, ... }
```
]

Examples:

#rules[
```
fst {x, _} = x
snd {_, y} = y

swap : {a, b} -> {b, a}
swap {x, y} = {y, x}
```
]

Tuple patterns may also appear in `let` bindings. The element positions accept
arbitrary patterns, including constructor patterns (parenthesise applied
constructors) and nested tuple patterns:

#rules[
```
let {left, right}      = partition pivot xs in ...
let {(Just x), rest}   = {getFirst xs, xs}  in ...
let {{a, b}, c}        = nestedPair         in ...
```
]

A `case` may have several tuple alternatives, with constructors inside them;
coverage is checked over the components, so the alternatives below cover
`{Nat, Nat}` and `{Z, m}` alone would not:

#rules[
```
case p of
  {Z, m}     => plus m
  {(S k), m} => \x. plus k (plus m x)
```
]

== 9.3 Array Patterns (retired)

There is no array pattern. `#[p, q]` fixed the length of the array in the
syntax, which `Array a` no longer carries (section 10.8); the type checker
rejects it ("array patterns are retired: an array has no length in its type;
use tupleGet"). Index an array with `tupleGet` and test its length with
`tupleLength`.

== 9.4 List Patterns

List patterns use square brackets. The supported forms are:

#rules[
```
[]                     -- empty list (Nil)
[x | xs]               -- head and tail (Cons)
[x, y | rest]          -- two heads and a tail
[x, y, z]             -- exact three-element list
```
]

These desugar to `Data.List.Cons` and `Data.List.Nil` patterns. Programs using
list patterns must import `Data.List`.

Within the element positions of a list pattern, applied constructors may be
written without extra parentheses:

#rules[
```
catMaybes [Just x  | xs] = [x | catMaybes xs]
catMaybes [Nothing | xs] = catMaybes xs
```
]

List patterns may also appear in `let` bindings:

#rules[
```
let [hd | tl] = xs in ...
```
]

= 10. Expressions

The expression language is:

#rules[
```
expression =
    variable
  | Constructor
  | literal
  | ?hole
  | expression expression
  | expression $ expression
  | \ pattern ... . expression
  | let binding ... in expression
  | if expression then expression else expression
  | case expression of alternative ...
  | using [ name, ... | PreferredNum ] expression
  | do clause ... expression
  | [| expression |]
  | !expression
  | { expression, ... }
  | #[ expression, ... ]
  | [ expression, ... ]
  | [ expression, ... | expression ]
  | 'integer
  | #integer
```
]

== 10.1 Variables, Constructors, And Application

Lowercase names denote variables or functions. Uppercase names denote
constructors. Application is juxtaposition:

#rules[
```
map f xs
Just x
```
]

Constructors are functions. A constructor with fields may be partially
applied, subject to type checking and later compilation constraints.

== 10.2 Lambda Expressions

Lambda expressions are written:

#rules[
```
\x . x
\(Cons x xs) . x
\x y . f y x
```
]

Multiple patterns are syntactic sugar for nested one-argument lambdas.

== 10.3 Let Expressions

Local bindings are written:

#rules[
```
let
  f x = ...
  g y = ...
in body
```
]

All bindings are in scope in the body. In the right-hand sides scoping is
sequential: a binding sees the bindings above it in the same `let` block and
itself, never a later one -- there are no forward references and no local
mutual recursion. A local function may call itself from any clause, a
single-clause one included (since 2026-10-26). Inside its own clauses it has
one type, which all its clauses share; the body of the `let` and the bindings
below it see it generalised, as with a top-level function. Consecutive clauses
of one name form a single definition (below). `where` clauses (section 10.4)
desugar to `let` and follow the same rules.

=== Multi-clause local functions

Local functions support multiple clauses with the same name, enabling local
pattern matching:

#rules[
```
let
  f Nothing  = defaultVal
  f (Just x) = x
in f maybeVal
```
]

Consecutive bindings with the same name are grouped into one multi-clause
definition. Coverage is checked as for top-level functions.

Clauses may mix constructor patterns with variable catch-alls, just like
top-level functions:

#rules[
```
fac n =
  let
    facTail U   acc = acc
    facTail n   acc = facTail (pred n) (mult n acc)
  in facTail n U
```
]

The variable clause acts as a catch-all for all constructors not matched by
earlier clauses.

=== Structural destructuring in let

Tuple and list patterns may appear on the left-hand side of a `let`
binding. The right-hand subpatterns may be arbitrary patterns (not just
variables), including applied constructors and nested tuples:

#rules[
```
let {x, y}           = pair              in ...
let {{a, b}, c}      = nestedPair        in ...
let {(Just x), rest} = {maybeVal, extra} in ...
let [h | t]          = xs                in ...
```
]

Applied constructors inside tuple destructuring require parentheses.

=== Constructor pattern let (partial binding)

A constructor pattern may appear directly as a let binding left-hand side:

#rules[
```
let Just x = computeMaybe () in x
```
]

This is a _partial_ binding. It desugars to a case expression that succeeds
when the pattern matches and crashes at runtime when it does not. Use only
when the match is guaranteed by program logic.

== 10.4 Where Clauses

Top-level function definitions may include a `where` clause defining helper
functions that are local to that definition:

#rules[
```
foo x = helper x
  where helper y = plus y y

quicksort xs = case xs of
  []       => []
  [p | ys] => quicksort (filter (lt p) ys) ++ [p]
                ++ quicksort (filter (geq p) ys)
  where
    lt  p y = leq y p
    geq p y = not (lt p y)
```
]

A `where` clause desugars to a `let` expression. All definitions in the
`where` block are in scope in the function body. They may be multi-clause.
The `where` keyword must be indented consistently relative to the function
clauses.

== 10.5 Conditionals

Conditionals are written:

#rules[
```
if condition then positive else negative
```
]

The condition must have type `Data.Bool.Bool`. The positive and negative
branches must have unifiable types.

`if` is a derived form. It is transformed into a `case` over
`Data.Bool.True` and `Data.Bool.False`.

== 10.6 Case Expressions

Case expressions are written:

#rules[
```
case expression of
  pattern => expression
  pattern => expression
```
]

Each alternative must be indented to the same column. The scrutinee type must
match every pattern, and all result expressions must have unifiable types.

== 10.7 Tuples

Tuples are written with braces:

#rules[
```
{}
{x}
{x, y}
{x, y, z}
```
]

Tuples are represented internally as right-nested `Internal.Tuple` products
terminated by `Internal.Unit`. For example:

#rules[
```
{x, y}
```
]

has type:

#rules[
```
Tuple a (Tuple b Unit)
```
]

when `x : a` and `y : b`.

The selector syntax projects from such tuples:

#rules[
```
'1 tuple
'2 tuple
```
]

Selectors are one-based. A tuple and an array (section 10.8) share one
representation — one contiguous run of fields —
and differ only in the type: a tuple types each position and is selected by
a literal `'k`, an array types all positions alike and is indexed at run time.

Example:

#rules[
```
partitionNat : Nat -> List Nat -> Tuple (List Nat) (Tuple (List Nat) Unit)
partitionNat pivot Nil = {[], []}
partitionNat pivot (Cons x xs) =
  let lists = partitionNat pivot xs in
  if Num.Nat.leq x pivot
    then {Cons x ('1 lists), '2 lists}
    else {'1 lists, Cons x ('2 lists)}
```
]

== 10.8 Arrays

An array is a tuple whose elements all have one type and whose length is not
part of the type, so that it can be indexed at run time:

#rules[
```
#[x, y, z]   : Array a    -- when x, y, z : a
#[]          : Array a
#[t]                      -- in type position: Array t
```
]

`Array a` (`Internal.Array`) has one parameter; every element of a literal is
unified with the one element type, and an answer of that type prints as
`#[..]`. Arrays and tuples share one representation (section 10.7): an array
is the same contiguous run of fields, and only the type differs — a tuple
knows the type of each position and is selected by a literal `'k`, an array
knows one type for all positions and is indexed by an `Int`.

Six primitive operations index that run. They are reserved words like
`plusInt` (section 8.7), the indices are 0-based, and each costs one
reduction whatever the size of the array:

#rules[
```
tupleLength   : Array a -> Int
tupleGet      : Array a -> Int -> a
tupleSlice    : Array a -> Int -> Int -> Array a       -- start, len
tupleSet      : Array a -> Int -> a -> Array a
tupleSetRange : Array a -> Int -> Array a -> Int -> Int -> Array a
                                  -- dst dstStart src srcStart len
tupleNew      : Int -> a -> Array a                    -- n copies
```
]

`tupleGet a i` is the element at `i`; it never forces a sibling element, so
`tupleGet #[1, error "x"] 0` is `1`. `tupleSlice a start len` is a *copy* of
the range `[start, start + len)`; there are no views. `tupleSet a i x` is the
array with element `i` replaced: a functional update — `a` is unchanged for
every other holder — that is performed in place when nothing else
holds `a`, so a chain of sets on an array only the chain holds costs no copy.
`tupleSetRange dst ds src ss len` replaces `len` elements of `dst` from `ds`
by the elements of `src` from `ss`; the ranges may overlap and `dst` may be
`src`, since the source range is read before anything is written. `tupleNew
n x` is `n` copies of `x`. The value written by `tupleSet` and `tupleNew` is
lazy: the operation never forces it, only a demand on that element does, so
`tupleLength (tupleSet a 0 (error "x"))` is the length. The array and the
index arguments are strict.

An index or range outside the array — `i` outside `[0, length)`, a negative
start or length, `start + len` past the end — and a size outside
`[0, 65534]` are evaluation errors ("Index out of range"). `tupleNew n v` of
a value that is already shared tens of thousands of times can exceed the
bound on how often one value is held; that is reported as an evaluation
error too, never as a wrong value.

The six operations run on engine `Matrima`. Engine `Lambda` has no rule for
them: a program that applies one ends there with an error.

The library module `Data.Array` (section 14.5) wraps the six under plain
names — `length`, `get`, `index` (safe, `Maybe`), `set`, `slice`, `setRange`,
`new`, `replicate` — and builds `fromList`, `toList`, `map`, `foldl`,
`foldr`, `append` and `reverse` on them; `fromList` is `new` followed by one
in-place `set` per element.

Example:

#rules[
```
import Data.Bool

-- ten sets on an array nothing else holds: in place; index i gets i squared
chain : Int -> Array Int -> Array Int
chain i a = if eqInt i 10 then a
            else chain (plusInt i 1) (tupleSet a i (mulInt i i))

main : {Int, Array Int}
main = let sq = chain 0 (tupleNew 10 0) in
       {tupleGet sq 7, tupleSlice sq 2 3}
-- {49, #[4, 9, 16]}
```
]

*Retired forms.* The pick `#k array` and the array pattern `#[p, q]` of
earlier versions are rejected by the type checker (`#k is retired: an array
is indexed by tupleGet with a 0-based Int`; `array patterns are retired: an
array has no length in its type; use tupleGet`): both fixed the length in the
syntax, which `Array a` no longer carries. Heterogeneous tuples keep `'k`
(from 1; `'0` is rejected) and their patterns.

== 10.9 List Sugar

Square bracket list syntax is sugar for the constructors of `Data.List`.

*Comma forms* build a list of fixed length:

#rules[
```
[]
[x]
[x, y]
[x, y, z]
```
]

*Cons form* prepends one or more elements to an existing list:

#rules[
```
[x | xs]
[x, y | rest]
```
]

All forms translate to applications of `Data.List.Cons` and `Data.List.Nil`:

#rules[
```
[]          -->  Data.List.Nil
[x]         -->  Data.List.Cons x Data.List.Nil
[x, y]      -->  Data.List.Cons x (Data.List.Cons y Data.List.Nil)
[x | xs]    -->  Data.List.Cons x xs
[x, y | r]  -->  Data.List.Cons x (Data.List.Cons y r)
```
]

The tail of a cons form may be any expression of list type.

Programs using list sugar must import `Data.List` or otherwise make those
constructors available.

== 10.10 Do Notation

Do notation is written:

#rules[
```
do
  x <- action
  let y = expression
  action2
  final
```
]

A `do` block consists of clauses followed by a final expression. The final
entry may not be a binder or a `let`.

The derived meaning is:

#rules[
```
do
  x <- t
  rest
```
]

means:

#rules[
```
bind t (\x . do rest)
```
]

#rules[
```
do
  let x = t
  rest
```
]

means:

#rules[
```
let
  x = t
in do rest
```
]

#rules[
```
do
  t
  rest
```
]

means:

#rules[
```
bind t (\_ . do rest)
```
]

The names `bind`, `pure`, and related functions are ordinary functions. They
are not type-class methods. Use `using` when the unqualified name `bind` is
ambiguous:

#rules[
```
paths graph = using [Data.Maybe.bind] do
  x <- lookupStart graph
  pure x
```
]

For list comprehensions, `Data.List.bind` and `Data.List.guard` are often
used:

#rules[
```
using [Data.List.bind, Data.List.guard] do
  x <- xs
  guard (p x)
  pure x
```
]

== 10.11 Bang In Do Blocks

Within `do` notation, `!t` extracts the result of an action and binds it to a
fresh internal name before the surrounding expression is evaluated. Bangs are
only valid inside `do` blocks; a bang outside a `do` block is rejected by the
elaboration transform.

== 10.12 Idiom Brackets

Idiom brackets are written:

#rules[
```
[| f x y |]
```
]

They elaborate to applications of `pure` and `ap`:

#rules[
```
ap (ap (pure f) x) y
```
]

As with `do`, these names are ordinary functions resolved by normal name
lookup.

== 10.13 Scoped Using Expressions

A `using` expression has the form:

#rules[
```
using [ name, ... | PreferredNum ] expression
```
]

The concrete syntax does not include an `in` keyword. The `using` expression
adds a temporary disambiguation context and optional preferred numeric type
for its body.

Examples:

#rules[
```
using [ | Nat ] plus 10 20
```
]

#rules[
```
using [Data.Maybe.bind] do
  x <- mx
  f x
```
]

== 10.14 Parallel Evaluation

LambdaM has no construct for explicit parallel evaluation, and needs none.
The `par` marker of earlier versions (`par a`: `a` may run as a future) was
removed on 2026-11-07. Engine `Matrima` evaluates a program in parallel by
default: it finds the work that can run side by side itself, and the program
says nothing about it (section 15.6 shows the plainest case). Engine `Lambda`
evaluates one step after the other. Section 10.15 says what stays the same
whatever an engine does.

== 10.15 What Parallel Evaluation Guarantees

- _Value equality._ A program that is total -- every evaluation of it ends
  with a value -- has the same value on engine `Lambda` and on engine
  `Matrima`, on one worker and on many, and in every profile of an endpoint.
- _Partial programs._ The guarantee is for total programs. The engines differ
  in what they evaluate and when (section 10.18), so a program that does not
  end, or ends with an error, on one of them may give a value on the other.
- _Effects stay in order._ The effects of a program happen one at a time and
  in the order of section 8.5, however its pure work is shared out.
- _The figures are not the value._ A run on engine `Matrima` reports its
  figures, the rewrites and the transport steps of the evaluation (the
  client's `:u eval`). They depend on the profile and on the endpoint, and
  nothing in a program may rely on them.

== 10.16 Holes

A hole is written with `?`:

#rules[
```
?x
```
]

Holes receive fresh type variables during inference and are lowered to
primitive hole terms in LambdaBase. They are useful for experiments and
debugging.

== 10.17 Crash

A crash literal is written:

#rules[
```
*Crash "message"
```
]

It type checks at a fresh type and compiles to `error "message"` (section
8.4): reducing it terminates evaluation with the message. The coverage
checker uses an internal crash marker for missing-case analysis at compile
time; user-written `*Crash` literals reach the runtime like any `error` call.

== 10.18 Laziness: Lazy, Delay And Force

On engine `Matrima` LambdaM is evaluated by demand: an expression
is computed when something needs its value, and a value shared by name is
computed once. An untaken branch, an argument used at most once, a tuple
field that is never selected are never computed. (Engine `Lambda` is a plain
evaluator: it computes even a `Delay`'s argument, so this section does not
describe it.) Two positions are strict by design:

- *Constructor payloads.* A constructor is built over evaluated fields:
  `myHead (Cons 42 (error "tail"))` raises the error, and a recursive
  definition such as `ones = Cons 1 ones` does not terminate. No infinite
  structure can be built from plain constructors.
- *Duplicated arguments.* An argument a function uses more than once is
  evaluated when the function is entered, whether or not any use needs it:
  `konst2 x = plusInt (konst 1 x) (konst 2 x)` applied to `error "x"` raises
  the error.

(A nullary definition, `table = expensive`, is computed once, at its first
use, and shared by every reference; a closed computation inside a function's
body, `f k = plus k (slow 100)`, is one computation for every call of `f`
too.)

The type `Lazy a` opts out of both rules for one position:

#rules[
```
Delay : a -> Lazy a
Force : Lazy a -> a
```
]

`Delay e` suspends `e`; it is a value, so a constructor field or a duplicated
argument of type `Lazy a` is never evaluated by the constructor or the call.
`Force l` demands the suspended value, and demands it once: a `Lazy` forced twice, or forced through two copies, is
computed once and shared, a nullary top-level definition (`shared = Delay e`)
included. `Lazy a` is abstract -- it has no
patterns -- and `Delay`/`Force` are written explicitly; there is no implicit
coercion at `Lazy`-typed positions.

#rules[
```
data Stream a = ConsI a (Lazy (Stream a))          -- Data.Stream

iterate : (a -> a) -> a -> Stream a
iterate f a = ConsI a (Delay (iterate f (f a)))

takeStream : BinNat -> Stream a -> [a]
takeStream Zero'    (ConsI x y) = Nil
takeStream (Pos' n) (ConsI x y) = Cons x (takeStream (pred (Pos' n)) (Force y))

konst : Int -> Lazy Int -> Int
konst a l = a

konst2 : Lazy Int -> Int
konst2 x = plusInt (konst 1 x) (konst 2 x)     -- konst2 (Delay (error "x")) = 3
```
]

`Data.Stream` is the library's infinite list in this shape (`headS`, `tailS`,
`mapS`, `iterate`, `cycle`, `index`, ...); `Alg.Sieve`'s `testSieveStream`
runs on it. An argument whose evaluation must not precede the
call -- `cycle as = appendL as (Delay (cycle as))` -- is passed as a `Lazy`
too.

*What it costs.* `Lazy` is compiled away after type checking: `Lazy a`
becomes `Unit -> a`, `Delay e` the partial application `Internal.Lazy.delay e`
(a value holding `e` as its one, shared field), and `Force l` the application
`l {}`. A `Delay` costs nothing at the site that writes it and a `Force` one
application. A `Lazy` argument the function never forces is never computed,
and nothing evaluates across a `Delay` ahead of its `Force`. A
program that never writes `Lazy` compiles exactly as before.

= 11. Numeric Literals

Integer literals are initially parsed without a fixed type. They are resolved
by either an expected type or a preferred numeric type from `using`.

Unary minus is not part of literal syntax. Negative binary integers are
constructed with the `Num.BinInt.Neg` constructor or with functions from
`Num.BinInt`.

`BinPos` literals must be positive.

Literals whose expected type is the machine `Num.Int.Int` become primitive
integer values directly; double literals are always `Num.Double.Double`
(section 8).

= 12. Static Semantics

LambdaM uses Hindley-Milner type inference with explicit algebraic data type
environments. A binding without an annotation is generalized over type
variables that do not appear free in the environment. This section is the
summary; the rules -- unification, the candidate types of literals, overloaded
names, `runST`, the value restriction over handles and the checks after
inference -- are `docs/specs/typechecking-spec`.

Data declarations extend:

- the kind environment, with the declared type and its type variables;
- the scheme environment, with constructor schemes.

Function annotations, when present, are checked against the inferred type.
Local `let` bindings are generalized before being added to the local
environment. Mutual bindings are assigned provisional types, checked together,
and then generalized.

An application `f x` requires the type of `f` to unify with `arg -> result`,
where `arg` is the type of `x`. Case alternatives are checked as functions
from the scrutinee type to a common result type.

The type checker rejects:

- unbound names,
- ambiguous unqualified names,
- illegal qualified local binders,
- constructor and type kind mismatches,
- non-unifiable function applications,
- non-unifiable case branches,
- selectors used without an argument, the retired array pick `#k` and
  array patterns (section 10.8).

= 13. Derived Forms And Loading Pipeline

When a `.lm` file is loaded, the surface program is transformed before
qualification and type checking. The important surface transformations are:

#rules[
```
idiom brackets  -> pure/ap applications
bangs           -> additional do binders
do notation     -> bind applications and let
underscores     -> generated fresh names
if              -> case over Data.Bool.True/Data.Bool.False
integer literals with preferred number -> constructor terms
```
]

After those transformations, names are qualified, the program is checked, and
types are inferred. Then `Lazy` is compiled away (section 10.18): `Lazy a`
becomes `Unit -> a`, `Delay e` becomes `Internal.Lazy.delay e` and `Force l`
becomes `l {}`, the pass adding the two functions to the program itself; the
same pass runs on a term entered at the REPL prompt. Later compiler stages remove remaining high-level
constructs such as pattern matching, let expressions, recursion, literals, and
constructors as required by the selected backend.


The present LambdaBase (its report is `docs/lambdabase-language-manual`)
contains explicit syntax for:

#rules[
```
variables, application, abstraction,
Y recursion primitives,
primitive terms,
tuples and selectors,
sum injections and case branches
```
]

This is the form `--emitLB` writes and a job carries.

= 14. Standard Library

The standard library lives in `LambdaM/StdLib/` and is found without naming
that directory (see the import rules in section 4); `LambdaM/Alg/` holds
examples:

#rules[
```
LambdaM/StdLib/Prelude.lm
LambdaM/StdLib/Data/Bool.lm
LambdaM/StdLib/Data/List.lm
LambdaM/StdLib/Data/List1.lm
LambdaM/StdLib/Data/List2.lm
LambdaM/StdLib/Data/Maybe.lm
LambdaM/StdLib/Data/Either.lm
LambdaM/StdLib/Data/Pair.lm
LambdaM/StdLib/Data/Stream.lm
LambdaM/StdLib/Data/Ordering.lm
LambdaM/StdLib/Data/InternalAVL.lm
LambdaM/StdLib/Data/SortedMap.lm
LambdaM/StdLib/Data/String.lm
LambdaM/StdLib/Data/Array.lm
LambdaM/StdLib/Data/IOArray.lm
LambdaM/StdLib/Data/IORef.lm
LambdaM/StdLib/Data/STArray.lm
LambdaM/StdLib/Data/STRef.lm
LambdaM/StdLib/Num/Nat.lm
LambdaM/StdLib/Num/BinPos.lm
LambdaM/StdLib/Num/BinNat.lm
LambdaM/StdLib/Num/BinInt.lm
LambdaM/StdLib/Num/BinRat.lm
LambdaM/StdLib/Num/Ternary.lm
LambdaM/StdLib/Num/Conversions.lm
LambdaM/StdLib/Control/PrimIO.lm
LambdaM/StdLib/Control/Socket.lm
LambdaM/StdLib/Control/Error.lm
LambdaM/StdLib/Control/Async.lm
LambdaM/StdLib/Control/AsyncMaybe.lm
LambdaM/StdLib/Control/PrimIO/Loops.lm
LambdaM/StdLib/Control/ST.lm
LambdaM/StdLib/Control/Clock.lm
LambdaM/StdLib/Control/Process.lm
LambdaM/StdLib/Control/Process/Pool.lm
LambdaM/StdLib/Control/Process/Sync.lm
LambdaM/Alg/*.lm
```
]

The library is ordinary LambdaM code; the primitive types and operations of
section 8 are built into the language and need no import.

*Prelude and data structures.* `Data.Bool` defines `data Bool = True | False` with `and`/`or`/`not`. `Data.List` defines `data List a = Cons a (List a) | Nil` and the usual `map`, `filter`, `foldr`, `foldl`, `concat`,
`bind`, and `guard`; list literals and `[a]` type sugar refer to it.
`Data.Maybe`, `Data.Either`, `Data.Pair`, and `Data.Stream` provide the
matching standard shapes (`Data.Stream`'s tail is `Lazy`, section 14.4),
and `Data.Ordering` defines `data Ordering = LT | EQ | GT`, the result type of library comparisons.

*Data.String* wraps the string primops of section 8.3 in a library API:
`length`, `null`, `index` (safe, `Maybe Int`), `substring` (half-open,
clamping), `toCodePoints`/`fromCodePoints`, `map`, `reverse`, `concat`,
`intercalate`, `replicate`, `isPrefixOf`/`isSuffixOf`, and `compare : String -> String -> Ordering` (the SortedMap-ready comparator). It declares no type
-- `String` is the builtin kind -- and uses plain names because the primop
lexemes are reserved; qualify (`Data.String.length`) on a clash with
`Data.List`. *Data.Array* does the same for the tuple operations of section
8.7 on the homogeneous `Array a` (section 14.5).

*Numeric modules.* `Num.Nat` defines unary naturals; `Num.BinNat`,
`Num.BinInt`, and `Num.BinPos` define binary representations used for larger
examples and benchmarks, each with `eq`/`leq` and a one-walk
`compare : _ -> _ -> Data.Ordering.Ordering` (the `SortedMap`-ready
comparator); `Num.Ternary` is a
balanced-ternary experiment with its own `Ordering`, so a program that loads
both must qualify `LT`/`EQ`/`GT`.
`Num.BinRat` defines rationals as `Q BinInt BinPos` (sign in the numerator,
denominator never zero); values are not normalized by construction --
comparisons cross-multiply, `simplify` gcd-reduces on demand, and `inv`/`div`
return `Maybe BinRat`. `Num.Conversions` provides `srcToDst` conversions
across the numeric tower, including the machine bridges: `intToBinInt` /
`binIntToInt` (wrapping past 2^63), `binIntToDouble` and friends (exact to
2^53), truncating `doubleToMaybeBinInt`, and the exact `doubleToMaybeBinRat`
(every finite double is a dyadic rational; NaN and the infinities give
`Nothing`).

*Control modules.* `Control.Error` provides recoverable, `Either`-based
error handling -- `throw`, `catch`, `mapError`, `pure` -- in contrast to the
terminating `error` primitive of section 8.4. `Control.PrimIO` is the
World-token IO monad over the primitives of section 8.5 -- file access and
standard IO, run by giving `main` the type `IO a` -- documented in
section 14.2. `Control.Socket` adds TCP sockets in the same monad
(section 14.3), `Control.PrimIO.Loops` the list loops `mapIO` and `forIO_`. The mutable
stores and the processes have sections of their own: `Data.IOArray` and `Data.IORef`
(sections 14.6 and 14.7), `Control.ST` with `Data.STArray` and `Data.STRef` (14.8 to 14.10),
`Control.Process` with `Control.Clock`, `Control.Process.Pool` and `Control.Process.Sync`
(14.11). `Control.Async` and `Control.AsyncMaybe` are an older applicative interface over the
builtin `Internal.Async` (`Pure`, `Map`, `Join`, `Bind`) and not described further.

== 14.1 Data.SortedMap

`Data.SortedMap` provides an ordered finite map from keys to values. The
backing structure is an AVL tree defined in `Data.InternalAVL`. Because
LambdaM has no type classes, every `SortedMap` carries its own comparison
function, so all operations are self-contained once the map is created.

=== Type

#rules[
```
data SortedMap k v = SortedDMap (k -> k -> Ordering) (Tree k v)
```
]

The comparison has type `k -> k -> Ordering`, where `Ordering` is defined in
`Data.Ordering` as:

#rules[
```
data Ordering = LT | EQ | GT
```
]

=== Construction

#rules[
```
empty     : (k -> k -> Ordering) -> SortedMap k v
singleton : (k -> k -> Ordering) -> k -> v -> SortedMap k v
fromList  : (k -> k -> Ordering) -> [{k, v}] -> SortedMap k v
fromListWith : (k -> k -> Ordering) -> (v -> v -> v) -> [{k, v}]
               -> SortedMap k v
```
]

`empty cmp` returns an empty map using `cmp` for all future key comparisons.
`singleton cmp k v` returns a one-element map.
`fromList cmp pairs` builds a map from a list of `{key, value}` tuples;
later entries in the list override earlier ones for the same key.
`fromListWith cmp f pairs` is the same but calls `f new old` when a
duplicate key is encountered.

=== Basic Operations

#rules[
```
insert   : k -> v -> SortedMap k v -> SortedMap k v
delete   : k -> SortedMap k v -> SortedMap k v
lookup   : k -> SortedMap k v -> Maybe v
contains : k -> SortedMap k v -> Bool
```
]

`insert k v m` inserts or replaces the value at `k`.
`delete k m` removes the binding at `k`; does nothing if `k` is absent.
`lookup k m` returns `Just v` if `k` is bound, `Nothing` otherwise.
`contains k m` is `True` if `k` is bound.

=== Properties And Conversion

#rules[
```
size   : SortedMap k v -> BinNat
null   : SortedMap k v -> Bool
toList : SortedMap k v -> [{k, v}]
keys   : SortedMap k v -> [k]
values : SortedMap k v -> [v]
```
]

`toList`, `keys`, and `values` all produce results in ascending key order.

=== Batch Insert

#rules[
```
insertFrom     : [{k, v}] -> SortedMap k v -> SortedMap k v
insertWith     : (v -> v -> v) -> k -> v -> SortedMap k v -> SortedMap k v
insertFromWith : (v -> v -> v) -> [{k, v}] -> SortedMap k v -> SortedMap k v
```
]

`insertFrom pairs m` inserts all pairs into `m`, overwriting on collision.
`insertWith f k v m` inserts `k`, calling `f new old` if the key already
exists.
`insertFromWith f pairs m` combines both: batch-inserts with a combining
function.

=== Update

#rules[
```
update         : (Maybe v -> Maybe v) -> k -> SortedMap k v -> SortedMap k v
updateExisting : (v -> v) -> k -> SortedMap k v -> SortedMap k v
```
]

`update f k m` passes `Just v` (existing) or `Nothing` (absent) to `f`.
Returning `Just v'` sets the new value; returning `Nothing` deletes the key.
`updateExisting f k m` applies `f` to the existing value; does nothing if
the key is absent.

=== Traversals

#rules[
```
foldl        : (b -> v -> b) -> b -> SortedMap k v -> b
foldr        : (v -> b -> b) -> b -> SortedMap k v -> b
foldlWithKey : (b -> k -> v -> b) -> b -> SortedMap k v -> b
foldrWithKey : (k -> v -> b -> b) -> b -> SortedMap k v -> b
map          : (a -> b) -> SortedMap k a -> SortedMap k b
mapWithKey   : (k -> a -> b) -> SortedMap k a -> SortedMap k b
```
]

All traversals visit bindings in ascending key order. `map` and `mapWithKey`
preserve the tree structure and the embedded comparison.

=== Combining

#rules[
```
mergeLeft : SortedMap k v -> SortedMap k v -> SortedMap k v
mergeWith : (v -> v -> v) -> SortedMap k v -> SortedMap k v -> SortedMap k v
```
]

`mergeLeft m1 m2` merges `m1` into `m2`; when a key appears in both, `m1`'s
value wins. The comparison from `m2` is used for the result.
`mergeWith f m1 m2` uses `f v1 v2` (where `v1` comes from `m1`) for
duplicate keys.

=== Range And Extremes

#rules[
```
leftMost      : SortedMap k v -> Maybe {k, v}
rightMost     : SortedMap k v -> Maybe {k, v}
pop           : SortedMap k v -> Maybe {{k, v}, SortedMap k v}
lookupBetween : k -> SortedMap k v -> {Maybe {k, v}, Maybe {k, v}}
```
]

`leftMost` and `rightMost` return the minimum and maximum bindings.
`pop m` removes and returns the minimum binding together with the remaining
map; returns `Nothing` if `m` is empty.
`lookupBetween k m` returns `{lo, hi}` where `lo` is the greatest key ≤ `k`
and `hi` is the least key ≥ `k`. Either component may be `Nothing` when no
such key exists.

=== Example

#rules[
```
module Main

import Data.SortedMap
import Data.Ordering
import Num.BinNat

cmp : BinNat -> BinNat -> Ordering
cmp a b =
  if lt a b then LT
  else if lt b a then GT
  else EQ

main : BinNat
main =
  let m  = fromList cmp [{1, 10}, {2, 20}, {3, 30}]
      m' = insert 2 99 m
  in case lookup 2 m' of
       Nothing => 0
       Just v  => v
```
]

The result is `99` because the `insert` replaces the original value `20` at
key `2`.

== 14.2 Control.PrimIO

`Control.PrimIO` is the IO monad over the World-threading primitives of
section 8.5. Programs import it and use these wrappers; the raw `prim_*`
operations and the `World` token never need to appear in user code (where
they do, the world is linear, section 8.5).

=== Type

#rules[
```
data IORes a = MkIORes a World
data IO a    = MkIO (World -> IORes a)

pure : a -> IO a
bind : IO a -> (a -> IO b) -> IO b
seq  : IO a -> IO b -> IO b
```
]

Do-notation works through the usual type-directed `bind` resolution
(section 10.10), so `IO` actions sequence with `do`, `<-`, and `let` like any
other monad. Each `bind` threads the world from one action into the next --
that data dependency is the effect order, on both engines.

=== Running IO: main

A program runs an action by making it `main`:

#rules[
```
main : IO Int
main = do ...
```
]

with a printable payload type `a` in `main : IO a`. The compiler applies the
action to the initial world and prints the payload: the one `World` mint, and
the only one -- no expression of the language produces a `World`, so a second
chain cannot be built, and the linearity of section 8.5 orders the one there
is. A pure `main : Int` runs as before. There is no `unsafePerformIO`: an
action wanted in several places is passed around as the `IO a` value it is
and sequenced into the one chain by `bind`.

=== Files

#rules[
```
openFileIn  : String -> IO Port           -- abort if missing
openFileOut : String -> IO Port           -- create + truncate
closeFile   : Port -> IO Unit             -- flush
readLine    : Port -> IO (Maybe String)   -- Nothing = end of file
readAll     : Port -> IO String           -- rest of the stream
writeString : Port -> String -> IO Unit   -- flush
fileExists  : String -> IO Bool           -- the recoverable probe
deleteFile  : String -> IO Unit           -- abort if missing
```
]

Failure semantics, path resolution, and the 524,272-byte string ceiling are
those of the primitives (section 8.5): failures abort the program, so probe
with `fileExists` where a missing file is expected.

=== Standard IO

#rules[
```
putStr, putStrLn, putErr : String -> IO Unit
getLine                  : IO (Maybe String)
```
]

Output reaches the _client_ process's stdout (`putErr`: stderr) on both
engines, also when the program runs at an endpoint, and
`getLine` reads one line of the client's stdin. `getLine` returns `Nothing`
only at end of input: zero bytes read at EOF (exhausted pipe or file
redirect, `Ctrl-D` at an empty terminal prompt). A user pressing Enter is
`Just ""` -- the trailing `'\n'` is consumed and stripped -- so "no more
input" and "empty line" are distinct answers, as with R7RS `read-line`. A
final line without a trailing newline arrives as `Just line`, and the _next_
call reports `Nothing`.

Interactive programs run in batch mode with stdin piped or attached:

#rules[
```
printf '10\n30\n' | LambdaMachine -l . -t tests/roundtrip_io_sieve/SieveIO.lm
```
]

=== Recursion in IO: loops must take an argument

A recursive IO action must be a _function_, not a nullary definition:

#rules[
```
echo : Int -> IO Int      -- good: takes an argument
go   : IO Int             -- bad: nullary recursive IO definition
```
]

A nullary definition is a constant applicative form -- evaluated once and
shared -- so on the Lambda engine its effects fire only on the first
iteration and the program fails. Thread a counter, an accumulator, or any
other argument through the loop. Write the loop at top level: a
_single-clause_ `let`/`where` binding is not in scope in its own right-hand
side ("unbound variable"), and IO loops in do-notation are single-clause;
only multi-clause local functions recurse (section 10.3).

=== Example

Number stdin lines until end of input, then record the count in a file; the
program's result is the count:

#rules[
```
module Main

import Control.PrimIO
import Data.Maybe
import Data.String

echo : Int -> IO Int
echo n = do
  ml <- getLine
  case ml of
    Nothing => pure n
    Just l => do
      putStrLn (strAppend (strAppend (intToStr n) ": ") l)
      echo (plusInt n 1)

main : IO Int
main = do
  putStrLn "begin"
  n <- echo 0
  p <- openFileOut "lines.txt"
  writeString p (intToStr n)
  closeFile p
  pure n
```
]

`tests/roundtrip_io_sieve/SieveIO.lm` is a complete interactive program in
the same shape, and the programs of `tests/roundtrip_io/` exercise the file
API end to end.

== 14.3 Control.Socket

`Control.Socket` is the TCP wrapper layer over the socket primitives of
section 8.6, in the same `IO` monad as `Control.PrimIO` (import both).

#rules[
```
listen   : Int -> IO {Socket, Int}      -- 0 = ephemeral; returns bound port
accept   : Socket -> IO Socket          -- blocks
connect  : String -> Int -> IO Socket   -- host, port
send     : Socket -> String -> IO Unit  -- empty send is a no-op
recvLine : Socket -> IO (Maybe String)  -- Nothing = peer closed
recvAll  : Socket -> IO String          -- everything until peer close
close    : Socket -> IO Unit
```
]

`recvLine` answers like `readLine`/`getLine`: `Just line` with the `'\n'`
stripped, `Just ""` for an empty line, and `Nothing` only when the peer
closed with zero bytes pending. Failure semantics, blocking discipline, and
the byte ceiling are those of the primitives (section 8.6) -- in particular,
a blocked `accept`/`recvLine`/`recvAll` cannot be aborted, so within one
world chain order every recv after its matching send and keep unread
in-flight bytes small.

A self-contained loopback exchange (both endpoints in one world chain):

#rules[
```
module Main

import Control.PrimIO
import Control.Socket
import Data.Maybe

main : IO String
main = do
  lp <- listen 0
  case lp of
    {l, port} => do
      c <- connect "127.0.0.1" port
      a <- accept l
      send c "ping\n"
      m <- recvLine a
      close c
      close a
      close l
      pure (fromMaybe "?" m)
```
]

`connect` before `accept` is safe: the TCP handshake completes against the
listen backlog. `tests/roundtrip_socket/` exercises this shape.

== 14.4 Data.Stream

The infinite list: a stream is a cell and one suspended step, its tail a
`Lazy` that the consumer forces (section 10.18). A stream is built and
consumed on engine `Matrima`; engine `Lambda`, which computes a `Delay`'s
argument, does not finish building one.

#rules[
```
data Stream a = ConsI a (Lazy (Stream a))

headS       : Stream a -> a
tailS       : Stream a -> Stream a
dropS       : BinNat -> Stream a -> Stream a
takeStream  : BinNat -> Stream a -> [a]          -- the first n elements
index       : BinNat -> Stream a -> a
mapS        : (a -> b) -> Stream a -> Stream b
zipWithS    : (a -> b -> c) -> Stream a -> Stream b -> Stream c
iterate     : (a -> a) -> a -> Stream a          -- a, f a, f (f a), ..
repeatS     : a -> Stream a
cycle       : [a] -> Stream a
appendS     : [a] -> Stream a -> Stream a        -- a list in front of a stream
appendL     : [a] -> Lazy (Stream a) -> Stream a -- the same, the stream suspended
interleaveS : Stream a -> Stream a -> Stream a
diag        : Stream (Stream a) -> Stream a
```
]

A function that builds a stream from itself passes the recursive part as a
`Lazy`, since a plain argument would be built before the call:
`cycle as = appendL as (Delay (cycle as))`.

== 14.5 Data.Array

The library layer over the six tuple operations of section 8.7, on the
homogeneous `Array a` of section 10.8. It declares no type -- `Array` is
built in -- and uses plain names because the primop lexemes are reserved;
qualify (`Data.Array.length`) on a clash with `Data.List`. Indices are
0-based `Int`.

#rules[
```
length    : Array a -> Int
get       : Array a -> Int -> a                -- error outside [0, length)
index     : Int -> Array a -> Maybe a          -- safe
set       : Array a -> Int -> a -> Array a     -- in place when unshared;
                                               --   the value is lazy
slice     : Array a -> Int -> Int -> Array a   -- a copy of [start, start+len)
setRange  : Array a -> Int -> Array a -> Int -> Int -> Array a
                                               -- dst ds src ss len
new       : Int -> a -> Array a                -- n copies of a lazy value
replicate : Int -> a -> Array a                -- = new
fromList  : [a] -> Array a                     -- new, then one set per
                                               --   element, in place
toList    : Array a -> [a]
map       : (a -> b) -> Array a -> Array b
foldl     : (b -> a -> b) -> b -> Array a -> b
foldr     : (a -> b -> b) -> b -> Array a -> b
append    : Array a -> Array a -> Array a      -- new, then two range copies
reverse   : Array a -> Array a
```
]

== 14.6 Data.IOArray

A mutable array in the IO monad: a handle to a store the program changes in
place, whose identity survives every write. The type
`IOArray a` is built in (`Internal.IOArray`); the functions down to `freeArray`
are one primitive each, the rest thread the World by hand across their loop, so
a pass over a million slots pays the monad once (the `...From` functions --
`writeListFrom`, `generateFrom`, `getElemsFrom`, `fillFrom`, `forRangeFrom`, `foldFrom` --
and `lenInt` are those loops, the module's own rather than an interface; `Data.STArray`,
`Control.ST`, `Data.Array` and `Control.PrimIO.Loops` have the same). Indices are 0-based `Int`. An index
outside `[0, numElements a)`, a copy range outside either array, a negative or
too large length, a `freeze` of more than 65534 slots and any use of a freed
store report "Index out of range" with the primitive's name. A
write evaluates its value to full normal form before it is stored -- a
constructor's and a tuple's fields, a closure or a `Lazy` as it is -- so an
`error` inside a written tuple fires at the write, never at a read; a `Lazy`
read twice and forced twice is computed once. A store lives until `freeArray`
or the end of the run; `numElements` is pure and answers for a freed array too,
and so does `ioArraySame a b`: one store or two.
The element type may not reach a `World` through data (`IOArray World`,
`IOArray {Int, World}`, a type holding an `IORes`): the compiler refuses it,
since a world read out of an array twice would make two chains. Only engine
`Matrima` runs an IOArray program, on as many workers as any other program;
engine `Lambda` refuses it before the run.

#rules[
```
newArray      : Int -> a -> IO (IOArray a)          -- n copies of x
readArray     : IOArray a -> Int -> IO a
writeArray    : IOArray a -> Int -> a -> IO Unit    -- strict in the value
numElements   : IOArray a -> Int                    -- pure
freeze        : IOArray a -> IO (Array a)           -- a snapshot copy
thaw          : Array a -> IO (IOArray a)           -- a copy
copyArray     : IOArray a -> Int -> IOArray a -> Int -> Int -> IO Unit
                                           -- dst ds src ss len; overlapping
                                           --   ranges and dst = src allowed
exchangeArray : IOArray a -> Int -> a -> IO a       -- the old value out, the new in
freezeRange   : IOArray a -> Int -> Int -> IO (Array a)   -- start len: a snapshot
thawRange     : Array a -> Int -> Int -> IO (IOArray a)   -- start len: a copy
freeArray     : IOArray a -> IO Unit                -- later uses are errors
newListArray  : [a] -> IO (IOArray a)
generateArray : Int -> (Int -> IO a) -> IO (IOArray a)   -- f i in index order
getElems      : IOArray a -> IO [a]
modifyArray   : IOArray a -> Int -> (a -> a) -> IO Unit
swapArray     : IOArray a -> Int -> Int -> IO Unit
fillArray     : IOArray a -> a -> IO Unit
forRange_     : Int -> Int -> (Int -> IO Unit) -> IO Unit  -- f lo .. f (hi-1)
foldArrayM    : (b -> a -> IO b) -> b -> IOArray a -> IO b
```
]

== 14.7 Data.IORef

One mutable cell in the IO monad whose identity survives every write.
The type `IORef a` is built in (`Internal.IORef`); at
the machine a ref is an `IOArray` of one slot, so everything section 14.6 says
holds at index 0: the write is strict to full normal form (deeper than GHC's
`modifyIORef'`: `writeIORef r {1, error "e"}` fails at the write, and
`newIORef (error "e")` at the creation -- use `IORef (Maybe a)` for a
placeholder), a stored closure or `Lazy` keeps its identity and its work runs
once over all reads, the cell lives until `freeIORef` or the end of the run,
any later use is "Index out of range: ...: the store was freed", a ref in the
answer is refused at readback, and the element type may not reach a `World`
through data. On one world chain every access is serialised, so the `atomic*`
functions equal the plain ones. `sameIORef` is pure: two refs are the same
cell or they are not, and LambdaM has no other equality on them. Only engine
`Matrima` runs an IORef program. For a mutable array use
`IOArray`, never `IORef (Array a)`: a `tupleSet` on the value read back always
copies while the ref holds it.

#rules[
```
newIORef           : a -> IO (IORef a)
readIORef          : IORef a -> IO a
writeIORef         : IORef a -> a -> IO Unit
modifyIORef        : IORef a -> (a -> a) -> IO Unit     -- strict (= modifyIORef')
modifyIORef'       : IORef a -> (a -> a) -> IO Unit
atomicModifyIORef' : IORef a -> (a -> {a, b}) -> IO b   -- new value, result
atomicModifyIORef  : IORef a -> (a -> {a, b}) -> IO b   -- = the primed one
atomicWriteIORef   : IORef a -> a -> IO Unit            -- = writeIORef
exchangeIORef      : IORef a -> a -> IO a               -- the old value out, the new in
atomicSwapIORef    : IORef a -> a -> IO a               -- = exchangeIORef
freeIORef          : IORef a -> IO Unit
sameIORef          : IORef a -> IORef a -> Bool         -- pure
```
]

== 14.8 Control.ST

A region of in-place mutation that hands back a pure value:
`runST m` is an expression of the value's type, so a sieve, a union-find or a
dynamic-programming table stays a pure function and nothing that calls it
becomes IO. The monad is plain data over a token `STWorld s` that is a type of
its own, never `World`: no IO primitive consumes it, and only `Control.ST` may
mint one or close a region (the compiler refuses `prim_stWorld` and
`prim_stClose` anywhere else). A region is one chain of effects, as
an IO program is; what it creates it frees when `runST` returns its value, so a
pure function that uses a region and is called a million times leaves nothing
behind. The value is in full normal form except functions and `Lazy`
(`MkSTRes` is a constructor), so `runST (do x <- pure (error "e"); pure 1)` is
an error here where Haskell answers 1. Every rule of `Data.IOArray` holds
inside a region (strict writes, held closures, a `Lazy` computed once); an index
error names the ST primitive. Only engine `Matrima` runs
a program that reaches `runST`; independent regions run side by
side there.

#rules[
```
data STRes s a = MkSTRes a (STWorld s)
data ST s a    = MkST (STWorld s -> STRes s a)

runST        : ST s a -> a                     -- typed by the rule below
runSTArray   : ST s (STArray s a) -> Array a     -- the array frozen at the close
pure         : a -> ST s a
bind         : ST s a -> (a -> ST s b) -> ST s b
seq          : ST s a -> ST s b -> ST s b
ap           : ST s (a -> b) -> ST s a -> ST s b
forRangeST_  : Int -> Int -> (Int -> ST s Unit) -> ST s Unit
forListST_   : [a] -> (a -> ST s Unit) -> ST s Unit
foldListST   : (b -> a -> ST s b) -> b -> [a] -> ST s b
```
]

*The typing of `runST`.* LambdaM's schemes are prenex, so `runST` is not the
rank-2 function of Haskell but a rule of the type checker: at `runST e` the
region is a rigid type variable made after `e` is inferred, `e` must have type
`ST s a` at it, and the variable may appear neither in `a` nor in any binding
outside. The errors and what to do about them:

#rules[
```
"the result type mentions this runST's region"  -- a reference or array
      in the result: read the value out inside the region instead
"the region escapes into `b` (bound outside this runST)"
      -- `f m = runST m`: apply runST where the action is built; an
      -- unsigned recursive ST function: give it a type signature
"runST must be applied to its action"            -- map runST xs, r = runST
"runST is also defined in M; write Control.ST.runST"
```
]

Two consequences of the rule: an action bound by `let` can run in one region
only (a top-level definition with a signature runs in any), and `do` blocks in
`ST` type-check without a `using` list since the resolver takes every site's
instance apart.

== 14.9 Data.STArray

`Data.IOArray` inside a region: the same primitives over the region's token,
with the ST-suffixed names, and `freeSTArray` for a store the region wants gone
before its end. A frozen array stops at 65534 elements: a region over a larger
store hands its result back in ranges (`freezeSTArrayRange`), as a list
(`getSTElems`) or as a fold. `stArraySame a b` is pure: one store or two.

#rules[
```
newSTArray      : Int -> a -> ST s (STArray s a)
readSTArray     : STArray s a -> Int -> ST s a
writeSTArray    : STArray s a -> Int -> a -> ST s Unit
numSTElements   : STArray s a -> Int                  -- pure
freezeSTArray   : STArray s a -> ST s (Array a)        -- a copy, <= 65534
thawSTArray     : Array a -> ST s (STArray s a)        -- a copy
copySTArray     : STArray s a -> Int -> STArray s a -> Int -> Int -> ST s Unit
exchangeSTArray : STArray s a -> Int -> a -> ST s a   -- the old value out, the new in
freezeSTArrayRange : STArray s a -> Int -> Int -> ST s (Array a)  -- start len
thawSTArrayRange   : Array a -> Int -> Int -> ST s (STArray s a)  -- start len
freeSTArray     : STArray s a -> ST s Unit
newListSTArray  : [a] -> ST s (STArray s a)
generateSTArray : Int -> (Int -> ST s a) -> ST s (STArray s a)
getSTElems      : STArray s a -> ST s [a]
modifySTArray   : STArray s a -> Int -> (a -> a) -> ST s Unit
swapSTArray     : STArray s a -> Int -> Int -> ST s Unit
fillSTArray     : STArray s a -> a -> ST s Unit
foldSTArrayM    : (b -> a -> ST s b) -> b -> STArray s a -> ST s b
```
]

== 14.10 Data.STRef

`Data.IORef` inside a region: one mutable cell, at the machine an `STArray` of
one slot, so everything section 14.9 says holds at index 0 (the write is
strict to full normal form, a stored closure or `Lazy` keeps its identity) and
the cell lives until `freeSTRef` or the end of its region. `sameSTRef` is pure:
two refs are the same cell or they are not. A region is one chain, so there are
no `atomic` functions. Only `Data.STRef` may use the `STRef` coercions.

#rules[
```
newSTRef      : a -> ST s (STRef s a)
readSTRef     : STRef s a -> ST s a
writeSTRef    : STRef s a -> a -> ST s Unit           -- strict in the value
modifySTRef   : STRef s a -> (a -> a) -> ST s Unit    -- strict (= modifySTRef')
modifySTRef'  : STRef s a -> (a -> a) -> ST s Unit
exchangeSTRef : STRef s a -> a -> ST s a        -- the old value out, the new in
freeSTRef     : STRef s a -> ST s Unit
sameSTRef     : STRef s a -> STRef s a -> Bool        -- pure
```
]

== 14.11 Control.Process

Processes and typed channels: a process is one World
chain, `main` the first; `spawn act` starts one more from a fresh World and
returns at once, so nothing in the parent depends on the child. A channel
(`Chan a`, a builtin type) is an unbounded FIFO owned by nobody: every holder
of the handle may write and read, and every copy of the handle names the same
queue. `writeChan` evaluates its message to full normal form (as every store
write does: functions and `Lazy` as they are) and never blocks; `readChan` takes
the oldest message or parks until one arrives, at no cost meanwhile; several
parked readers are served oldest first, and a message reaches exactly one. Two
sends by one process arrive in its order; sends by different processes in their
arrival order: a total order per channel, none across channels. A message may
carry anything of its type -- data, functions, actions, channels, sockets,
handles -- except a `World`, which the compiler refuses to put in a channel
type; a channel made in a `let` is not generalised, so one channel cannot be
read at two types. The run ends when no process can make a step: a child still
running finishes first; a child parked on a channel once `main` has answered is
dropped. `main` parked with nothing running is a deadlock, the error `Deadlock`
("Deadlock: N process(es) wait on a channel and main has no answer"). There is
no fairness: a child runs to its first park before the parent continues, and a
process that neither parks nor ends starves the others; there is no `select`
(merge two sources with forwarder processes). `tryReadChan` takes the oldest
message or answers `Nothing` at once, never parking; `Control.Clock` gives a
monotonic clock in nanoseconds and a sleep that parks the process, so a timed
read is a loop of tries between short sleeps (`readChanTimeout`, in
`Control.Process.Sync`). Section 8.5's "exactly one chain" reads "one chain per
process" from here on. Only engine `Matrima` runs a
process program; engine `Lambda` refuses it before the run. A process that
waits on a socket (`accept`, `connect`, `send`,
`recvLine`, `recvAll`) or sleeps parks and leaves the others running, so a
server process and its clients can live in
one program. The run still ends once `main` has answered and every process
has parked or ended: a server still waiting in `accept` then loses that
wait.

#rules[
```
spawn     : IO Unit -> IO Unit            -- returns at once
newChan   : IO (Chan a)
writeChan : Chan a -> a -> IO Unit         -- never blocks; the value evaluated first
readChan  : Chan a -> IO a                 -- parks until a message is there
tryReadChan : Chan a -> IO (Maybe a)       -- the oldest message, or Nothing at once

-- Control.Clock: a monotonic clock and a sleep
clockNs  : IO Int                          -- nanoseconds, monotone
sleepNs  : Int -> IO Unit                  -- parks the process
sleepMs  : Int -> IO Unit

-- Control.Process.Sync: synchronisation as channel protocols
newLock / acquire / release / withLock     -- a channel holding one token
newSem / waitSem / signalSem               -- n tokens
newSignal / raiseSignal / waitSignal       -- a latch every waiter passes
newBChan / writeBChan / readBChan          -- bounded: a permit channel beside the items
readChanTimeout : Int -> Chan a -> IO (Maybe a)  -- tries between 1 ms sleeps until the deadline

-- Control.Process.Pool: requests, joins, pipelines
data Req a b = MkReq a (Chan b)            -- the reply channel travels in the message
call       : Chan (Req a b) -> a -> IO b
serverLoop : (s -> a -> {s, b}) -> s -> Chan (Req a b) -> IO Unit
spawnJoin  : IO a -> IO (Chan a)           -- the child's result arrives on it
parMapIO   : (a -> IO b) -> [a] -> IO [b]  -- one process per element, the order kept
stage      : (a -> b) -> Chan (Maybe a) -> Chan (Maybe b) -> IO Unit
merge      : Chan a -> Chan b -> IO (Chan (Either a b))

-- Control.PrimIO.Loops: IO loops over lists
mapIO : (a -> IO b) -> [a] -> IO [b]
forIO_ : [a] -> (a -> IO Unit) -> IO Unit
```
]

= 15. Examples

== 15.1 Identity

#rules[
```
module Main

import Num.Nat

main : Nat
main = (\x . x) 0
```
]

== 15.2 Lists

#rules[
```
module Main

import Data.List
import Num.Nat

twice : Nat -> Nat
twice x = Num.Nat.plus x x

main : List Nat
main = map twice [1, 2, 3]
```
]

== 15.3 Local Bindings

#rules[
```
module Main

import Num.Nat

main : Nat
main =
  let
    square x = Num.Nat.mult x x
    add x y = Num.Nat.plus x y
  in add (square 3) (square 4)
```
]

== 15.4 Case

#rules[
```
module Main

import Data.Maybe
import Num.Nat

defaultZero : Maybe Nat -> Nat
defaultZero Nothing = 0
defaultZero (Just x) = x

main : Nat
main =
  case Just 5 of
    Nothing => 0
    Just x => x
```
]

== 15.5 Do

#rules[
```
module Main

import Data.Maybe
import Num.Nat

main : Maybe Nat
main = do
  x <- Just 2
  y <- Just 3
  Just (Num.Nat.plus x y)
```
]

== 15.6 Parallel Quicksort Shape

#rules[
```
quicksort (Cons x xs) =
  let tuple = partition x xs in
  let sortedLeft = quicksort ('1 tuple) in
  let sortedRight = quicksort ('2 tuple) in
  concat sortedLeft (Cons x sortedRight)
```
]

The two recursive calls are independent, so engine `Matrima` runs them side by side
while `concat` waits for both: the branching of the recursion is the
parallelism, and no marker is needed.
