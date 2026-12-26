#set document(
  title: "Primitive Semantics",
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
      Primitive Semantics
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

// The normative statement of an invariant.
#let statement(body) = block(
  width: 100%,
  fill: luma(247),
  stroke: (left: 2.5pt + rgb(70, 120, 190)),
  inset: (x: 11pt, y: 9pt),
  radius: 2pt,
  breakable: false,
  [#set par(justify: true); #body],
)

// The title block. The web page (docs/site.sh builds it with --input web=1) has no page to
// centre it on: there the same facts are a heading and a table.
#let web = sys.inputs.at("web", default: "") != ""
#let doc-title = [Primitive Semantics]
#let doc-subtitle = [what a primitive operation of LambdaBase yields]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-12-24]),
  ([Status], [Normative; the public edition]),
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

This document says what each primitive operation of LambdaBase yields on primitive data: the
arithmetic, the strings, the effects, the tuples, the stores, the regions and the processes,
and the errors an operation ends an evaluation with. The reduction rules of an engine decide
*when* a primitive fires; this document decides *what it yields*. Every statement is
normative: where an engine disagrees with it, the engine has a bug.

Two engines stand behind the client: engine Lambda, the reference evaluator inside it, and
engine Matrima, reached through an endpoint. Engine Lambda runs the pure operations, files,
standard input and output, sockets and the clock; the tuple operations of §11, the stores of
§12, the regions of §13 and the processes of §14 run on engine Matrima only: engine
Lambda refuses a program that reaches a store, a region or a process before it starts, and
ends with an error where a program applies a tuple operation. Where both run an
operation they agree on its result to the bit. Section numbers of "the manual" are the
LambdaM language manual's. The types of the operations are part of the static semantics
(`typechecking-spec` §6, PRIM); they are repeated here where they say what an operation does.


= 1. The strict-primitive contract

The arithmetic operations — `plusInt subInt mulInt`, the comparisons
`eqInt neInt ltInt leInt gtInt geInt`, the division trio `quotInt remInt modInt`, the bit
operations `andInt orInt xorInt shiftLInt shiftRInt ushiftRInt`, their IEEE-754 binary64
siblings `plusDouble subDouble mulDouble divDouble` and `eqDouble … geDouble`, and the
conversions of one argument `intToDouble doubleToInt` — are the one deliberately strict
construct in an otherwise lazy language. Their contract, the same on every engine: both
arguments are evaluated *left to right*, both are always evaluated (there is no short
circuit: `mulInt 0 ⊥` diverges), integer arithmetic wraps two's-complement at 64 bits, and an
operation counts exactly *one* reduction — the evaluation of each argument counts its own
reductions, as the evaluation of a scrutinee does. An integer and a double are evaluated
completely when they are evaluated at all, and the result is shared like any value.


= 2. Booleans

*Comparisons return `Data.Bool.Bool`*, the library's type, with its constructors in
alphabetical order: `False` is the first, `True` the second. A program that consumes the
result of a comparison must `import Data.Bool`.


= 3. Integer division and bit operations

*Division follows R7RS*: `quotInt` truncates toward zero, `remInt` takes the dividend's
sign, `modInt` the divisor's (floored). The smallest integer divided by −1 wraps to itself
under `quotInt`; the corresponding `remInt` and `modInt` are 0. *Division by zero* is an
error, not a value: the evaluation ends with `DivisionByZero` (the appendix).

*Bit operations* act on the 64-bit two's-complement pattern: `andInt`, `orInt`, `xorInt`,
and the shifts `shiftLInt` (wrapping), `shiftRInt` (arithmetic: the sign fills) and
`ushiftRInt` (logical: zeros fill). The shift count is clamped into [0, 64], as `strTake`
clamps its count: a count of 64 or more shifts every bit out (0, or −1 for `shiftRInt` of a
negative number), a negative count shifts by 0. No shift is undefined and none is an error.


= 4. Doubles

*Doubles are IEEE-754 binary64.* `divDouble 1.0 0.0` is `+inf.0`, `0.0/0.0` is a NaN, and a
comparison with a NaN follows the unordered rule and is no error: `eqDouble`, `ltDouble`,
`leDouble`, `gtDouble` and `geDouble` are all `False`, while `neDouble` — the negation, not
an ordered test — is `True`. A double's _identity_, where an engine shares equal values, is
its *bit image*: a NaN is equal to itself there, and `-0.0` and `0.0` stay two values. A
literal needs a decimal point (`3.14`, `1.5e-3`); an integer literal never becomes a
double — convert explicitly. `doubleToInt` truncates toward zero and ends the evaluation with
`InvalidConversion` for a NaN, an infinity or a value outside the 64-bit integers.


= 5. Conversions and exact Double math

`intToStr` prints plain decimal, the smallest integer exactly. `strToInt` reads a numeral of
§6: an exact integer numeral wraps two's-complement to 64 bits like arithmetic; an inexact
one (a point, an exponent or a `|N` suffix) is read as a double, truncated toward zero, then
wrapped; a ratio `n/d` is the exact quotient truncated toward zero, then wrapped; a string
that is no numeral is 0. Only a numeral without an integer — an infinity or a NaN: `+inf.0`,
`-nan.0`, `1e400` — ends the evaluation with `InvalidConversion`.

`sqrtDouble` is correctly rounded, hence the same to the bit everywhere — the reason the
transcendental functions (exp, log, sin) are deliberately absent: no two implementations
agree on those bit for bit. `floorDouble`, `ceilDouble` and `truncDouble` are exact;
*`roundDouble` rounds a tie to even*.


= 6. Printing and parsing doubles

*`doubleToStr` prints the shortest digits that read back as the same double*, which are
unique, in this form: fixed notation when the decimal point lies between two places left of
the first digit and ten places right of it, else `d[.ddd]e<exponent>` with no `+` and no `.0`
on a mantissa of one digit; fixed notation keeps at least one digit after the point; the
specials print `+inf.0`, `-inf.0`, `+nan.0` and `-0.0`; a subnormal carries the suffix `|N`,
N the number of its significant bits. Where two shortest digit strings read back alike (an
exact decimal midpoint) the last digit is rounded up.

`strToDouble` yields the numeral's correctly rounded value (an exact numeral is converted
from its exact value, so `-0` is `0.0`), the four specials, and `0.0` for a string that is no
numeral — it is never an error. `strToInt` (§5) reads the same grammar:

```
numeral  = sign? (digits ('.' digit*)? | '.' digits) exponent? width?
         | sign? digits '/' digits        -- a ratio
         | ('+' | '-') ('inf.0' | 'nan.0')
exponent = [eEsSfFdDlL] sign? digits      -- read as 'e'
width    = '|' digits                     -- the precision suffix: ignored
```

A numeral is exact iff it has no point, exponent or width. A string starting with `#` is no
numeral, nor is a ratio with a zero denominator; whitespace, `_` and a hex prefix are never
accepted, and there is no length limit. A ratio's double is the quotient of its correctly
rounded parts, exact when both are below 2#super[53]. A width is ignored whatever its value;
only a subnormal is printed with one, and that one reads back.


= 7. Strings

*A string is a sequence of Unicode code points.* The twelve operations are `strLength`,
`codePointAt`, `strFromCodePoint`, `strTake`, `strDrop`, `strAppend` and `eqStr` … `geStr`.
*All counts and indices are code points, never bytes.* The count comes first:
`codePointAt n s`, `strTake n s`, `strDrop n s` (the convention of `Data.List`). `strTake`
and `strDrop` clamp `n` into `[0, strLength s]` — they are total. `codePointAt` outside
`[0, strLength s)` ends the evaluation with `IndexOutOfRange`; `strFromCodePoint` of a
number that is no scalar value (below 0, above 0x10FFFF, or a surrogate D800–DFFF) with
`InvalidConversion`. Comparisons are lexicographic by code point. Two strings are equal iff
their code point sequences are; no normalisation is ever performed. Every operation that
yields a string yields a new one; none shares with its operands in a way a program can see.

A string has a largest size: `strAppend` whose result would pass 2#super[32] − 1 bytes of
UTF-8 ends the evaluation with `OtherError`, and a string that a file, a socket or the
standard input returns in one operation holds at most 524 272 bytes.


= 8. Effects

Effects are threaded, not sequenced by an engine: each effectful operation takes the World as
its last argument and returns a new World (paired with the payload for a read or an open), so
the *order* of effects is the data dependence of the World chain, and an effect is performed
exactly once, when its saturated application is demanded. The static rule that a World is
used at most once is `typechecking-spec` §11.

== 8.1 Standard input and output

`prim_putStr`, `prim_putErr` and `prim_getLine` write to the client's standard output and
error and read a line of its standard input, also when the program runs at an endpoint.
`prim_getChar : World -> {Int, World}` reads one code point, −1 at the end of the input;
`prim_stdinEof : World -> {Int, World}` is 1 iff a read has hit the end, and reads nothing.
All read one stream, so a program may mix them: a line read leaves the end flag set only when
the stream ended without a line end. Bytes that are not UTF-8 (a bad lead or continuation
byte, a sequence cut short, an overlong form, a surrogate, a value past U+10FFFF) are a
`FileError` ("prim\_getChar: invalid UTF-8 on stdin"); the bytes up to the bad one are
consumed.

== 8.2 Files

The file operations (manual §8.5) open, read, write and close a file through a handle, a
`Port`. A handle is a number that is never used twice in a run; what a program leaves open is
flushed and closed when the run ends, an error's end included. A failure ends the evaluation
with `FileError` and its message.
`prim_readChar : Port -> World -> {Int, World}` and
`prim_fileEof : Port -> World -> {Int, World}` are `prim_getChar` and `prim_stdinEof` on a
file: one code point by the same decoding (−1 at the end; "prim\_readChar: invalid UTF-8 in
file", "prim\_readChar: read error"), and the file's end flag. With the flag a reader can tell
a last line without its line end from one with it, which `prim_readLine` strips either way.

== 8.3 Sockets

The TCP operations (manual §8.6) follow the scheme of the files: a `Socket` is a handle of
its own kind, closed when the run ends. They run where the program runs: at an endpoint the
connection is the endpoint's, not the client's. Text is sent as UTF-8 and decoded once over a
whole received run, never per chunk; bytes that are not UTF-8 are a `SocketError`. A failure
ends the evaluation with `SocketError` and its message. `prim_sockListen 0` binds a port the
system chooses and returns it; a connect before the accept is safe through the listen
backlog. On engine Matrima an accept, a connect, a send or a receive that has to wait holds
up only the process it is in (§14).


= 9. User errors

*`error : String -> a` ends the evaluation with `UserError` and its message.* It is strict in
the message, which is evaluated like any argument before the error is raised. On engine
Matrima a message of more than 511 bytes is cut there. `*Crash "msg"` is sugar for
`error "msg"`. Engine Lambda prints the message and ends its process.


= 10. Handles in a value

A `Port`, a `Socket`, a channel, a store and a region token name something that ends with the
run. A value that holds one cannot be read back with its type and is refused
(`LiteralReconstructionError`).


= 11. Tuple operations

*Six operations index a tuple at run time.* A tuple `{a, b}`, the array literal `#[a, b]` and
the fields of a constructor are one kind of value, and the source type `Array a` (one
parameter, homogeneous, without its length; manual §10.8) is what makes a run-time index
typable. The operations, with their strict arguments and their 0-based `Int` indices:

#table(
  columns: (auto, auto, 2.6fr, 0.8fr), stroke: 0.4pt + luma(200), inset: 6pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [Operation], [Arguments], [Type], [Strict in],
  [`tupleLength`], [1], [`Array a -> Int`], [`t`],
  [`tupleGet`], [2], [`Array a -> Int -> a`], [`t, i`],
  [`tupleSlice`], [3], [`Array a -> Int -> Int -> Array a` (start, len: a copy of the range)], [`t, s, l`],
  [`tupleSet`], [3], [`Array a -> Int -> a -> Array a` (the value is never evaluated)], [`t, i`],
  [`tupleSetRange`], [5], [`Array a -> Int -> Array a -> Int -> Int -> Array a` (dst dstStart src srcStart len)], [all five],
  [`tupleNew`], [2], [`Int -> a -> Array a` (n copies of a lazy value)], [`n`],
)

Each is *one* reduction, whatever the size of the tuple; the names are reserved and need no
import. They depart from §1 in one respect: strictness is per argument. A tuple argument is
evaluated to a tuple — never into its fields, so `tupleGet` never evaluates a sibling of the
field it returns — an index to a number, and the value `tupleSet` or `tupleNew` writes is
not evaluated at all: it is stored as it is and evaluated when the field is demanded, or
never. `tupleSetRange` reads the source range before it writes anything, so overlapping
ranges and `dst = src` are allowed. `Data.Array` (manual §14.5) is the library over them.

Errors: an index or a range outside the tuple (`i ∉ [0, n)`; `start < 0`, `len < 0` or
`start + len > n`, on both ranges of `tupleSetRange`) and a `tupleNew` size outside
`[0, 65534]` end the evaluation with `IndexOutOfRange`. A tuple has at most 65534 fields; a
longer literal is refused when the program is loaded. `tupleNew n v` may end with
`OtherError` when `v` is already shared and `n` is large: the machine bounds how often one
value is held.


= 12. Stores

*Ten operations back `Data.IOArray` and `Data.IORef` (manual §14.6 and §14.7).* An
`IOArray a` is a *handle* to a store the program changes in place. A store has a number that
is given once in a run and never again, and a length that does not change. Seven operations
are effects and take the World as their last argument; the length and the comparison are
pure. An `IORef a` is a store of one slot: its type and its two coercions are compiled away
after inference, so `Data.IORef` is these operations at index 0, with `ioArraySame`.

#table(
  columns: (auto, auto, 3fr), stroke: 0.4pt + luma(200), inset: 6pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [Operation], [Arguments], [Type],
  [`prim_ioArrayNew`], [3], [`Int -> a -> World -> {IOArray a, World}` (n copies of the value)],
  [`prim_ioArrayRead`], [3], [`IOArray a -> Int -> World -> {a, World}`],
  [`prim_ioArrayWrite`], [4], [`IOArray a -> Int -> a -> World -> World`],
  [`prim_ioArrayExchange`], [4], [`IOArray a -> Int -> a -> World -> {a, World}` (the old value out, the new one in)],
  [`prim_ioArrayFreeze`], [2], [`IOArray a -> World -> {Array a, World}` (a copy)],
  [`prim_ioArrayFreezeRange`], [4], [`IOArray a -> Int -> Int -> World -> {Array a, World}` (start, len: a copy of the range)],
  [`prim_ioArrayThaw`], [2], [`Array a -> World -> {IOArray a, World}` (a copy)],
  [`prim_ioArrayThawRange`], [4], [`Array a -> Int -> Int -> World -> {IOArray a, World}` (start, len: a copy of the range)],
  [`prim_ioArrayCopy`], [6], [`IOArray a -> Int -> IOArray a -> Int -> Int -> World -> World` (dst dstStart src srcStart len)],
  [`ioArrayLength`], [1], [`IOArray a -> Int` (pure)],
  [`prim_ioArrayFree`], [2], [`IOArray a -> World -> World`],
  [`ioArraySame`], [2], [`IOArray a -> IOArray a -> Bool` (pure: one store or two)],
)

Each is one reduction, whatever the size of the store. *A write is strict*: the value of
`New`, `Write` and `Exchange` and the tuple of `Thaw` are evaluated to full normal form
before the operation happens (the fields of a constructor and of a tuple; a function or a
`Lazy` as it is), so an `error` inside a written tuple is raised at the write, never at a
read. A stored value keeps its identity: a `Lazy` read twice and forced twice is computed
once. A store is never a tuple and is never handed out: `Freeze` copies, `Thaw` copies, and
`Copy` reads its whole source range before it writes, so overlapping ranges and `dst = src`
are allowed. A store lives until `Free` or the end of the run; `ioArrayLength` answers for a
freed store too.

Errors: an index outside `[0, n)`, a copy range outside either store, a `New` length outside
`[0, 2³² − 1]`, a `Freeze` of more than 65534 slots and any use of a freed store (a second
`Free` included) end the evaluation with `IndexError` and a message that names the operation
("prim\_ioArrayRead: the store was freed"); a store the run's cell limit has no room for with
`RunOutOfMemory`, before anything is allocated; a `Thaw` of a value that is no tuple with
`OtherError`. The element type may not reach a `World` through data (`typechecking-spec`
§11.2).


= 13. Regions

*The operations of `Control.ST`, `Data.STArray` and `Data.STRef` (manual §14.8 to §14.10)* are
those of §12 over a region's token, `STWorld s`, in the place of the World:
`prim_stArrayNew`, `prim_stArrayRead`, `prim_stArrayWrite`, `prim_stArrayExchange`,
`prim_stArrayFreeze`, `prim_stArrayFreezeRange`, `prim_stArrayThaw`, `prim_stArrayThawRange`,
`prim_stArrayCopy`, `stArrayLength`, `prim_stArrayFree` and `stArraySame`, with the types of
the table above over `STArray s a` and `STWorld s`. Two more are the region's own:
`prim_stWorld : STWorld s`, the token a region starts with, and
`prim_stClose : STWorld s -> a -> a`, which ends it: it frees every store the region made
and yields the value, which it does not evaluate.

A store belongs to the region that made it. A store of the World in a region's operation, a
region's store in an operation of the World, or a store of another region ends the evaluation
with `IndexError` ("the store belongs to another region"), as do the index and length errors
and any use of a freed store, one freed by the close included: after `runST` has answered, a
function that kept a handle finds its store freed. The operations of a region are no effects
to the program around it: a function that uses `runST` is pure. `STRef s a` is a store of one
slot after inference, as `IORef` is. The static rule for `runST` is `typechecking-spec` §9.


= 14. Processes and channels

*The operations of `Control.Process` (manual §14.11).* A channel is a handle made by
`prim_chanNew` only, never written in a source; it names a queue of messages and a queue of
waiting receivers. A process is a World chain.

#table(
  columns: (auto, auto, 3fr), stroke: 0.4pt + luma(200), inset: 6pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [Operation], [Arguments], [Type],
  [`prim_spawn`], [2], [`(World -> World) -> World -> World` (the child's chain from a World of its own; the parent's World back at once)],
  [`prim_chanNew`], [1], [`World -> {Chan a, World}`],
  [`prim_chanSend`], [3], [`Chan a -> a -> World -> World` (the message in full normal form; never waits)],
  [`prim_chanRecv`], [2], [`Chan a -> World -> {a, World}` (the oldest message; waits for one)],
  [`prim_chanTryRecv`], [2], [`Chan a -> World -> {Int, a, World}` (the oldest message under the flag 1, or the flag 0 and a placeholder; never waits)],
  [`prim_clock`], [1], [`World -> {Int, World}` (a monotonic clock in nanoseconds)],
  [`prim_sleep`], [2], [`Int -> World -> World` (at least that many nanoseconds)],
)

`prim_spawn` starts the child and gives the parent its World back first; the child runs to
its first wait. A `prim_chanRecv` on an empty channel waits: the process stops until a
`prim_chanSend` on that channel hands it the message, and it runs next. Messages leave a
channel in the order they were sent; receivers are served in the order they came. A send
evaluates the message to full normal form, as a write to a store does (§12). The channel
operations are effects. A sleep and a waiting socket operation (§8.3) hold up their own
process only; the clock and the sleep also run on engine Lambda, which has one process.

*The end.* When no process can make a step the run is over. A child that is still running
finishes first. Receivers that still wait when `main` has its answer are dropped. When every
process waits and `main` has no answer, the evaluation ends with `Deadlock` ("N process(es)
wait on a channel and main has no answer"). A message type from which a `World` is reachable
is refused when the program is loaded, and a channel made in a `let` whose right-hand side is
no value is not generalised (`typechecking-spec` §10 and §11.2).


= Appendix — Errors by name

An evaluation that does not end with a value ends with one of these errors
(`LambdaBase.EvalError` in the library; `error.name` in the result of a job). Some carry a
text: the program's own for `UserError`, the operation's message for the others.

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 6pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [Error], [Raised by],
  [`RunOutOfReductions`], [the limit of reductions of a run was reached],
  [`RunOutOfMemory`], [the limit of cells of a run was reached; a store that the limit has no room for (§12)],
  [`DivisionByZero`], [`quotInt`, `remInt` or `modInt` with a zero divisor (§3)],
  [`InvalidConversion`], [`doubleToInt` of a NaN, an infinity or a value out of range (§4); `strToInt` of an infinite or NaN numeral (§5); `strFromCodePoint` of a number that is no scalar value (§7)],
  [`IndexOutOfRange`], [`codePointAt` outside the string (§7); a tuple operation's index or range outside the tuple, or a `tupleNew` size outside `[0, 65534]` (§11)],
  [`IndexError` with a message], [an index, a range or a length of a store operation; a store of another region; a freed store (§12, §13)],
  [`UserError` with the message], [`error` (§9)],
  [`FileError` with a message], [a file operation that failed; input that is not UTF-8 (§8.1, §8.2)],
  [`SocketError` with a message], [a socket operation that failed; received bytes that are not UTF-8 (§8.3)],
  [`Deadlock`], [every process waits on a channel and `main` has no answer (§14)],
  [`OtherError`], [a string past its largest size (§7); `tupleNew` over a value held too often (§11); a `Thaw` of a value that is no tuple (§12); an error an engine has no name for],
)

An endpoint returns the name of the error, and its text where the text is the program's own
or an operation's message; for the rest it keeps the text and returns the number it is kept
under.
