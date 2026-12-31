#set document(
  title: "Massimult Endpoint Protocol",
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
      Massimult Endpoint Protocol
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
#let doc-title = [Massimult Endpoint Protocol]
#let doc-subtitle = [the job a client hands to an endpoint, its result, the routes of a service]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-12-31]),
  ([Status], [Normative; level 2]),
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

This is the contract between a client and an endpoint of engine `Matrima`,
for the writer of either: the job a client hands over, the result an endpoint
gives back, and the routes of an endpoint that is a service. How the client is
used is the matter of `docs/client-manual`; program and value travel as
LambdaBase text (`docs/lambdabase-language-manual`).

= 1. The parties

A _client_ compiles a program to LambdaBase and keeps its types. An _endpoint_
takes the program as a job, evaluates it and gives back a result: the value as
a LambdaBase term and the figures of the run. An endpoint is a program of the
client's machine, called as section 2 says, or a _service_ behind an address
(section 8); both take the same job and give the same result.

In this repository `src/Massimult/Job.idr` reads and writes the files,
`src/Massimult/Endpoint.idr` calls a local endpoint, `src/Massimult/Cloud.idr`
goes the way to a service, and `tests/endpoint` shows a job and its results.
The client `LambdaMachine` is an endpoint too, the reference one (section 7).

A job has a level, the key `protocol` of its options (section 3). Section 9
says what the level covers and when it rises; this document describes level 2.

= 2. The call

#rules[
```
PROGRAM run --job DIR --result DIR
```
]

The endpoint reads the job from the one directory and writes the result into
the other; both exist when it is called. A second call, `PROGRAM describe
--result DIR`, asks the endpoint what it is (section 10). It ends with status 0 when it has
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

= 3. options.json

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
  [`protocol`], [the job's level, 1 (section 9). An endpoint takes the levels from its oldest to its own and refuses the rest.],
  [`client`], [the client's version and build, a text],
  [`stdlib`], [the digest of the client's standard library (`--stdlibDigest` prints it), or `""`. An endpoint that holds library code of its own uses it only for a client with the same library.],
  [`threads`], [workers; 0 leaves the number to the endpoint],
  [`profile`], [one of the endpoint's profiles by name; `""` is its default],
  [`hints`], [the lines for the endpoint that the program's files carry (the LambdaBase manual, section 12), each as its text alone; those of the source first, then those of `--hint`. What they say is the endpoint's own matter.],
  [`roots`], [the modules the program holds whole (`--keepModule`, or what the endpoint asked for)],
  [`limits`], [what the run may take at most, each key optional: `core-seconds`, `wall-seconds`, `memory-kib`, `cells`, `output-bytes`, `value-bytes`. A key that is left out leaves that limit to the endpoint.],
)

The form is closed: an endpoint refuses a key it does not know, and a number
that is not whole where a count stands.

= 4. program.lbs

One LambdaBase module in format 2 (`docs/lambdabase-language-manual`, section
13) with a `(main NAME)` header and no imports: the program is whole, the
functions of the standard library that it reaches included, and those of the
modules named in `roots`. It carries no lines for the endpoint; they are in the options.

= 5. result.json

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

= 6. value.lbs

One LambdaBase term, the normal form of `main`, in the term syntax of the
program. The client reads it back with the types of the program, which never
left it. Three forms occur in a value only
(`docs/lambdabase-language-manual`, section 13.4): `(double-bits HEX)` for a
double that has no numeral, `(handle KIND N)` for a file, a socket or a store
that the value still holds, and `(hole <function>)` where the value is a
function.

= 7. The reference endpoint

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
refusals, and the answers of an endpoint that asks for modules, ends a run and
names an error. Of itself it says that it takes levels 1 to 2, has no profile but its
default and rests on nothing (section 10).

= 8. A service

A service is an endpoint behind an address: it takes the job of sections 3
and 4 over HTTPS, runs it when its turn in the service's one queue has come,
and gives the result of sections 5 and 6. What a job at a service may do and
what it costs is said for the user in `docs/client-manual`, section 5.

== 8.1 The token

An account has a _token_, 64 hex digits, which the service's operator hands
out. Every request carries it in the header `Authorization: Bearer TOKEN`. A
job that is not the caller's does not exist for him.

== 8.2 The routes

All under the service's address.

#table(
  columns: (auto, 1fr), stroke: 0.4pt + luma(200), inset: 5pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [route], [answer],
  [`GET /capabilities`], [what the service says of itself, with the keys of section 10 (`name`, `build`, `protocols`, `profiles`, `parts`), and `largest` (the largest limits and workers), `defaults`, `max-program-bytes`, `max-stdin-bytes`],
  [`POST /jobs`], [a multipart form with the parts `options` and `program` (sections 3 and 4) and, if the job has input, `stdin`, or in its place the part `input` with the text `open` for input that comes later (8.4). 202 with `{"id": ..., "position": ...}`; 400 not a job; 401 no account for the token; 402 the quota is used up; 411 no length; 413 too large; 429 the account has a job that is not done],
  [`GET /jobs/ID?wait=S`], [`state` (`queued`, `running`, `done`), `position` (the jobs before this one), `core-seconds`, `output-bytes` (the length of the output so far), `wants-input` (8.4; with `seen=N` beside `wait` the answer comes also when the program waits for input, and when the output is longer than N bytes), and `result` (section 5) when the job is done. With `wait` the answer comes when the job is done, or after S seconds (60 at most)],
  [`GET /jobs/ID/output?from=N`], [the bytes the program wrote to its standard output, from byte N],
  [`POST /jobs/ID/input`], [for a job whose input is open: the body's bytes are the next of its input, 204; with `?end=1` the input ends. 409 the job does not run, its input is not open, or the program has not read what was sent before; 411 no length; 413 too much at once, or more input in all than the `stdin` of a job may hold],
  [`GET /jobs/ID/value`], [the value's term (section 6), of a job with the status `ok`],
  [`DELETE /jobs/ID`], [ends the job; the time used is charged],
  [`GET /account`], [`name`, `quota-core-seconds`, `used-core-seconds`, `job-core-seconds` (the most one job may take)],
)

An id is 32 hex digits; a client checks the form before it puts one into an
address.

== 8.3 The client's way through the routes

`LambdaMachine` posts the job, asks for its state with `wait=30` until it is
done, after each answer fetches the output since the last byte and writes it
to its standard output, and at the end reads the result and, if there is one,
the value. It counts the bytes of the output as it gets them: an answer need
not name its length. Unless the input stays open (8.4), it reads its standard
input to its end before it posts the job: a job whose result is
`needs-modules` is posted once more, a new job, and carries the same `stdin`
again.

== 8.4 A dialogue

A job posted with the part `input` reads an input that stays open. The
service gives the program what the client sends with `POST /jobs/ID/input`,
in order, and the end of the input when the client sends `?end=1`. It knows
when the program waits for input and has had all that was sent: then
`wants-input` is true, and a wait with `seen` is answered at once.

A service bounds such a wait. After a time of its own (a minute, unless its
operator set another) it ends the input, and the program reads the end. The
time a program waits counts toward the job's wall limit like any other.

`LambdaMachine` keeps the input open when its standard input is a terminal,
and with `--dialogue`. It waits with `seen`, writes the new output, and each
time `wants-input` is true it reads one line of its standard input and sends
it, at the end of its input the end. While no line is there it looks at the
job from time to time, and reads no line once the job is done or wants no
input any more; where the service has ended the input, it says so. A job
that is posted once more starts its dialogue anew: nothing went to the first.

= 9. The level

The level is one whole number. It stands for all that a client and an endpoint
take from each other: the form of the options and of the result (sections 3
and 5), the LambdaBase text of program and value with its operations and what
each of them yields (`docs/lambdabase-language-manual`,
`docs/specs/primitive-semantics-spec`), the hint lines, the errors by name.

- A client states the level it was built for, in `protocol`.
- An endpoint takes the levels from its oldest to its own. It reads the level
  before anything else of a job: a job of a later level may hold a key or an
  operation that it cannot read. A job of a level it does not take is
  `refused` with the name `protocol`, and the text holds the endpoint's levels
  and the job's.
- The level rises with every change by which an endpoint of the level before
  could misread a job, or a client a result, and with everything a job can
  newly ask for: an operation, a key, a hint. An endpoint keeps the earlier
  levels as long as it reads them right.

So an endpoint is brought to a new level before its clients are, and a client
that is newer than its endpoint is told so by the refusal.

The levels so far:

/ level 1: since 2026-12-26. The job and its result, without the dialogue of section 8.4.
/ level 2: since 2026-12-31. A job at a service may keep its input open (section 8.4): the part `input` of a posted job, `seen`, `output-bytes` and `wants-input` of a job's state, the route for a job's input.

In this repository the level is `protocolVersion` of `src/Massimult/Job.idr`.
The case `tests/job_level` holds a checksum of the files that define a job
beside the level and fails when they change, until the level was looked at:
raised with its line in the list above, or recorded as it is.

= 10. What an endpoint says of itself

#rules[
```
PROGRAM describe --result DIR
```
]

The endpoint writes the file `endpoint.json` into the directory, which exists,
and ends with status 0. A service gives the same keys in its capabilities
(section 8.2).

Its keys:

/ `name`: the endpoint's name and version, a text.
/ `build`: which build it is, a text. It is shown and never compared.
/ `protocols`: the levels of a job it takes (section 9).
/ `profiles`: its profiles by name, the default left out.
/ `parts`: what the endpoint itself rests on, a list. Each part has `name` and `build`, texts; `ok`, whether the endpoint can work with it; `note`, a text on what the two take from each other.

This form is open: a reader takes the keys it knows, and only `protocols` must
be there. `LambdaMachine --describe` asks the endpoint and prints the chain,
one line for the client, one for the endpoint and one for each part, with
`fits` or `DOES NOT FIT`; its status is 1 when the endpoint does not take the
client's level or a part is not `ok`. An endpoint from before this call writes
no file, and the client says so.
