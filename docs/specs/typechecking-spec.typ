#set document(
  title: "Type checking of LambdaM — Specification",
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
      Type checking of LambdaM — Specification
      #h(1fr) Version 1.0
      #v(-6pt)
      #line(length: 100%, stroke: 0.4pt + luma(200))
    ]
  },
)

#set text(font: ("New Computer Modern", "DejaVu Serif"), size: 10pt, lang: "en")
#set par(justify: true, leading: 0.62em)

#show raw: set text(font: "DejaVu Sans Mono", size: 8.4pt)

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

// Rules: monospace, tinted, alignment preserved.
#let rules(body) = block(
  width: 100%,
  fill: luma(248),
  stroke: (left: 2pt + luma(190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  body,
)

// A consequence of the rules that an implementer must not overlook.
#let note(body) = block(
  width: 100%,
  fill: rgb(240, 245, 252),
  stroke: (left: 2.5pt + rgb(70, 120, 190)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  [#text(weight: "bold", size: 8.5pt, fill: rgb(40, 80, 140))[NOTE] \ #body],
)

// A normative statement.
#let statement(body) = block(
  width: 100%,
  fill: rgb(252, 247, 240),
  stroke: (left: 2.5pt + rgb(190, 120, 40)),
  inset: (x: 10pt, y: 8pt),
  radius: 2pt,
  breakable: true,
  body,
)

// ─────────────────────────────────────────────────────────────────────────────

// The title block. The web page (docs/site.sh builds it with --input web=1) has no page to
// centre it on: there the same facts are a heading and a table.
#let web = sys.inputs.at("web", default: "") != ""
#let doc-title = [Type checking of LambdaM]
#let doc-subtitle = [Specification]
#let doc-facts = (
  ([Version], [1.0]),
  ([Date], [2026-11-29]),
  ([Status], [Normative; supersedes the text of 2026-06-05 (version 0.5.2)]),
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
      width: 62%,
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
    #v(1.0cm)
  ]
}

= 1. Scope

This document specifies the static semantics of LambdaM: the type inference the compiler runs
on a program after its surface forms are desugared and its names are qualified, and the checks
that follow inference. A program the rules accept has a type for every term and a scheme for
every top-level name; a program they reject is refused with the errors of §12 before any
engine sees it.

It defines:

- the types, schemes and environments (§2) and the state inference carries (§3);
- unification (§4), instantiation and generalisation (§5);
- the typing of terms (§6), of declarations (§7) and of a program (§8), including the
  resolution of overloaded names and of number literals;
- the rule for `Control.ST.runST` (§9) and the value restriction over handle types (§10);
- the checks after inference: the linear World, stores without a World, the private
  coercions (§11).

It does *not* define:

- the surface desugarings that run before inference — `do`, idiom brackets, bang patterns,
  `if`, underscores, `using` scopes and the preferred-number literals (language manual §13);
  the checker never sees those forms;
- name qualification (`LambdaMachine/Transform/Qualify.idr`): which names a module sees, the `using`
  resolution, the errors `NotFound`, `Ambiguous` and `IllegalQualified`. This document takes a
  qualified program, in which an unqualified name is at most *ambiguous* between candidates
  of equal rank (§6, AMB);
- the types of the primitive operations (`primitive-semantics-spec`: every `prim_*` and
  reserved lexeme has one closed type or one type scheme there);
- what happens after the checks: `Lazy` compiled away (`LambdaMachine/Transform/EliminateLazy.idr`, language
  manual §10.18) and pattern-match coverage (`LambdaMachine/Compile/Patterns.idr`,
  `PatternMatching.idr`: `CoverageFailure`, `IncompletePattern`, `UnreachablePattern`,
  `RepeatVariable`).

== Conformance

An implementation conforms to this document when it accepts exactly the programs these rules
type, assigns every top-level name a scheme equal to the one derived here up to the renaming
of quantified variables, and refuses every other program with an error of §12 at the position
these rules name. The order in which errors of independent declarations are reported is not
prescribed.

== Code anchors

Idris paths are relative to `src/`. The syntax is `LambdaMachine/Lang.idr`; the types,
environments, unifier, instantiation and generalisation are `LambdaMachine/Types.idr`; the rules of §6 to §9
are `LambdaMachine/InferTypes.idr` (`infer`, `inferLet`, `inferBinding`, `inferMutualBinding`,
`inferDecl`, `inferProg`, `resolveOverloaded`, `literalTypesToTys`, `inferProgControl`);
§11 is `LambdaMachine/CheckWorld.idr`; the warnings of §12 are `LambdaMachine/Check.idr`. The language manual's §12 is
the user's summary of this document, its §14.8 the user's text of §9.

= 2. Syntax

What reaches the checker, after desugaring and qualification (`LambdaMachine/Lang.idr`):

#rules[
```
x, y        term variables (qualified: Module.name, or a local binder)
C           constructors (qualified)
?h          holes
n           a natural number
k           a literal: an integer, a double (with a point), a string,
            crash "text", or the unit literal
p           prim: a reserved lexeme (primitive-semantics-spec)

t ::= x | C | ?h | k | p
    | \pat. t                        abstraction over a pattern
    | t t                            application
    | let b1 ... bn in t             bindings, grouped by name into clauses
    | case t of alt1 ... altn        alternatives  alt ::= pat => t
    | {t1, ..., tn}                  tuple ({} is the unit value)
    | 'n t                           selection of a tuple component (n >= 1)
    | #[t1, ..., tn]                 array literal
    | x?                             an ambiguous name, candidates x1 .. xm

b ::= x pat1 ... patm = t           a clause of x (m >= 0)

pat ::= x | C pat1 ... patn | {pat1, ..., patn}
```
]

`if`, `do`, idiom brackets, bang patterns and `using` do not reach inference (an occurrence is
an internal error). The array pick `#n` and array patterns are refused (§6, PICK).

Types, schemes and environments:

#rules[
```
τ ::= α | α!            a type variable, flexible or rigid
    | τ -> τ            function type
    | T τ1 ... τn       type constructor at its arity

σ ::= ∀ α1 ... αn. τ   a scheme (prenex; n may be 0)

Γ ::= · | Γ, x : σ | Γ, C : σ | Γ, T : n      schemes of variables and
                                               constructors; the arity
                                               (kind) of a type constructor
```
]

A type variable written by the user in a type annotation or a data declaration is *rigid*
(`LambdaMachine/Parser.idr`: every `TVar` it builds); a variable the checker makes is *flexible*. Rigidity
decides unification (§4): a rigid variable stands for an unknown but fixed type and is never
solved.

== The builtin environment

Inference starts from `LambdaMachine/Types.idr :: primEnv`: the type constructors below at their arities and
the schemes of the builtin constructors.

#rules[
```
arity 0   Num.Int.Int  Num.Double.Double  Num.Nat.Nat  Data.Bool.Bool
          Data.String.String  Internal.Unit
          Control.PrimIO.World  Control.PrimIO.Port  Control.Socket.Socket
arity 1   Internal.Array  Internal.IOArray  Internal.IORef  Internal.Chan
          Internal.STWorld  Internal.Lazy  Internal.Async
arity 2   Internal.Tuple  Internal.STArray  Internal.STRef

Internal.Lazy.Delay          : ∀α. α -> Lazy α
Internal.Lazy.Force          : ∀α. Lazy α -> α
Internal.IORef.RefOfArray    : ∀α. IOArray α -> IORef α
Internal.IORef.ArrayOfRef    : ∀α. IORef α -> IOArray α
Internal.STRef.STRefOfArray  : ∀α σ. STArray σ α -> STRef σ α
Internal.STRef.STArrayOfRef  : ∀α σ. STRef σ α -> STArray σ α
Internal.Async.Pure / Map / Join / Bind / await   (Control.Async)
```
]

`Num.Nat.Nat`, `Data.Bool.Bool` and `Data.String.String` are declared by the library as well;
the builtin arity lets a program that imports nothing name them. The four coercions are private
to one library file each (§11.3). The tuple type `Internal.Tuple a b` nests to the right and
ends in `Internal.Unit`: `{Int, Bool}` is `Tuple Int (Tuple Bool Unit)`.

= 3. State and judgements

Inference threads a state `Σ` through the rules (`LambdaMachine/Types.idr :: InferSt`):

- the *substitution* — solutions of flexible variables, applied lazily (`resolve` follows a
  chain at the head only when a rule needs the head);
- the *fresh supply* of variable names;
- the *recorded types*: the type of every annotated position, for the language server and for
  §11;
- the *literal variables*: the flexible variable of every number, double, string and crash
  literal, with the *candidate set* of the first three (§6, LIT);
- the *overloaded sites*: the flexible variable of every ambiguous name, with its candidates.

Judgements, written as in the derivations below:

#rules[
```
Σ ⊢ τ ~ τ' | Σ'            unification: Σ' extends Σ with the solutions
Σ Γ ⊢ t : τ | Σ'           inference: t has type τ under Γ, state Σ to Σ'
Σ Γ ⊢ pat : τ ⊣ Γ' | Σ'    a pattern: its type and the binders it adds
Σ Γ ⊢ d ⊣ Γ' | Σ'          a declaration extends the environment
```
]

A rule's premises are read top to bottom; the state of one premise is the input of the next.
"α fresh" draws a flexible variable from the supply.

= 4. Unification

`LambdaMachine/Types.idr :: unify` resolves both sides' heads through the substitution, then:

#rules[
```
(U-VAR-SAME)   Σ ⊢ α ~ α | Σ                       either rigidity
(U-FLEX-L)     Σ ⊢ α ~ τ | Σ[α ↦ τ]                α flexible, α ∉ ftv(Στ)
(U-FLEX-R)     Σ ⊢ τ ~ α | Σ[α ↦ τ]                α flexible, α ∉ ftv(Στ)
(U-RIGID)      Σ ⊢ α! ~ β  | Σ[β ↦ α!]             β flexible
               Σ ⊢ α! ~ β! | fail                   α ≠ β
               Σ ⊢ α! ~ τ  | fail                   τ not a variable
(U-CON)        Σ0 ⊢ τ1 ~ τ1' | Σ1  ...  Σn-1 ⊢ τn ~ τn' | Σn
               ------------------------------------------------
               Σ0 ⊢ T τ1..τn ~ T τ1'..τn' | Σn
               Σ ⊢ T τ̅ ~ T' τ̅' | fail               T ≠ T' or arities differ
(U-ARROW)      Σ0 ⊢ τ1 ~ τ1' | Σ1    Σ1 ⊢ τ2 ~ τ2' | Σ2
               ------------------------------------------
               Σ0 ⊢ τ1 -> τ2 ~ τ1' -> τ2' | Σ2
(U-FAIL)       everything else fails: UnificationFail
```
]

The occurs check `α ∉ ftv(Στ)` is taken on the fully substituted `τ`; its failure is
`InfiniteType`. When a *literal variable* (§6, LIT) is solved to a type without free variables,
its candidate set is narrowed to the candidates equal to that type; an empty result is a
`UnificationFail` at the literal. While the solution still has free variables the check is
deferred to §8.3.

= 5. Instantiation and generalisation

#rules[
```
instantiate(∀ α1..αn. τ)  =  τ[α1 ↦ β1, ..., αn ↦ βn]    β1..βn fresh, flexible

generalise(Γ, Σ, τ)  =  ∀ ᾱ. τ    where ᾱ = ftv(Στ) \ ftv(ΣΓ) \ L
                                   and L = the literal variables (§3)
```
]

A quantified variable is instantiated flexible whatever its rigidity in the scheme, so a
user's annotation `f : a -> a` is rigid while `f` is checked (§7.2) and flexible at every use.
A literal variable is never generalised: a literal has one type in a program, found in §8.3.
Schemes shown to the user are renamed to `a`, `b`, ... (`normalizeTypeEnv`); the renaming is
cosmetic.

= 6. Terms

#rules[
```
(VAR)      x : σ ∈ Γ                           x ≠ Control.ST.runST (§9)
           ----------------------------
           Σ Γ ⊢ x : instantiate(σ) | Σ        x ∉ Γ: UnboundVariable

(CON)      C : σ ∈ Γ
           ----------------------------
           Σ Γ ⊢ C : instantiate(σ) | Σ

(HOLE)     α fresh
           --------------------
           Σ Γ ⊢ ?h : α | Σ

(LIT)      α fresh, recorded as the literal's variable
           ---------------------------------------------
           Σ Γ ⊢ k : α | Σ      k an integer: candidates {Nat, BinNat,
                                   BinInt, BinPos, BinRat, Ternary, Int}
                                k a double: candidates {Double}
                                k a string: candidates {String}
                                k = crash "..": no candidate set
           Σ Γ ⊢ {} : Unit | Σ

(ABS-VAR)  α fresh    Σ0 (Γ, x : α) ⊢ t : τ | Σ1
           --------------------------------------
           Σ0 Γ ⊢ \x. t : α -> τ | Σ1

(ABS-PAT)  Σ0 Γ ⊢ pat : τ1 ⊣ Γ' | Σ1    Σ1 Γ' ⊢ t : τ2 | Σ2
           -------------------------------------------------
           Σ0 Γ ⊢ \pat. t : τ1 -> τ2 | Σ2

(APP)      Σ0 Γ ⊢ f : τf | Σ1    Σ1 Γ ⊢ e : τe | Σ2    α fresh
           Σ2 ⊢ τf ~ τe -> α | Σ3
           ---------------------------------------------------
           Σ0 Γ ⊢ f e : α | Σ3

(CASE)     α fresh    Σ0 Γ ⊢ s : τs | Σ1
           Σ1 Γ ⊢ \pat1. t1 : τ1 | Σ2    Σ2 ⊢ τs -> α ~ τ1 | Σ3    ...
           -----------------------------------------------------------
           Σ0 Γ ⊢ case s of pat1 => t1 ... : α | Σ2n+1

(TUPLE)    Σ0 Γ ⊢ t1 : τ1 | Σ1    Σ1 Γ ⊢ {t2, ..., tn} : τ | Σ2
           -----------------------------------------------------
           Σ0 Γ ⊢ {t1, ..., tn} : Tuple τ1 τ | Σ2

(SELECT)   α1 .. αn-1, β, γ fresh    Σ0 Γ ⊢ t : τ | Σ1
           Σ1 ⊢ Tuple α1 (... (Tuple αn-1 (Tuple β γ))) ~ τ | Σ2
           ---------------------------------------------------------
           Σ0 Γ ⊢ 'n t : β | Σ2                 n >= 1; '0 is an error,
                                                a bare 'n is an error

(ARRAY)    α fresh    Σ0 Γ ⊢ t1 : τ1 | Σ1    Σ1 ⊢ α ~ τ1 | Σ2    ...
           --------------------------------------------------------
           Σ0 Γ ⊢ #[t1, ..., tn] : Array α | Σ2n     n >= 0

(PICK)     #n t, a pattern #[...]: refused ("retired": an array has no
           length in its type; index with tupleGet)

(AMB)      α fresh, recorded as an overloaded site with x1 .. xm
           ---------------------------------------------------
           Σ Γ ⊢ x? : α | Σ              resolved in §8.2; a candidate
                                          Control.ST.runST is an error

(PRIM)     Σ Γ ⊢ p : τp | Σ              τp the primitive's type or a
                                          fresh instance of its scheme
                                          (primitive-semantics-spec)
```
]

*Patterns.* A variable pattern binds a fresh flexible type; a constructor pattern
`C pat1 ... patn` first gives every variable it binds a fresh flexible type, then types the
pattern as the term it spells against the instantiated scheme of `C`, consuming one field type
per sub-pattern — more sub-patterns than fields is the error "Too many arguments to the
constructor", fewer leave a function type that no scrutinee matches; a tuple pattern
`{pat1, ..., patn}` has the type `Tuple τ1 (... (Tuple τn Unit))` of its components.

#rules[
```
(P-VAR)    α fresh
           -----------------------------
           Σ Γ ⊢ x : α ⊣ Γ, x : α | Σ

(P-CON)    Γ' = Γ, y1 : β1, ..., yk : βk     y̅ the variables of the pattern,
           C : σ ∈ Γ    τ1 -> ... -> τn -> τ = instantiate(σ)   β̅ fresh
           Σ0 Γ' ⊢ pat1 : τ1' | Σ1   Σ1 ⊢ τ1' ~ τ1 | Σ2   ...  (as terms)
           ------------------------------------------------------------
           Σ0 Γ ⊢ C pat1 .. patn : τ ⊣ Γ' | Σ2n

(P-TUPLE)  Σ0 Γ ⊢ pat1 : τ1 ⊣ Γ1 | Σ1   ...   Σn-1 Γn-1 ⊢ patn : τn ⊣ Γn | Σn
           ----------------------------------------------------------------
           Σ0 Γ ⊢ {pat1, .., patn} : Tuple τ1 (.. (Tuple τn Unit)) ⊣ Γn | Σn
```
]

*Let.* A `let` is recursive: the name is in scope in its own clauses, monomorphically; the
clauses of one name are consecutive bindings and are unified with one self type; the name is
then generalised over the environment *without* it. The result passes the value restriction of
§10.

#rules[
```
(LET)      α fresh    Γ' = Γ, x : α
           Σ0 Γ' ⊢ \pat̅1. t1 : τ1 | Σ1   Σ1 ⊢ α ~ τ1 | Σ2   ...  (each clause)
           σ = restrict(generalise(Γ, Σ2m, α), clauses)                   (§10)
           Σ2m (Γ, x : σ) ⊢ let rest in t : τ | Σ'
           ------------------------------------------------------------------
           Σ0 Γ ⊢ let x pat̅1 = t1 ... rest in t : τ | Σ'

           Σ Γ ⊢ let · in t : τ | Σ'   iff   Σ Γ ⊢ t : τ | Σ'
```
]

#note[
  A single-clause `let x = e` in which `e` mentions `x` type-checks (the name is in scope) but
  is a constant applicative form at run time; the language manual's §10.3 and §14.2 say when
  that is wanted. A name bound by `let` is generalised, so `let id = \x. x in {id 1, id "s"}`
  types; a *literal* in its body keeps one type (§5).
]

= 7. Declarations

== 7.1 Data declarations

`data T a1 ... an = C1 τ̅1 | ... | Ck τ̅k` first records the arity `T : n` (so the constructors
may mention `T`), then checks every field type: a type variable must be one of `a1 ... an`
(`UnboundVariable` at the variable), a type constructor must be known (`UnboundType`) and
applied to exactly its arity (`TypeArityMismatch`). Each constructor gets the scheme

#rules[
```
Ci : ∀ a1 ... an. τi1 -> ... -> τim -> T a1 ... an      a1 .. an rigid in it
```
]

In a `mutual` block of data declarations every arity is recorded before any constructor is
checked, so the types may refer to one another in any order.

== 7.2 Function declarations

A declaration `f pat̅ = t` (several clauses are one declaration) is typed as `\pat̅. t`
(`inferBinding`):

#rules[
```
(DECL)     f ∉ Γ (no annotation):
           α fresh    Σ0 (Γ, f : α) ⊢ \pat̅. t : τ | Σ1    Σ1 ⊢ α ~ τ | Σ2
           -------------------------------------------------------------
           Σ0 Γ ⊢ f pat̅ = t  ⊣  Γ, f : generalise(Γ, Σ2, τ) | Σ2

(DECL-ANN) f : σ ∈ Γ (an annotation, inline or a forward declaration):
           σ = ∀ ᾱ!. τa    Σ0 Γ ⊢ \pat̅. t : τ | Σ1    Σ1 ⊢ τa ~ τ | Σ2
           -------------------------------------------------------------
           Σ0 Γ ⊢ f pat̅ = t  ⊣  Γ, f : generalise(Γ, Σ2, τa) | Σ2
```
]

Without an annotation a recursive use is *monomorphic*: it is the self type `α`, tied to the
body. With an annotation the environment already holds the scheme, so a recursive use
instantiates it: annotated recursion is polymorphic. The annotation's variables are rigid
while the body is checked, so a body that is less general than its annotation fails with
`UnificationFail` at the position of the clash. An inline annotation `f : τ` on `f`'s own
declaration and a standalone forward declaration `f : τ` above it behave alike; a forward
declaration that no definition follows is a warning (§12).

== 7.3 Mutual blocks

A `mutual` block holds function declarations only, or data declarations only (`BadMutual`
otherwise). For functions: every member first enters the environment — with the type of its
annotation, or a fresh flexible type — *monomorphically* (`∀ ·. τ`), unless a forward
declaration above the block already gave it a scheme, which stays; then every body is
inferred in that environment and unified with its member's type; then every member is
generalised over the environment before the block. Inside the block a member without a
forward declaration is therefore monomorphic, even with an inline annotation; a member whose
forward declaration precedes the block is polymorphic inside it.

== 7.4 Other declarations

A forward declaration `f : τ` adds `f : ∀ ftv(τ). τ`. The declaration of `Control.ST.runST`
itself is typed like any other and its scheme is then *removed* from the environment (§9): every
use goes through the rule, and no overload can pick it.

= 8. Programs

== 8.1 The declarations in order

After qualification every declaration of the program — the main module's and its imports' —
stands in one module (`compModuleNamespace`). `inferProg` folds §7 over its declarations from
the builtin environment, in the module's order. A failing declaration leaves the environment as it
was and its error is kept; inference goes on with the next declaration. When every error is
an unbound use of a name the same file defines *later*, the report says so: "`f` is used
before its definition at line N: that needs a forward declaration `f : type` above the first
use, or a mutual block" (language manual §6.2), naming an imported name the module's own
would shadow.

== 8.2 Overloaded names

An ambiguous name (AMB) has candidates `x1 .. xm` of equal rank in the qualifier's view. After
the whole program is inferred, the sites are resolved to a fixpoint (`resolveOverloaded`):

#statement[
  For each unresolved site, each candidate's scheme is instantiated with its own fresh
  variables and unified with the site's type, in a copy of the substitution. Exactly one
  success *commits*: the site becomes that name and the unifier is kept, so what it learnt
  flows to the other sites. No success is an error at the site. Several successes defer the
  site to the next pass. Passes repeat while a pass commits something; when none does, every
  deferred site with several matches is `AmbiguousFunction` (the names) and one with none a
  `UnificationFail`.
]

The program is then rewritten with the chosen names. A `do` block in `IO` or `ST` thus needs no
`using` list when the monad of its binds follows from one of its statements.

== 8.3 Literals

Number literals under a `using` clause with a preferred number type are replaced *before*
inference by that type's constructor term (`LambdaMachine/Transform/PreUnliterate.idr`). Every other integer
literal, every double, string and `crash` literal is typed by LIT with its own variable. After
§8.2 the variable's fate decides (`literalTypesToTys`):

- solved to a ground type: that type must be one of the literal's candidates ("this literal is
  a `Double`, but is used as `Int`"; "a number literal cannot be a `Bool`"); a `crash` literal
  takes any type;
- unsolved: exactly one candidate must remain — an integer literal only its uses narrowed to a
  single numeric type (§4) — else `AmbiguousTypes` lists the candidates; a `crash` literal left
  open is `UnresolvedLiteralId`.

The integer literals are then written as constructor spines of their type (the six library
numbers) or kept as machine `Int` literals; doubles and strings keep their primitive form.

== 8.4 The second pass

A program that applies `runST` is inferred a second time with the overloaded names resolved
(`inferProgControl`): the schemes are then exact, and the region check of §9 catches an escape
through a binding that was generalised over an unresolved site. Only its errors count; its
types are not recorded again.

== 8.5 The REPL

A term at the REPL prompt is qualified and inferred in the loaded program's environment; `:e`
runs the checks of §11 on it as well. `:ty` shows the generalised type.

= 9. The rule for `runST`

LambdaM's schemes are prenex, so `Control.ST.runST : ST s a -> a` cannot be the rank-2
function of Haskell. It is a rule of the checker instead (language manual
§14.8), and the same rule with the array's element type as the result types
`Control.ST.runSTArray : ST s (STArray s a) -> Array a`:

#rules[
```
(RUNST)    Σ0 Γ ⊢ e : τ | Σ1    ρ a fresh RIGID variable, made after e
           α fresh    Σ1 ⊢ τ ~ ST ρ α | Σ2
           ρ ∉ ftv(Σ2 α)                      else "the result type mentions
                                              this runST's region"
           ρ ∉ ftv(Σ2 Γ)                      else "the region escapes into
                                              `b` (bound outside this runST)"
           ----------------------------------------------------------------
           Σ0 Γ ⊢ runST e : α | Σ2

(RUNSTA)   as RUNST with  Σ1 ⊢ τ ~ ST ρ (STArray ρ α) | Σ2  and the
           result  Array α

           runST unapplied, or under an argument:   "must be applied to
                                                     its action"
           runST among the candidates of an
           ambiguous name:                          "write Control.ST.runST"
```
]

The region variable is made *after* `e` is inferred, so no `let` inside `e` can have
generalised over it; its name lies outside the fresh supply. Because `ρ` is rigid, an action
whose region is already fixed to another `runST`'s region fails in the unification. Two
consequences the user meets: an action bound by `let` outside the `runST` whose right-hand side
is not a value keeps its region variable (§10), so running it reports the escape into that
binding — build the action inside the `runST`; and an unsigned recursive function is
monomorphic while its body is checked (§7.2), so a `runST` in its body whose region reaches the
function's own type reports the escape into the function — the error text says to give it a
signature.

= 10. The value restriction over handles

A `let` whose right-hand side is not a *value* may create a channel, an array or a reference at
run time; generalising its type would let one handle be read at two types. So (`inferLet`;
the rule is one for channels and stores):

#statement[
  `restrict(σ, clauses)` = `σ` when every clause has a pattern on its left or a right-hand side
  that is a lambda, a variable, a literal, a constructor or a primitive; otherwise `σ` with every
  quantified variable removed that occurs *under a handle type* — `Internal.Chan`,
  `Internal.IOArray`, `Internal.IORef`, `Internal.STArray` or `Internal.STRef` — anywhere in the
  type.
]

Top-level declarations are not restricted: a handle made at top level lives under `IO`, whose
World the program threads once (§11.1).

= 11. Checks after inference

`LambdaMachine/CheckWorld.idr :: checkWorld` runs on the inferred program with the recorded types of §3 and
the final substitution, before `Lazy` is compiled away. Its three checks are independent;
every finding is an error.

== 11.1 The World is linear

A binder whose recorded type is `Control.PrimIO.World` or `Internal.STWorld s` — a variable of
a lambda, case or clause pattern, or a plain `let x = e` whose `e` has that type — is *used at
most once* in its scope. Uses are counted up to a rebinding of the name; the branches of a
`case` exclude each other, so the most used branch counts; dropping a World is allowed. The
error names the World and the count ("World w is used 2 times: a World is used at most once").
A World inside a constructor's field is found through the constructor's declared field types.

== 11.2 No World inside a store or a message

For every recorded type: if it names a store type — `Internal.IOArray`, `Internal.IORef`,
`Internal.STArray`, `Internal.STRef` or `Internal.Chan` — whose element type *reaches a World
through data*, the position is an error ("a World inside a store or a channel: ... could be
used twice"). Reachability follows the declared fields of the program's data types at their
arguments and the arguments of the builtin containers, never a function type, stops at a type
already entered, and at depth 64 (a non-regular recursion). A program that names no store
anywhere skips the check.

== 11.3 The private coercions

The constructors `Internal.IORef.RefOfArray` and `ArrayOfRef` may appear only in
`Data/IORef.lm`, `Internal.STRef.STRefOfArray` and `STArrayOfRef` only in `Data/STRef.lm`,
the primitives `prim_stWorld` and `prim_stClose` only in `Control/ST.lm` (by the suffix of the
file's path), and none of the four constructors in a pattern. Anywhere else they would leak the
one-slot array behind a reference or forge a region token; the error names the owner
("`STRefOfArray` is Data.STRef's own: an STRef is made by newSTRef and read by readSTRef").

= 12. Errors and warnings

#table(
  columns: (2fr, 3fr), stroke: 0.4pt + luma(200), inset: 6pt,
  fill: (_, y) => if y == 0 { luma(240) },
  [Error], [Raised by],
  [`UnificationFail τ τ'`], [§4: constructors or arities differ, a rigid variable against anything but itself or a flexible variable, an arrow against a constructor; a literal narrowed to no candidate; the annotation of §7.2 against the body],
  [`InfiniteType α τ`], [§4: the occurs check],
  [`UnboundVariable x`], [§6 VAR: a name not in the environment (the §8.1 text when the same file defines it later); §7.1: a type variable not among the declaration's parameters],
  [`UnboundType T`, `TypeArityMismatch T`], [§7.1: a field type over an unknown type constructor, or one at the wrong arity],
  [`BadMutual`], [§7.3: a mutual block mixing functions and data, or holding a type or `using` declaration],
  [`AmbiguousFunction x̅`, `UnificationFail` at a site], [§8.2: an overloaded name with several or no fitting candidates after the fixpoint],
  [`AmbiguousTypes τ̅`, `UnresolvedLiteralId`], [§8.3: a literal left with several candidates, or a `crash` literal left open],
  [`OtherError` with the texts of §6, §9 and §11], [`'0`; a bare `'n`; `#n`; an array pattern; too many arguments to a constructor; the literal texts of §8.3; the four `runST` texts; the World, store and coercion texts],
  [`NotFound`, `Ambiguous`, `IllegalQualified`], [the qualifier, before this document (§1)],
)

Warnings (`LambdaMachine/Check.idr`, reported, never fatal): `ShadowGlobal` and `ShadowLocal` when a
declaration or a `let` rebinds a name already defined; `UnmatchedForwardDecl` for a `f : τ`
that no definition follows; `NoMain` when the main module defines no `main`.

= 13. Differences from version 0.5.2

The text of 2026-06-05 described the checker before the library grew: it had heterogeneous
arrays `Array τ1 τ2` with the pick `#n` (now the homogeneous `Array a` of ARRAY and the
retired PICK), no literal candidates, no overloaded names, no rigid variables, no `Lazy`, no
stores, no `runST`, no World and no checks after inference, and its rules for `let` were
drafts. Everything it stated that still holds is restated here in the same notation.
