(** Located outer syntax for complete theory documents. Mathematical fragments
    are elaborated only after the preceding imports and declarations succeed. *)
type declaration_kind = Data | Codata | Structure | Class | Type | Definition | Function | Inductive | Coinductive | Notation | Attributes | Include
  | Pattern | Alias | Native_mapping | Derivation | Deriving | Reflection | Registration | Rule_set

type grade_bound = { world : World.t; site : Source.range }
(** An explicit bound: a world, written by its stable {!World_name.name}.
    This is the concrete syntax {!Printer.pp_grade} prints, so a grade shown
    to users can be written back. Names are resolved against the theory.
    [site] is the whole annotation as written, [(at grade W)] after a
    keyword or [grade W] at the end of a specification, where a diagnostic
    about the bound is reported. *)

(** The keyword a statement was written with. The five mean the same; the
    choice ranks the result for readers, as a principal theorem, a
    substantive proposition, an auxiliary lemma, an immediate corollary or
    an illustrative example. *)
type role = Lemma | Theorem | Proposition | Corollary | Example

val role_name : role -> string

type lemma = {
  role : role;
  name : Ident.t;
  attributes : Attribute.t list;
  statement : Source.range;
  bound : grade_bound option;
  proof : Proof_text.t;
}

type specification = { declaration : Source.range; attributes : Attribute.t list; bound : grade_bound option; proof : Proof_text.t }

type recursive_function = {
  declaration : Source.range;
  relation : Source.range;
  bound : grade_bound option;
  proof : Proof_text.t;
}
(** A function with a checked termination proof. The relation compares tuples
    of explicit arguments, with the recursive input first. *)

type quotient = { declaration : Source.range; bound : grade_bound option; proof : Proof_text.t }
(** A quotient's obligation, that its relation is an equivalence, is stated
    by the package from the relation read in [declaration], so, as for an
    instance, the proof is checked against a goal computed afterwards. *)

type ml = { name : Ident.t; interface : Source.range; implementation : Source.range }

(** Document headings structure presentation without opening a logical scope. *)
type section_level = Section | Subsection | Subsubsection

type locale_parent = {
  prefix : Ident.t;
  labelled : bool;
      (** Written with its prefix, as [Left: Assumed p] is; an unlabelled
          parent's members are seen as the locale's own. *)
  locale : Ident.t;
  type_arguments : (string * Source.range) list;
  arguments : Source.range list;
  range : Source.range;
}
(** One prefixed locale instance inherited by a locale declaration. *)

type fact_binding = { name : Ident.t; attributes : Attribute.t list; facts : Source.range }
type locale_declaration = { name : Ident.t; parents : locale_parent list; context : Source.range; opening : bool }
type interpretation = {
  prefix : Ident.t;
  locale : Ident.t;
  type_arguments : (string * Source.range) list;
  arguments : Source.range list;
  classes : Source.range option;
  bound : grade_bound option;
  proof : Proof_text.t;
  sublocale : bool;
}
type macro = { name : Ident.t; script : Proof_script.t }

type command = { node : node; range : Source.range; documentation : Documentation.block option; pragmas : Pragma.t list }
(** [range] is the command itself; [documentation] is the block of [///]
    lines immediately before it, which documents what it declares, and
    [pragmas] those written among or beside those lines, in source order. *)

and node =
  | Declaration of declaration_kind * Source.range
  | Scope of Command.t
  | Import of { path : Ident.t; alias : string option; opened : bool; public : bool }
  | Lemma of lemma
  | Notepad of Proof_text.t
  | Lemmas of fact_binding
  | Locale of locale_declaration
  | Context of Ident.t
  | Bundle of { name : Ident.t; declarations : Source.range list }
  | Interpretation of interpretation
  | Specification of specification
  | Instance of instance
  | Quotient of quotient
  | Proved_deriving of quotient
  (** A [deriving] request at a comprehension type, with the proof of its
      predicate's invariance under its host's map, which the request
      states once its map has been read. *)
  | Recursive_function of recursive_function
  | Corecursive_function of specification
  | ML of ml
  | Method of { name : Ident.t; implementation : Ident.t }
  (** [method m = Module.value]: an OCaml proof method, registered under [m]. *)
  | Macro of macro
  (** [method m = script]: a proof method that is a script of existing methods,
      with the combinators [;] and [|], [try] and [repeat]. A body that is only
      a qualified name is the OCaml form; to name a method of another theory
      here, write it as a one-call script, in parentheses. *)
  | Heading of section_level * string

and instance = { declaration : Source.range; definitions : command list; bound : grade_bound option; proof : Proof_text.t }
(** An instance has no name of its own and no statement to quote: its
    obligation is the class's laws at the supplied operations, which only the
    class package can assemble, so the proof is checked against a goal
    computed after the declaration is read. *)

type import = { path : Theory_name.t; site : Source.range; public : bool }
(** A theory import: the imported theory, where its name is written, and
    whether it is re-exported, as [import M public] declares, to every theory
    that imports this one. *)

type t = {
  source : Source.t;
  name : Theory_name.t;
  imports : import list;
  (** In source order. Imports of the theory's own namespaces, which only bind
      aliases, are not listed. *)
  documentation : Documentation.block option;  (** Before [theory]: the theory's own. *)
  theory_links : string list;
  (** The qualified theory links written in the source's documentation, in
      alphabetical order without duplicates. For recovery, links are read as
      far as the source lexed. *)
  pragmas : Pragma.t list;  (** Before [theory]: the theory's own. *)
  commands : command list;
}

val extent : command -> Source.range
(** The command together with its documentation and pragmas. *)

val imports_only : t -> bool
val runs_embedded_ocaml : node -> bool
(** Whether a command runs OCaml embedded in the theory ([ML] or an OCaml
    [method]), which needs an isolated host. *)

(** Whether every command of the theory is an import or a heading: it
    declares, opens and proves nothing of its own, so checking it only joins
    what it imports. *)

val proofs : command -> Proof_text.t list
(** The proofs a command carries directly: an instance's, but not those of
    the definitions it contains. *)

val summary : Diagnostic.t * Diagnostic.t list -> Diagnostic.t
(** A failure of {!parse} as one diagnostic, for a caller that reports one:
    the first error, with each further error as a related location that
    carries its message. *)

val parse_header : Source.t -> t option
(** The theory's name, documentation, pragmas, imports and theory links, its
    only commands the import declarations among them, read without the
    commands after the imports, and lexing only as much of the source as they
    take unless it writes a theory link, which may be anywhere; or [None]
    when the header fails to parse. For a source that {!parse} reads without
    failure, every field is {!parse}'s but [commands], of which it holds the
    prefix up to the first command after the imports. Nothing is shared or
    remembered. *)

val parse : ?cancelled:(unit -> bool) -> ?on_failure:(t -> unit) -> Source.t -> (t, Diagnostic.t * Diagnostic.t list) result
(** Read [theory Name where import A open import B as C import D public ...].
    Successful immutable parses are shared by exact source identity through
    a bounded weak index. Concurrent readers await one cancellable parse;
    failures and their recovery callbacks are never memoised.
    [cancelled] is checked while the theory source is lexed and propagates
    cancellation before a numeral's conversion completes.
    An import may end in [public], after any alias, to re-export the imported
    theory: see {!Namespace.import}. The imports of other theories are the
    theory's header: one after any other command, a heading included, is
    rejected. Opening or aliasing a namespace of the theory's own may come
    anywhere at theory scope. Declarations retain their
    multiline mathematical syntax. Datatypes use [data]; comprehension types
    use [type]. A simple equation uses [def name : τ where name x = e] and a
    function matching on constructors uses [fun]; only the latter's equations
    join the simpset. A [fun] may instead end in [termination relation R],
    followed by an ordinary proof. Its optional [(at grade ...)] follows
    [fun]; a single variable-only equation is then allowed. The relation
    compares right-nested tuples of explicit arguments, recursive input
    first. Lemmas have [lemma (at grade I) name: shows proposition by script],
    and [theorem], [proposition], [corollary] and [example] are the same
    command under another name, retained as its [role],
    or end with [proof ... qed]; the statement ends at the first [by], [proof]
    or [using], all reserved words. The parenthesised grade clause is optional;
    omitting it retains the theory's default allowance. A proposition is written
    directly in the theory language. [specification c : τ where P c] retains
    its optional trailing [grade I] before [by] or [proof], with unique existence
    as its obligation.
    Locales compose prefixed instances with [locale Pair = Left: Base p +
    Right: Base q + fixes p q : prop]. Without an explicit prefix, the parent's
    basename is used. Parent arguments follow interpretation syntax: whitespace
    separates arguments and compound terms are parenthesised. A locale name
    may be followed by [[types α = τ, β = υ]] to give named type arguments
    explicitly, before any term arguments. This is shared by parent locales,
    interpretations and sublocales. The trailing local
    context and [where ... end] body are optional.
    A class reads [class b α ⇒ c α where m : τ, m' : τ' satisfying law : φ,
    law' : φ'], with the context and [satisfying] optional, with [where]
    required, and an
    instance [instance (at grade I) b β ⇒ c κ where def m : τ where m = e by script],
    taking the same parenthesised grade clause a lemma does. An instance's
    obligation is its class's laws at the operations it supplies.
    [quotient (at grade I) Q α = τ / R via q by script] declares the quotient
    of [τ] by the closed relation [R], with projection [q]; its obligation is
    that [R] is an equivalence. [quotient] is also an ordinary constant name:
    it starts a command only where names, [=] and then [via] follow it
    before any other reserved word, or where a grade bound does.
    Lemmas and specifications accept attributes such as [[simp, intro]] before
    the colon; [declare name [simp]] registers an existing fact bundle.
    [lemmas name [attributes] = fact_expressions] publishes a named theorem
    collection. Selection and transformations use the same syntax as [note];
    residual parameters are generalised and locale assumptions are discharged.
    Instead of [shows], a lemma may use [obtains x : ty where P x], or several
    alternatives separated by [|]. Optional case labels precede the parameters.
    The proof receives a fresh result proposition and each alternative as a
    universally quantified continuation premise; no existence is assumed.
    [bundle B where declare fact [simp] notation ... end] captures reusable
    declarations without activating them. [include B] activates its captured
    registrations and notation; proof-local inclusion is lexically scoped.
    [notepad proof ... qed] checks exploratory forward reasoning without an
    enclosing claim or published facts. Local claims use the same checker as
    lemmas, and local declarations are discarded when the notepad ends.
    Headings use [section Title], [subsection Title] and
    [subsubsection Title]. Nonempty titles consume the rest of the line verbatim,
    with surrounding whitespace trimmed;
    headings need no closing command and leave the logical context unchanged.
    [locale L = fixes ... assumes ... where] opens a hypothetical theory
    context, closed by [end]; omit [where] to declare it without opening it.
    [context L where] reopens it. [interpretation Prefix: L (term) ... by ...]
    proves the instantiated assumptions and transports existing and future
    facts; [for α : {c} and …] after the arguments constrains type variables
    of theirs by classes, whose dictionaries the interpretation generalises
    over, as [classes] records. [sublocale] is the corresponding command
    within a locale context.
    Either keyword may be followed by [(at grade W)] to bound its proof;
    omission admits only the constructive grade. Transport retains the actual
    proof grade, rather than the chosen bound. Both require [by] or [proof]
    before the next command. Theory, namespace,
    locale, alias and ML module names are namespaces, whose components start
    with an uppercase letter.
    Embedded OCaml modules use
    [ML Name : { val ... } = { let ... }], with an explicit signature body
    and implementation body. [method name = Module.value] registers a typed
    proof method exported by an earlier module. Comments follow Rust
    conventions: [//] and nesting [/* ... */] are commentary, and a run of
    [///] lines documents the theory, heading or command that follows it. A
    run at the end of the theory documents nothing and is rejected; so is one
    within a grade bound or a bundle's body, whose declarations the bundle's
    own documentation covers. A {!Pragma} may stand among or beside those
    lines, as [#\[allow(missing_documentation)\]] does, at the start of a
    line, and a command, member or another such line follows it. The lines are one
    contiguous run, so documentation on both sides of a pragma is rejected,
    as is a pragma at the end of the theory, in a bundle's body or before an
    import. Embedded OCaml follows OCaml's lexical
    conventions. On failure after the
    header, [on_failure] receives the preceding commands in the original source
    snapshot, before the first malformed command. Reading does not stop
    there: it resumes where the malformed command ends by the layout of its
    proofs, or else at the next command keyword, so that a failure carries
    every independent error, the first and then the others in source order.
    A failure in the header, before the theory's commands, is the only one
    reported. A lexical error stands in for the errors of the commands it
    truncates, and is reported once, unless a syntax error precedes it. Time
    is linear in the source for each malformed command. A
    missing [end] names the nested scope it belongs to, and a proof left open before
    a top-level declaration is reported at that proof rather than absorbing
    the declaration. An unfinished lemma or specification can additionally retain an
    [Incomplete] proof for editor observations of its completed outer steps.
    That command always fails checking and publishes no facts. The result
    remains [Error]; other malformed declarations are excluded from the prefix. *)
