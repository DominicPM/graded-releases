(** Located structured proofs. Blocks scope local facts and fixed variables;
    tactic scripts remain a leaf of the proof language. *)
type 'a located = { node : 'a; range : Source.range }

type t = node located

and node = Method of Proof_script.t | Block of step list | Incomplete of step list * Diagnostic.t
  | Using of Source.range * t

and alternative = { name : string; parameters : (string * Source.range option) list; proposition : Source.range }

and step = command located

and command =
  | Fix of (string * Source.range option) list
  | Assume of string * Source.range
  | Presume of string * Source.range
  | Have of string * Source.range * t
  | Show of Source.range * t
  | Apply of Proof_script.t
  | Default
      (** [proof] with no method: the default rule, as in Isabelle. *)
  | Declare of Source.range
  | Bundle of { name : Ident.t; declarations : Source.range list }
  | Note of string * Source.range
      (** [note a = facts], or [note facts] with the empty label, which
          only makes the facts current. *)
  | From of Source.range
  | Then_facts
  | With of Source.range
  | Obtain of (string * Source.range option) list * string * Source.range * t
  | Consider of Source.range * t
      (** The alternatives, told apart by {!alternatives} where the notation
          in scope is known. *)
  | Define of string * Source.range
  | Let of string * Source.range
  | Scope of step list
  | Next
  | Case of string * string list
  | Also of bool * Source.range option
  | Moreover of bool
  | Chained of command

val parse : ?cancelled:(unit -> bool) -> ?on_failure:(t -> unit) -> Source.range -> (t, Diagnostic.t) result
(** Read [by script], [using facts by script], or [proof ... qed].
    [cancelled] is checked during lexing and long proof steps. A block supports fixed parameter groups, assumption bundles, deferred
    [presume] obligations, local claims
    with multiple conclusions and [if]/[for] clauses, named facts,
    forward chaining, anonymous forward scopes, local definitions, scoped fact
    registrations, notation and declaration-bundle definition and inclusion, existential
    elimination and equality calculations. [proof -] has no initial method;
    [proof method] and [qed method] run the indicated refinement; [proof]
    alone applies the default rule ({!Default}).

    [from], [then] and [with] supply the next claim and must be followed by
    one ([have], [show], [hence], [thus], [obtain], [consider], [presume] or
    [apply]); [hence] and [thus] abbreviate
    chaining into [have] and [show]. [also]/[finally] compose relations using registered or explicitly selected
    checked transitivity rules;
    [moreover]/[ultimately] accumulate facts. [consider (a) P | (b) x where Q x] proves a continuation elimination
    rule with named alternatives. A parenthesised simple name is a label only
    when parameters or a proposition follow it; [consider (p) | (¬p)] and
    [consider (p ∧ q) | q] have unlabelled, parenthesised alternatives. [obtain x y : ty where h : P] needs
    a proof of existence; like a local claim, its conditions may be several,
    [where h : P and k : Q], each bound under its own label. [define x where x = value] binds [x_def].
    [let ?x = value] binds a lexical, capture-avoiding term abbreviation;
    [?thesis], [?case], and calculation [...] expand inside mathematical terms.
    Mathematical
    fragments retain their original source ranges. A claim's statement runs
    to its [using], [by] or [proof], so a proof-step word inside it, such as
    a datatype's [case] constant, is mathematics. The proposition, term or
    facts of another step run to the next step, which begins at a
    proof-step word first on its line, or later on a line where that step
    reads: [apply] after a complete term (after a name, a literal, a
    closing bracket or a bar) and followed by a method script; [then], [next], [moreover],
    [ultimately], [also] or [finally] followed by the step it precedes, and
    any other step word. So [assume h: P ∧ apply p a = b] and
    [let ?y = next x] read [apply] and [next] as names, while
    [from h apply simp] is two steps. A reserved word in a local
    name position is rejected as reserved. *)

(** On failure, the optional callback receives an [Incomplete] proof retaining
    complete outer steps. It always fails finalisation, even with no open goals. *)

val failure : t -> Diagnostic.t option
(** What an [Incomplete] proof failed to read: an error of the proof's own
    syntax, its steps and method scripts, which no notation takes part in. *)

val innermost : t -> Source.range -> Source.range
(** The shortest range the proof locates, of a step, a fragment, a script
    or one of its arguments, where the given range begins, or the whole
    proof's where none shorter does. *)

val same_steps : ?cancelled:(unit -> bool) -> t -> blanked:Source.range list -> bool
(** [same_steps proof ~blanked]: whether the text of [proof], read again
    with every character of the [blanked] ranges made a blank, is read as
    the same proof: the same proofs, steps, fragments, scripts and script
    arguments, each where it was, up to blanks at its edges, so that a
    fragment that ended at a blanked parenthesis may end at the token
    before it. A fragment of a step runs to the next step ({!parse}), so
    parentheses may be what keep a proof-step word within it: in
    [assume h: P ∧ (∀next. Q next)] followed by a step on the next line,
    the bound [next] before that step would begin a step of its own
    without them. Blanks outside the proof's text leave it as it is, and a
    proof that no longer reads is not the same. *)

val alternatives : ?symbols:Lexer.symbols -> ?complete:(Source.range -> bool) -> ?elaborates:(Source.range -> bool) -> ?cancelled:(unit -> bool) -> Source.range ->
  (alternative list, Diagnostic.t) result
(** The alternatives of [consider], [(a) P | (b) x where Q x], lexed with the
    notation's [symbols]. [cancelled] is checked while reading boundaries and
    parameter groups. [complete] says whether a range reads as a term;
    with it, a bar separates alternatives only where the proposition before
    it reads and the alternatives after it do, as {!Alternatives} describes,
    so notation such as [|x|] may appear in a proposition. [elaborates]
    says whether a range is a well-typed proposition; each proposition must
    also satisfy it where the notation leaves the split ambiguous. Without
    [complete], every bar outside parentheses and braces separates. A parenthesised name
    followed by a bar is a label when a proposition beginning with that bar
    reads, as in [(a) |x| = 0], and otherwise its own alternative, as in
    [(p) | (¬p)]. *)
