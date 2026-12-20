(** The simpset, ruleset and [sep] rules one method invocation works with.

    A rule section such as [add: f] or [intro!: r] is the same registration a
    [declare] performs, made for the duration of a single method call and
    discarded with it. Nothing here is installed: the theory's own simpset and
    ruleset are immutable values, and a section builds a variant of them.

    Which bucket an unqualified section names is the method's business, not the
    grammar's, because Isabelle's bare [add:] means rewrites under [simp] and
    rules under the classical reasoner. A method therefore supplies its own
    [default], and a section that names a bucket overrides it.

    Nothing here is trusted, and nothing here relaxes a grade: a rule enters
    through the same {!Rules.add_intros} and {!Simp.addsimps} the theory uses,
    so the reasoner still drops it when the goal's bound refuses it. *)

type t = {
  simplifier : Simp.simpset;
  reasoner : Rules.ruleset;
  specs : Wp_rules.t;  (** Contracts used under separating frames. *)
  wp : Wp_rules.t;  (** Backward program-assertion rules. *)
  separation : Sep_rules.t;  (** The rules of the separation entailment method. *)
  syntax : Syntax_context.t;  (** Where a [sep:] section's rules are checked. *)
  facts : Kernel.thm list;
      (** The effective facts offered by the call, in source order. Later
          deletions and restrictions remove earlier offers in the same bucket. A method whose engine takes
          a plain list of equations rather than a simpset reads these; one that
          takes a simpset or a ruleset reads those and leaves this alone. A
          [del:] section names nothing to use, so it contributes nothing. *)
  cited : Kernel.thm list;
      (** Those of [facts] offered by a section that names no bucket, such
          as [add: f]. The call names them without saying how they are to be
          used, so a formula search uses them wherever they connect, as it
          does a chained fact, rather than only in the direction a bucket
          would fix. *)
}

exception Rejected of Source.range * string
(** A section the method cannot honour, located at the section rather than at
    the call, so the report points at the word that was wrong. *)

val of_arguments :
  resolve:(Proof_script.argument -> Kernel.thm list) ->
  ?procedure:(Fact_expression.t -> (string * Simp.simpset) option) ->
  default:Attribute.t list ->
  simplifier:Simp.simpset ->
  reasoner:Rules.ruleset ->
  syntax:Syntax_context.t ->
  separation:Sep_rules.t -> wp:Wp_rules.t -> specs:Wp_rules.t ->
  Proof_script.argument list -> t
(** Interpret a call's arguments against the theory's registrations.

    [resolve] turns one fact name into the theorems it denotes, and is applied
    as the method runs on each subgoal, so a section may name a fact an earlier
    step introduced. Sections take effect left to right, which is what lets
    [only: f del: g] mean what it reads.

    A registration a section names but cannot use raises {!Rejected} at the
    section, as an explicit [declare] refuses it, rather than being quietly
    dropped or failing like a method that does not apply: a section is
    something the author asked for by name. Each fact a [del:] names must
    remove something, or is refused at that fact, for the same reason —
    deletion matches a rule by its statement rather than by the name it was
    declared under, so a misspelt or unregistered fact would otherwise be
    silently ignored.

    [procedure] names the simplification procedure a fact of a section
    cites, if it cites one rather than theorems ({!Simp.cite_proc}), with the
    simpset that holds it: that of the theory the name was resolved in, which
    for a method macro is the theory declaring it. A simplifier section
    citing one brings it in from there, even after [only:] has emptied the
    rules, and a [del:] section takes it out; a section of any other bucket,
    or [flip:], refuses it. *)

val formulae : Tactics.goal -> t -> Kernel.thm list
(** The effective section facts together with the ruleset's own theorems, for the two
    searches that reason from a list of formulae rather than from rules.

    A tableau branch and a sequent both already treat a universally quantified
    implication as something to instantiate, so which direction a rule was
    declared for tells them nothing, and handing them the theorem as declared
    is all a ruleset can usefully mean there.

    Rules and section facts whose grade the goal's bound refuses are
    dropped, as {!Rules.intro_candidates} drops them for the reasoner's own
    methods. Both searches would reject the
    finished theorem anyway, but only after searching a space they were never
    allowed to use, and under a constructive bound that is the difference
    between falling back to the intuitionistic part and exhausting the
    budget. *)
