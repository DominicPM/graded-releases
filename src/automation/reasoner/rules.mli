(** Introduction, elimination and split rules, and the tactics that apply
    one.

    A {!ruleset} is to the classical reasoner what a simpset is to the
    simplifier: the theory's own rules, gathered as it is built, so that a
    search need not be told them each time.  It holds three kinds.

    - An {e introduction rule} [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B] is applied
      backwards to a goal matching [B], leaving the [Ai] as subgoals.  Where
      the premises mention a variable the conclusion does not fix, they leave
      one subgoal [∃ys. A1 ∧ ... ∧ An] instead, since the witnesses must
      agree across them.
    - An {e elimination rule} [⊢ ∀xs. P ⇒ M1 ⇒ ... ⇒ Mn ⇒ Q], with [Q] one
      of the [xs] at [prop], matches its major premise [P] against an
      assumption, which it then removes.  Each [Mi] is either a {e minor}
      [∀ys. A1 ⇒ ... ⇒ Ak ⇒ Q], giving a subgoal with the [Ai] assumed and
      the [ys] fresh, or a {e side condition}, giving a subgoal on its own.
    - A {e split rule} is the {!Simp} kind, applied at a term to replace a
      goal by one case for each shape that term may have.

    A {e destruction rule} [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B] is not a fourth kind:
    it is stored as the elimination rule
    [⊢ ∀xs q. A1 ⇒ ... ⇒ An ⇒ (B ⇒ q) ⇒ q], so that chaining forwards from
    an assumption and reasoning backwards from a goal are one mechanism.

    A rule is {e safe} when applying it cannot lose a proof.  That is
    declared rather than inferred, with two exceptions taken on registration:
    a rule with no premises is always safe, since applying it closes the
    goal, and one that leaves a variable undetermined never is, since it asks
    for a witness.

    Nothing here is trusted.  A rule decides only which subgoals to leave,
    and the justification builds the theorem through the kernel. *)

open Kernel

(** {1 Rules} *)

(** Which way a rule is applied. *)
type kind = Intro | Elim | Split

(** A theorem read as a rule, with what applying it will cost. *)
type rule

(** The theorem the rule was declared from. *)
val thm_of : rule -> thm

(** Which way the rule is applied: a destruction rule reads as {!Elim}. *)
val kind_of : rule -> kind

(** Whether applying the rule cannot lose a proof. *)
val is_safe : rule -> bool

(** The subgoals the rule leaves. *)
val arity : rule -> int

(** {1 Rulesets} *)

(** Introduction, elimination and split rules, each kind filed by the
    symbol it applies to so that a goal only meets the rules that could
    match it. *)
type ruleset

(** No rules at all.  There is no basic ruleset: the steps for the
    connectives are built into {!Reasoner}, as beta-reduction and the
    one-point rule are built into {!Simp.basic_ss} rather than stated. *)
val empty_rs : ruleset

(** The class operations and their equations at instances that the rules
    of a ruleset are matched through; see {!Dictionary_matching.dictionaries}. *)
val dictionaries : ruleset -> Dictionary_matching.dictionaries

(** A ruleset matching through the given dictionaries instead. *)
val with_dictionaries : ruleset -> Dictionary_matching.dictionaries -> ruleset

(** Add introduction rules; [safe] is [false] by default.  A theorem that
    cannot be used is ignored, and when a [trace] callback is supplied each one ignored is
    reported with the reason. With [strict:true], an unusable theorem raises
    {!Refusal.Refused} instead; source declarations use this mode for explicit diagnostics.
    Rule registration charges the active work budget for each theorem; the
    same applies to {!add_elims}, {!add_dests} and {!add_splits}. *)
val add_intros : ?strict:bool -> ?trace:(Search_control.event -> unit) -> ?safe:bool -> ruleset -> thm list -> ruleset

(** Add elimination rules. *)
val add_elims : ?strict:bool -> ?trace:(Search_control.event -> unit) -> ?safe:bool -> ruleset -> thm list -> ruleset

(** Add destruction rules, which are stored as elimination rules. *)
val add_dests : ?strict:bool -> ?trace:(Search_control.event -> unit) -> ?safe:bool -> ruleset -> thm list -> ruleset

(** Add split rules, each of the shape {!Simp.mk_split} produces. *)
val add_splits : ?strict:bool -> ?trace:(Search_control.event -> unit) -> ruleset -> thm list -> ruleset

(** Remove the rules these theorems were read as, optionally in one bucket. *)
val del_rules : ?kind:kind -> ruleset -> thm list -> ruleset

(** Drop one kind entirely, keeping the other two.  This is what a proof needs
    to say that a search may use the rules it names and no others: a theory's
    ruleset grows as the theory does, and a search that pays for every rule on
    every branch is not always better for having more of them.  A destruction
    rule is stored as an elimination rule, so clearing {!Elim} clears both. *)
val clear : ruleset -> kind -> ruleset

(** {1 Reading a ruleset} *)

(** Every rule's theorem: the introduction rules, then the elimination
    rules, then the split rules. *)
val rules : ruleset -> thm list

(** The theorems the introduction rules were declared from. *)
val intro_rules : ruleset -> thm list

(** The theorems the elimination rules were stored as, a destruction rule
    among them in its elimination form. *)
val elim_rules : ruleset -> thm list

(** The theorems the split rules were declared from. *)
val split_rules : ruleset -> thm list

(** {1 Looking rules up}

    Each of these drops any rule whose grade the goal's bound already
    refuses.  Instantiating a rule can only raise its grade, so the filter is
    sound, and it is what lets the reasoner fall back on its intuitionistic
    part under a constructive bound instead of failing. *)

(** The rules that could apply to the goal's conclusion. *)
val intro_candidates : ruleset -> Tactics.goal -> rule list

(** The rules whose major premise could match an assumption. *)
val elim_candidates : ruleset -> Tactics.goal -> rule list

(** The variables of a goal a split rule could take apart, each with its
    rule. *)
val split_candidates : ruleset -> Tactics.goal -> (rule * term) list

(** {1 Witnesses by unification} *)

(** A closed term of type [ty], for a witness nothing else constrains: a
    variable of [g]'s context of that type, or else a constructor without
    arguments, from the case of one of [rs]'s split rules at the type whose
    pattern binds nothing, as [Zero] is the naturals'.  None for a type
    known to have neither, since a type may be empty. *)
val inhabitant : ruleset -> Tactics.goal -> simple_type -> term option

(** [witnesses g vars parts] chooses terms for [vars] that make each of
    [parts] an assumption of [g], an instance of reflexivity (under
    universal quantifiers or not), or the
    conclusion of one of [rules g'], for [g'] the goal of that part, by
    unification. A type variable of [vars] that [g] does not mention is
    chosen with them.  Each complete choice is the instantiation of those
    type variables and the terms, in the order of [vars]; at most [limit]
    are found, and [step] is called for each unification tried.  A part may
    be left for the others to settle, unless [every] is set.  A variable no
    part constrains is chosen as [inhabitant] gives a term of its type, if
    it does: by default none is, and such a choice is not complete. *)
val witnesses :
  ?step:(unit -> unit) -> ?limit:int -> ?rules:(Tactics.goal -> thm list) -> ?inhabitant:(simple_type -> term option) ->
  ?every:bool -> Tactics.goal -> term list -> term list ->
  ((simple_type * type_variable) list * term list) list

(** {1 Applying a rule}

    These check the rule's grade against the goal's bound as they go, so a
    rule beyond the bound fails rather than being applied.  A failure is
    reported under [what], the user's name for the step: [rule] and
    [erule] by default.  Choosing undetermined variables by {!witnesses}
    calls [step], by default nothing, for each unification tried: a search
    passes its control's step, which charges its budget and polls its
    cancellation. *)

(** Apply an introduction rule backwards.  The variables of its premises
    that its conclusion does not determine are chosen by {!witnesses} where
    exactly one choice makes each premise mentioning them — each conjunct
    of a conjunctive one — an assumption or an instance of reflexivity; a
    class dictionary among them is the one [dictionaries] records at its
    type or, failing that, the one its resolver infers from the goal's fixed
    variables.  Otherwise they are left in one existential
    subgoal of the premises together.  With
    [~instantiate:false] a rule that would leave a variable undetermined
    fails instead, which is what the steps that may not guess a witness
    pass.

    With [dictionaries], a class-generic rule applies at an instance: its
    operations match the instance's own through the recorded equations, a
    dictionary variable nothing else determines is the instance recorded at
    its type, and the rule's dictionaries, and the goal's, are then reduced
    by those equations. *)
val apply_intro : ?what:string -> ?dictionaries:Dictionary_matching.dictionaries -> ?instantiate:bool -> ?step:(unit -> unit) -> rule -> Tactics.tactic

(** Apply an elimination rule to the first assumption its major premise
    matches, through [dictionaries] as {!apply_intro} does.  A variable the
    major premise leaves undetermined is chosen as {!apply_intro} chooses
    one, by the one way of making each side condition mentioning it an
    assumption; a rule that still leaves one undetermined does not apply.
    Such a choice is a guess, so the assumption is kept for another, and
    with [~instantiate:false] the rule does not apply at all, which is what
    the safe steps pass. *)
val apply_elim : ?what:string -> ?dictionaries:Dictionary_matching.dictionaries -> ?instantiate:bool -> ?step:(unit -> unit) -> ?trace:(Search_control.event -> unit) -> rule -> Tactics.tactic

(** Every way of applying an elimination rule as {!apply_elim} does, one
    for each assumption its major premise matches, in the order of the
    assumptions.  A search that guesses which rule to apply guesses the
    assumption with it, as Isabelle's [eresolve_tac] does: offered only the
    first, it would reach the third assumption a rule matches only by
    spending two guesses taking apart the first two. *)
val elim_alternatives :
  ?what:string -> ?dictionaries:Dictionary_matching.dictionaries -> ?instantiate:bool -> ?step:(unit -> unit) ->
  ?trace:(Search_control.event -> unit) -> rule -> Tactics.goal -> Tactics.goalstate list

(** {!apply_intro} or {!apply_elim}, by the rule's kind; a split rule fails,
    since it needs the term to split. *)
val apply : ?dictionaries:Dictionary_matching.dictionaries -> ?trace:(Search_control.event -> unit) -> ?instantiate:bool -> ?step:(unit -> unit) -> rule -> Tactics.tactic

(** {1 The single-rule tactics}

    These read a theorem as a rule and apply it, which is how a rule is used
    once without being declared, and how the reasoner is followed a step at a
    time in an explicit proof state. *)

(** Apply a theorem backwards as an introduction rule, after
    beta-normalising the goal.  An explicitly selected rule may conclude a
    proposition variable: unlike an indexed registration, it needs no
    discriminating conclusion head.  Fixed variables in its hypotheses and
    context remain rigid during matching. *)
val introduction_tactic : ?dictionaries:Dictionary_matching.dictionaries -> ?step:(unit -> unit) -> thm -> Tactics.tactic

(** Apply a theorem backwards as the [rule] method does. The one implication
    serves as a rule's premises and as an implication it may conclude, so each
    reading is tried in turn: first the whole statement, keeping ever fewer of
    its universal binders, then the consequent under ever more of its premises,
    finally {!introduction_tactic}'s. A goal that is the statement itself, or an
    instance of an implication the rule concludes, is thereby matched as a
    whole. Where no reading meets the goal as written, each is tried again
    against the goal with its [dictionaries] reduced, as [assumption] compares
    a fact with it: a fact simplified to [P Zero] proves the goal [P 0] at the
    naturals. The proof concludes the goal as written. *)
val rule_tactic : ?dictionaries:Dictionary_matching.dictionaries -> ?step:(unit -> unit) -> thm -> Tactics.tactic

(** [conclude rule g] is [rule] with the universals its consequent, under
    all its premises, fixes by matching [g]'s conclusion instantiated
    accordingly, and the rest quantified again. Matching a goal first lets
    it decide a higher-order variable as the goal writes it, where a
    premise would decide it only up to eta. Fails when the consequent does
    not match. *)
val conclude : ?dictionaries:Dictionary_matching.dictionaries -> thm -> Tactics.goal -> thm

(** [implicit_instance ~implicit th g] is the instance of [th] that states
    [g]'s conclusion, choosing only what [th] leaves implicit: its leading
    universals that satisfy [implicit], such as a class-generic fact's
    dictionaries, and its type variables other than those of its
    hypotheses and context. A match through the dictionaries is carried to
    [g]'s conclusion as stated. Fails when no such instance states it. *)
val implicit_instance : ?dictionaries:Dictionary_matching.dictionaries -> implicit:(term -> bool) -> thm -> Tactics.goal -> thm

(** [discharge ~fixed rule fact] is [rule] with its first premise, under its
    outer universals, proved by [fact]: the premise is matched against the
    fact's conclusion, higher-order where it applies a quantified variable,
    and the rule's quantified variables it does not determine are
    quantified again. The variables of [fixed], and those of the rule's
    hypotheses and context, are left as they are. A fact that does not
    match as it stands, such as a class-generic law quantifying its
    dictionary, is matched with its outer universals as variables, and those
    left in the result are quantified with the rule's. Failing both, the
    premise and the fact are unified, the outer universals of both and the
    type variables of each that nothing ties standing as metavariables, and
    what the unifier leaves open is quantified again. Failing those, a
    class-generic fact is taken at the types and terms the premise gives its
    own type variables and outer universals, with its dictionaries those
    [dictionaries] resolves there over [fixed] in canonical form, as [of]
    at those terms would take them: a law of fields so meets a premise at
    [complex α] over a complete ordered field, whose dictionary an instance
    builds over the context's, which neither matching nor unifying finds.
    Failing those too, a fact at type variables of its own, those nothing
    of it or of [fixed] ties, is taken at the types the premise gives them
    where the two have the same shape, a type variable the rule has not yet
    settled standing against the fact's tied types until the match, and met
    in the ways above: unifying
    settles such a type but does not read dictionaries, so a fact written
    along another route to a dictionary's ancestor than the premise, which
    the coherence laws equate, meets the premise only once its types are
    the premise's and matching joins the routes. Dictionaries with different
    roots are never joined.
    Fails when the rule has no premise or the fact meets it in none of these
    ways. *)
val discharge_premise : ?dictionaries:Dictionary_matching.dictionaries -> fixed:term list -> thm -> thm -> thm

(** Apply a theorem as an elimination rule to the first assumption its
    major premise matches. *)
val elimination_tactic : ?dictionaries:Dictionary_matching.dictionaries -> ?step:(unit -> unit) -> ?trace:(Search_control.event -> unit) -> thm -> Tactics.tactic

(** Apply a theorem as a destruction rule: read in its elimination form,
    and applied as {!elimination_tactic} applies one. *)
val destruct_tactic : ?dictionaries:Dictionary_matching.dictionaries -> ?step:(unit -> unit) -> ?trace:(Search_control.event -> unit) -> thm -> Tactics.tactic

(** [split_tactic rule s] splits the goal on the term [s]. *)
val split_tactic : thm -> term -> Tactics.tactic

(** {!split_tactic} with whichever rule the supplied ruleset holds for the
    term's type. *)
val cases_tactic : ruleset -> term -> Tactics.tactic

(** {1 The excluded middle as a split rule}

    [⊢ ∀P d. P d ⇔ (d = ⊤ ⇒ P ⊤) ∧ (d = ⊥ ⇒ P ⊥)], at [C]: case analysis on
    an arbitrary proposition, which makes the reasoner classically complete
    where it is added.  It is not installed automatically, since it
    applies to every proposition in sight and {!Blast.blast} already covers
    that ground. *)
val lem_split : thm

(** {1 Joining rulesets} *)

(** Canonically join imported rules, independently of ancestor order, while
    retaining their safety classifications. *)
val merge : ruleset list -> ruleset
(** The rules of every ruleset, joined head by head. *)

(** [rejoin ~before ~joined ruleset other], where [joined] is
    [merge [before; other]], is [merge [ruleset; other]], made from
    [joined] by joining again only the parts [ruleset] does not share
    physically with [before]: a theory's successive rule sets, each joined
    with one other, differ in a few parts, often only their dictionaries. *)
val rejoin : before:ruleset -> joined:ruleset -> ruleset -> ruleset -> ruleset

(** The first part at which two rule sets differ, or [None]: their rules
    by head, physically and in order, and their dictionaries. A validation
    compares a join made in two ways with it. *)
val disagreement : ruleset -> ruleset -> string option

(** The rules and dictionary registrations of the first ruleset absent from
    the second, which it extends. *)
val difference : ruleset -> ruleset -> ruleset

val same_registrations : ruleset -> ruleset -> bool
(** Whether two rulesets hold the same rules of each kind and dictionary
    equations, in the same order, compared structurally. *)
