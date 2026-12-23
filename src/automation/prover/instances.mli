(** Instances of universal facts, for the intuitionistic and the classical
    search.

    Both searches use a universal assumption or supplied fact by taking an
    instance of it at metavariables, and both need the same few things of
    that: to open its whole quantifier prefix, to carry the instance through
    the antecedents that exactly one assumption matches, and, before taking
    a goal apart, to ask whether one universal concludes it whole.  They are
    here so that {!Iprover} and {!Blast} cannot differ in what an instance
    is.

    Nothing here is trusted: an instance is a function from the final
    substitution to a theorem built through the kernel. *)

open Kernel

(** {1 Building blocks} *)

(** Charge one unit of work against the budget and poll for cancellation. *)
val scan : Search_control.t -> unit

(** An implication written so that every rule sees one shape: [x ⇒ ⊥] is
    written [¬x]. *)
val implies : term * term -> term

(** Whether a formula is, under the metavariables fixed so far, a
    metavariable applied to arguments: nothing yet says which formula it is,
    and it unifies with nearly any. *)
val flexible : Search.env -> term -> bool

(** [disch_imp ~consequent x th]: from a theorem concluding the instance of
    [consequent] under the hypothesis [x], one concluding the instance of
    [implies (x, consequent)].  The form is read from [consequent] as the
    search wrote it, as {!implies} reads it, and never from the theorem: a
    consequent that is a metavariable is written [x ⇒ ?p], whose instance
    is [x ⇒ ⊥] when [?p] comes to stand for [⊥], not [¬x]. *)
val disch_imp : consequent:term -> term -> thm -> thm

(** [in_form_of target th] restates a theorem of [x ⇒ ⊥] or of [¬x] in the
    form of [target], which the kernel compares as it is: an antecedent
    written [x ⇒ ⊥] is read, as a negation is, as the antecedent [x] and the
    consequent [⊥], which {!implies} and {!disch_imp} write [¬x]. *)
val in_form_of : term -> thm -> thm

(** {1 Matching an antecedent} *)

(** The ways an antecedent is matched, each a choice: by an assumption it
    unifies with, an equation either way round, or, an atomic equation, by
    reflexivity.  Each gives the environment reached and the antecedent's
    proof. *)
val matchers : Search.env -> term -> term list -> (Search.env -> (Search.env * (Search.env -> thm)) option) list

(** The ways {!matchers} offers, each tried in the environment given. *)
val matches : Search.env -> term -> term list -> (unit -> (Search.env * (Search.env -> thm)) option) list

(** The assumptions with each one that is equal, under the metavariables
    of the environment, to an earlier one left out: what {!chain} takes as
    its assumptions, so that a copy is not matched as a second way. *)
val distinct : Search.env -> term list -> term list

(** [ways ?limit control env ant asms] is {!matches} run, with the ways that
    leave the metavariables [env] has fixed just as another leaves them
    counted once, as duplicate assumptions or a symmetric equation make
    several, and with no more than [limit] of them found.  Each way gives
    the environment reached and the antecedent's proof; each match polls
    [control]. *)
val ways : ?limit:int -> Search_control.t -> Search.env -> term -> term list -> (Search.env * (Search.env -> thm)) list

(** [chain control env ps asms tm proof] is the instance [tm] of a
    universal, under the metavariables of [env] and proved by [proof], taken
    as far as it goes without a choice: an antecedent that exactly one
    assumption of [asms] matches is discharged and the consequent taken, and
    a universal consequent instantiated at its prefix, over the parameters
    [ps], for as long as either applies.  The assumptions must be
    {!distinct}, and an antecedent is matched by one assumption when all
    the ways of matching it ({!ways}) leave the metavariables alike.  An antecedent that matches nothing
    yet, or more than one assumption, is passed over while the rest are
    matched, and tried again once they have fixed what they could.  An
    existential antecedent is read as its body at a fresh metavariable, and
    a conjunctive one as its conjuncts.  A consequent that is a
    metavariable's value is not taken apart: the match chose it, and a
    universal so chosen could be met again without end.  Each universal
    instantiated costs a search step of [control].  Gives the environment
    reached, the formula that is left and its proof. *)
val chain :
  Search_control.t -> Search.env -> term list -> term list -> term -> (Search.env -> thm) ->
  Search.env * term * (Search.env -> thm)

(** What the body of an instantiated universal concludes, past its
    antecedents. *)
val consequent : Search.env -> term -> term

(** The ways a formula of implications, universals and conjunctions
    concludes each of its conjuncts, in order: for each, the conjunct with
    the universals on the way to it taken at new metavariables over [ps],
    the antecedents met on the way, and how a proof of the formula and
    proofs of those antecedents prove the conjunct under a final
    environment. *)
val routes :
  Search.env -> term list -> term -> (Search.env * term * term list * (Search.env -> thm -> thm list -> thm)) list

(** {1 Opening a universal} *)

(** A universal opened for use: its instance at fresh metavariables over
    the parameters in scope, and the proof of that instance. *)
type opened = {
  env : Search.env;  (** The environment with the metavariables of the prefix. *)
  ps : term list;  (** The parameters the metavariables may stand for. *)
  universal : term;
      (** The universal itself; a supplied rule is renewed at fresh type
          variables, so that a polymorphic rule may serve at several types in
          one proof. *)
  supplied : bool;  (** Whether it is a supplied rule rather than an assumption. *)
  body : term;  (** What the universal says of the metavariables. *)
  metas : term list;  (** The metavariables of the prefix, in order. *)
  specialised : Search.env -> thm;  (** A proof of [body] under the final environment. *)
}

(** [open_universal env ~rules ~scope a] opens the universal [a], an
    assumption or one of the supplied [rules] (told by physical identity),
    at its whole quantifier prefix; the metavariables may stand for the
    parameters of the formulae in [scope]. *)
val open_universal : Search.env -> rules:(term * 'a * Search.fact) list -> scope:term list -> term -> opened

(** {1 Closing a goal by one universal} *)

(** [close_whole control env ~engine ~rules ~asms goal] looks, among the
    universals of [asms] and the supplied [rules], for one that concludes
    [goal] whole when [goal] is a conjunction or an equivalence, which a
    search would otherwise take apart into several goals.  Its conclusion
    must unify with [goal], and {!chain} must then settle every antecedent,
    by a single assumption each.  The instance may bind only the
    metavariables it introduced, so that it is no commitment about any the
    caller had, and must fix every one of them, so that no witness is left
    open for the proof to be refused for.  A goal proved this way is proved outright, which none of
    the goals it would be taken apart into can be: a universal that
    concludes each part may need an antecedent only the whole supplies.
    [engine] names the search in its trace.  Gives the environment reached
    and a proof of the instance of [goal] under the final environment. *)
val close_whole :
  Search_control.t -> Search.env -> engine:string -> rules:(term * 'a * Search.fact) list -> asms:term list -> term ->
  (Search.env * (Search.env -> thm)) option
