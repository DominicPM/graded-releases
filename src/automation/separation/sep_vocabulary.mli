(** The vocabulary of a separation logic, as a [register
    separation_entailment] declaration supplies it.

    The separation entailment method reasons about the assertions of any
    logic with an entailment relation [⊢], a separating conjunction [⋆] and
    an empty assertion [emp], and optionally a pure assertion [⌜p⌝], an
    existential assertion [∃ₐ] over a family and an assertion [true] that
    every resource satisfies. None of these is named by the prover: a
    registration binds each to a library term, and supplies the laws the
    method's steps are built from, each placed by the shape of its
    statement:

    - [reflexive], [P ⊢ P]; [transitive], [P ⊢ Q ⇒ Q ⊢ R ⇒ P ⊢ R];
    - [monotone], [P ⊢ P' ⇒ Q ⊢ Q' ⇒ P ⋆ Q ⊢ P' ⋆ Q'];
    - [commute], [P ⋆ Q ⊢ Q ⋆ P];
    - [associate], [(P ⋆ Q) ⋆ R ⊢ P ⋆ Q ⋆ R], and [associate_back], its
      converse;
    - [unit_intro], [P ⊢ emp ⋆ P], and optionally [unit_elim], its converse;
    - with [pure]: [pure_intro], [p ⇒ P ⊢ ⌜p⌝ ⋆ P], and [pure_elim],
      [(p ⇒ P ⊢ Q) ⇒ ⌜p⌝ ⋆ P ⊢ Q] or the equivalence of its two sides;
    - with [exists]: [exists_intro], [P i ⊢ ∃ₐ j. P j]; [exists_elim],
      [(∀i. P i ⊢ Q) ⇒ (∃ₐ i. P i) ⊢ Q]; and [exists_frame],
      [(∃ₐ i. P i) ⋆ Q ⊢ ∃ₐ i. P i ⋆ Q];
    - with [true]: [true_intro], [P ⊢ true];
    - with [wand]: [wand_intro], [(P ⋆ Q ⊢ R) ⇒ P ⊢ Q −∗ R] or the
      equivalence of the two entailments, and [wand_elim],
      [(P −∗ Q) ⋆ P ⊢ Q];
    - with [forall]: [forall_intro], [(∀i. P ⊢ Q i) ⇒ P ⊢ ∀ₐ i. Q i];
    - with [and]: [and_intro], [P ⊢ Q ⇒ P ⊢ R ⇒ P ⊢ Q ∧ R], for the
      conjunction of assertions, such as the intersection of sets;
    - with [later]: [later_mono], [P ⊢ Q ⇒ ▷P ⊢ ▷Q], and [later_star],
      [▷P ⋆ ▷Q ⊢ ▷(P ⋆ Q)] or an equation of the two;
    - with [closed], the assertions that the later modality may be put
      on: [later_intro], [closed P ⇒ P ⊢ ▷P];
    - with [persistent], the assertions that may be used more than once:
      [duplicate], [persistent P ⇒ P ⊢ P ⋆ P].

    An entailment law may be given as an equation of assertions instead,
    which serves both directions: a stated entailment takes precedence over
    the direction an equation supplies. Any premises a law has before those
    its shape names are side conditions, such as the closure of [P] that a
    resource logic's unit elimination needs; the method discharges them
    where it uses the law. A law must be general: each of its shape's
    variables is a distinct variable the law quantifies.

    A registration made in a locale's context holds at every instance of
    the locale ({!Registration_handler}); {!find} recognises an entailment
    of one, and the instance it is at. *)

open Kernel

val handler : string
(** ["separation_entailment"]. *)

type t = private {
  name : Ident.t;  (** The name the registration is recorded under. *)
  parameters : term list;  (** The registration's parameters, as variables. *)
  condition : term;  (** What an instance of the parameters satisfies. *)
  entails : term;
  star : term;
  emp : term;
  pure : term option;
  exists : term option;
  true_ : term option;
  wand : term option;
  forall : term option;
  and_ : term option;
  later : term option;
  closed : term option;
  persistent : term option;
  facts : (string * thm) list;  (** The laws by role, as registered. *)
}
(** A registration, at its own parameters. *)

val decode : Derivation_registry.registration -> t
(** The vocabulary of a registration this handler accepted. *)

val registrations : Syntax_context.t -> t list
(** The visible registrations of the handler, in the registry's order. *)

type instance = private {
  vocabulary : t;
  arguments : term list;  (** The parameters' values. *)
  types : (simple_type * type_variable) list;  (** The parameters' type instance. *)
  condition_at : term;  (** The condition at [arguments], to be proved once. *)
  entails_at : term;
  star_at : term;
  emp_at : term;
  pure_at : term option;
  exists_at : term option;
  true_at : term option;
  wand_at : term option;
  forall_at : term option;
  and_at : term option;
  later_at : term option;
  closed_at : term option;
  persistent_at : term option;
}
(** A vocabulary at the instance a goal is stated at. *)

val find : assumptions:term list -> Syntax_context.t -> term -> (instance, string) result
(** The registration and instance of an entailment [P ⊢ Q] between
    assertions: the parameters are read from the registered terms the goal
    applies, and those the goal leaves open from an assumption stating the
    condition, or from assumptions stating its conjuncts, as a locale
    extending another assumes them. Of several registrations that fit, such as a locale's and
    the one of a locale extending it, the one with the most operators and
    laws is taken. The error says why no registration fits, naming a
    parameter left undetermined. *)

val law : instance -> condition:thm -> string -> thm option
(** The law registered under a role, at the instance, its condition
    discharged by [condition], a proof of {!instance.condition_at}. *)

val entailment : t -> term -> (term * term) option
(** The two sides of an entailment of the registration, at any instance. *)

val factors : t -> term -> term list
(** The factors of a separating conjunction of the registration, at any
    instance, from left to right; a term that is none is its one factor. *)
