(** The graph of a function given by recursive equations that need not
    terminate.

    The equations are analysed as {!Well_founded_definition.analyse} does,
    into one case tree over the tuple [i] of the explicit arguments whose
    calls are read relationally ({!Recursive_expression.relation}): with
    [step[G] i r] the relation of the tree at the result [r], each call
    [f a] read as [G a], the graph is the least relation closed under the
    step,

    {v f.graph ps xs r = ∀G. (∀i r. step[G] i r ⇒ G i r) ⇒ G (xs) r v}

    for fixed parameters [ps] and explicit arguments [xs], a single
    definition by [new_basic_definition]. Its closure, its unfolding and
    determinism are proved from the definition alone, at grade [I], by
    monotonicity of the step, which is checked syntax-directed over the
    tree: a case analysis is split by its datatype's case theorem. A call
    under a binder, as in [map (λx. f x) xs], has no such reading and is
    refused. Nothing is assumed of the result type, which may be empty, and
    no value of it is chosen.

    On the arguments where the graph has a result, {!define_result} then
    declares the function the equations describe, by unique choice. *)

open Kernel

type t = private {
  constant : term;  (** [f.graph], at its declared type. *)
  definition : thm;  (** [⊢ f.graph = λps xs r. ∀G. …]. *)
  intro : thm;  (** [⊢ ∀ps xs r. step[f.graph ps] xs r ⇒ f.graph ps xs r]. *)
  cases : thm;  (** [⊢ ∀ps xs r. f.graph ps xs r ⇔ step[f.graph ps] xs r]. *)
  deterministic : thm;  (** [⊢ ∀ps xs r r'. f.graph ps xs r ⇒ f.graph ps xs r' ⇒ r = r']. *)
  relation : term;
      (** The graph over the tuple [i] of the explicit arguments,
          [λi r. f.graph ps (i) r], the fixed parameters free. *)
  relation_induct : thm;
      (** Over the tuple [i] of the explicit arguments,
          [⊢ ∀ps Q. (∀i r. step[Q] i r ⇒ Q i r) ⇒ ∀i r. f.graph ps (i) r ⇒ Q i r],
          the arguments being [i]'s projections; {!define_result} publishes
          it over the explicit arguments. *)
  relation_intro : thm;  (** [⊢ ∀i r. step[G] i r ⇒ G i r], [G] the {!relation}. *)
  relation_unfold : thm;  (** [⊢ ∀i r. G i r ⇒ step[G] i r]. *)
  relation_deterministic : thm;  (** [⊢ ∀i r r'. G i r ⇒ G i r' ⇒ r = r']. *)
}

val define_graph :
  Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> fact:(string -> thm) -> name:Ident.t ->
  Well_founded_definition.analysis -> t
(** Declare [name] as the graph of the analysed equations and prove its
    laws. The step of a published law is stated over the explicit arguments
    beta-normal, each projection of their tuple computed. Fails, declaring
    nothing, when a call stands under a binder or [name] is declared; any
    later failure also leaves the builder as it was. *)

(** The function the graph describes, on the arguments where it terminates.

    [f.terminates ps xs = ∃r. f.graph ps xs r] is its domain. The
    comprehension [f.terminating] collects the tuples [(ps, xs)] of fixed
    parameters and explicit arguments in the domain, through its
    representation [f.argument]; it is empty when the recursion never ends,
    and no element of it is assumed. [f.result : f.terminating → B] takes
    each to the graph's one result there, by unique choice on the
    deterministic graph: grade [I], with no choice of an unrelated value. *)
type result = private {
  terminates : term;  (** [f.terminates]. *)
  terminates_definition : thm;  (** [⊢ f.terminates = λps xs. ∃r. f.graph ps xs r]. *)
  terminating : Subtype.t;  (** [f.terminating], represented by [f.argument]. *)
  call : thm option;
      (** With fixed parameters, [⊢ f.call = λps xs. (ps, xs)]: an
          element's argument, the tuple of a call, as the laws state it.
          Outside a locale the fixed parameters are the class dictionaries,
          which a use of [f.call], like one of [f.graph], supplies from the
          type; without them there is no [f.call] and the laws state the
          tuple [(xs)] itself. *)
  range : thm;
      (** [⊢ ∀ps xs. f.terminates ps xs ⇔ (∃s. f.argument s = f.call ps xs)]:
          the comprehension holds the domain. *)
  result : term;  (** [f.result]. *)
  result_graph : thm;
      (** [⊢ ∀ps xs t r. f.argument t = f.call ps xs ⇒ (f.result t = r ⇔ f.graph ps xs r)]. *)
  equations : thm list;
      (** One for each completed equation, in the order the equations are
          published: at an element [t] whose argument is the equation's,
          under its guards, [f.result t] is the right side, each call read
          as [f.result u] for any [u] whose argument is the call's,
          [∀u. f.argument u = f.call ps a ⇒ …]; the elements of the calls made
          before any case analysis are quantified with [t], as in
          [∀n t u. f.argument t = Suc n ⇒ f.argument u = n ⇒ f.result t = …].
          Such a [u] exists because [t] does: the arguments of a
          terminating call terminate. *)
  induct : thm;
      (** Induction on the graph over the explicit arguments,
          [⊢ ∀ps Q. (∀xs r. step[λa s. Q a s ∧ f.graph ps a s] xs r ⇒ Q xs r) ⇒
          ∀xs r. f.graph ps xs r ⇒ Q xs r], the form the [induct] method
          takes with a chained graph fact. *)
  domain_induct : thm;
      (** Induction over the domain,
          [⊢ ∀ps P. (∀xs r. step[λa s. P a ∧ f.graph ps a s] xs r ⇒ P xs) ⇒
          ∀xs. f.terminates ps xs ⇒ P xs]: [P] holds at a terminating
          argument when it holds at the arguments of its calls, each
          call's result being the graph's. *)
}

val define_result :
  Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> fact:(string -> thm) -> name:Ident.t ->
  t -> Well_founded_definition.analysis -> result
(** Declare [name.terminates], the comprehension [name.terminating] with
    representation [name.argument], with fixed parameters [name.call], and
    [name.result], for the graph of the
    analysed equations as {!define_graph} declared it, and prove the
    result's graph, its equations, induction on the graph and induction
    over its domain, all at
    grade [I]. Fails when one of the
    names is declared. *)

(** The function the equations describe in the delay monad of
    [Prelude.Delay], total at every argument.

    [f.step ps : (A → delay B) → A → delay B] reads the equations' case
    tree with each call [f a] read as [D a], each value returned by
    [Now], and each call's result bound by [delay.bind];
    [f ps xs = delay.fixpoint (f.step ps) (xs)] is the limit of its
    approximations. The step's relational reading is the graph's step, which
    is monotone and continuous, and the step returns at once when its calls
    do; these are proved syntax-directed over the tree, as the graph's
    monotonicity is, and with the graph's closure, induction and
    determinism instantiate the prelude's [delay.fixpoint_converges] and
    [delay.fixpoint_unfold]. All at grade [I]. *)
type computation = private {
  step : thm;  (** [⊢ f.step = λps D i. body[D]]. *)
  definition : thm;  (** [⊢ f = λps xs. delay.fixpoint (f.step ps) (xs)]. *)
  converges : thm;  (** [⊢ ∀ps xs r. f ps xs ⇓ r ⇔ f.graph ps xs r]. *)
  unfold : thm;
      (** [⊢ ∀ps xs r. f ps xs ⇓ r ⇔ body ⇓ r], the body at the explicit
          arguments read in the delay monad with each call [f ps a]: the
          equations hold up to the steps a computation takes, which the
          limit adds as it searches its approximations. *)
}

val define_computation :
  Environment.t -> ?control:Search_control.t -> tuple:(module Tuple.S) -> fact:(string -> thm) -> name:Ident.t ->
  t -> Well_founded_definition.analysis -> computation
(** Declare [name.step] and [name] for the graph of the analysed equations
    as {!define_graph} declared it, and prove their convergence and
    unfolding. [fact] must resolve the laws of [Prelude.Delay] and the
    least solutions of [Prelude.Recursion]. Fails when one of the names is
    declared. *)
