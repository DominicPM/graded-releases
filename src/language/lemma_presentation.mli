(** A lemma as its author presented it: the variables it holds fixed, the
    assumptions it names, and what it shows.

    The distinction from {!Statement.t} is about the {e proof}, not the
    theorem. A presented variable is fixed while the proof runs, so the
    author may write its name, and is generalised again at the end; a
    presented assumption is a named local fact, and becomes an antecedent.
    A lemma that presents neither is the degenerate case, and its goal is
    the closed proposition exactly as before. *)

type t = {
  fixed : Kernel.term list;
  coherence : Kernel.term list;
  (** The premises under which the dictionaries of the statement's sorts
      agree, as {!Dictionary.coherence} gives them. The author writes none:
      a sort is read as a class with its classes as parents would be, and
      these are what that class's coherence laws would say. *)
  assumptions : (string * Kernel.term) list;
  conclusion : Kernel.term;
  case_names : string list option;
  (** Alternative names for an [obtains] continuation statement. *)
}

val make : ?fixed:Kernel.term list -> ?coherence:Kernel.term list -> ?assumptions:(string * Kernel.term) list ->
  ?case_names:string list -> Kernel.term -> t
(** Present a conclusion, fixing the given variables ahead of every other free
    variable of the assumptions and the conclusion, which are fixed after them
    in the order {!Statement.make} gives, reading the assumptions before the
    conclusion. The assumptions retain the order written.

    Presenting nothing fixes nothing: the conclusion is closed over its own
    free variables instead, so a lemma that says only what it shows keeps the
    goal it has always had. Naming one variable fixes them all, because an
    assumption may mention a variable that was not listed and quantifying
    that one inside the conclusion would state something else. Coherence
    premises present the dictionaries they relate, and so fix them all too. *)

val proposition : t -> Kernel.term
(** What the lemma states: the written assumptions, the coherence premises
    and the continuations of an [obtains] statement implied in turn, under
    the fixed variables universally quantified in the order they were
    presented. This is the obligation, and the theorem published on
    discharging it. The coherence premises follow what the author wrote, so
    that [rule] and [OF] meet the written assumptions first, as they would
    were the sort a class. *)

val assumptions_bundle : string
(** [assms], the name under which a lemma's assumptions are cited together.
    An author may not give it to a single assumption. *)

val written_assumptions : t -> (string * Kernel.term) list
(** The assumptions the author wrote, without the continuations an [obtains]
    statement adds after them. *)

val assumption_facts : (string * 'a) list -> (string * 'a) list
(** The labelled facts that a lemma's assumptions, in the order written,
    make: each under its own name, except the one unnamed assumption already
    called [assms], and then all of them, in order, as the bundle [assms].
    Bundle members are selected as [assms(2)]. *)
