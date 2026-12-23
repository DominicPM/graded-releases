(** Render proof contexts for diagnostics and editor inspection. Rendered
    obligations never stand in for a checked kernel theorem. *)
val assumptions : Tactics.goal -> (string * Kernel.thm) list
(** A goal's labelled assumptions as they are displayed: one line per fact.
    A member of the bundle [assms] appears under its own label where it has
    one, and as [assms] otherwise; a fact with no label at all, such as a
    case hypothesis a method introduced, as a fresh [‹fact N›]. The goal
    itself is unchanged. *)

val label_unnamed : (string * 'a) list -> (string * 'a) list
(** Name each unlabelled fact of a newest-first listing [‹fact N›] for
    display, numbering oldest first after every [‹fact N›] label present. *)

val distinction : Theory.t -> Dictionary_matching.dictionaries -> fixed:Kernel.term list -> Kernel.term -> Kernel.term -> string option
(** Where two terms that display alike differ, for a refusal that would
    otherwise print the same text twice: the first subterms at which they
    part, as ["X against Y"], a dictionary spelled out as the instances and
    coercions it is built from, and parts that still display alike with
    their types. [None] when the terms are alpha-equivalent. *)

val premise_mismatch : Theory.t -> fixed:Kernel.term list -> premise:Kernel.term -> Kernel.term -> string option
(** Why a supplied fact does not meet a rule's premise, where the two differ
    at a dictionary the premise fixes: the dictionaries spelled out, as
    {!distinction} does, and the theories declaring their constants that no
    import makes visible. [None] where no dictionary the premise fixes
    differs, or where the two also differ in a part the display shows,
    which no instantiation of the fact could close. *)

val locale_fact : Theory.t -> Kernel.thm -> bool
(** Whether a theorem is one of the open locale's facts, which every goal in
    the locale holds: its lemmas, not a statement's own premises or a proof's
    facts. Displays of goals and contexts leave them out and count them. *)

val goals : ?locale:bool -> ?bytes:int -> Theory.t -> Tactics.goal list -> Diagnostic.goal list
(** The goals as a report lists them. The open locale's facts, which every
    goal in it holds, are listed only with [locale] (default false); the
    statement's own premises and the proof's facts are included as space permits.
    [bytes] bounds the combined term displays, with an explicit marker if a
    context is omitted. Failure reports supply a bound; inspection need not. *)

val open_types : Theory.t -> Statement.local -> Diagnostic.t -> Diagnostic.t
(** Explain a failure to prove a local claim whose constants inference left
    at type variables of the claim's own, which no fact of the proof is
    about: [[]] in [have q ∧ P []] is [[] : list γ]. *)

val undetermined_parameter : Theory.t -> Kernel.term -> Kernel.simple_type list -> string
(** [undetermined_parameter theory parameter open_types]: the advice for an
    obtained or case parameter whose type inference left at type variables of
    the claim's own, which no fact of the proof can be about, so that only an
    annotation can say which type is meant: the methods of the step would
    otherwise look for a witness at every type. It names the parameter, the
    type it was read at and [open_types]. *)

val attach : Theory.t -> Tactics.goal list -> Diagnostic.t -> Diagnostic.t
(** Add the current obligations unless a more precise inner report exists,
    without the open locale's facts, whose number a note gives.

    An instance of a class whose constant the goal mentions, and whose laws
    were proved above the goal's bound, is named as well. A goal writes the
    method and never the instance, so the grade it is refused for would
    otherwise have no visible source. *)
