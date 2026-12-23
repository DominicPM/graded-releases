(** The thesis of an [obtain], for the intuitionistic and the classical
    search.

    The goal of an [obtain] is a proposition variable [thesis] that only its
    continuation [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis] concludes.  A proposition
    variable occurring in no rule and in no assumption but such clauses is
    equivalent to the disjunction of the clauses' existentials
    [∃xs. a₁ ∧ … ∧ aₙ], and to [⊥] without a clause: the disjunction proves
    [thesis] through the clauses, and since [thesis] occurs nowhere else, a
    proof of [thesis] is, with the disjunction put for the variable, a
    proof of the disjunction from what the clauses then say, which its own
    cases prove.  So a search loses nothing by proving the disjunction
    instead, and gains the instance the existential makes: a universal
    concluding it meets it there, where the clause, taken towards the
    thesis, was instantiated before anything said at which instance.

    Both searches recognise the goal and rebuild its proof here, so that
    {!Iprover} and {!Blast} cannot differ in what the thesis of an
    [obtain] is.  Nothing here is trusted: the proof is built through the
    kernel. *)

open Kernel

(** [case thesis clause]: the variables and the antecedents of a clause
    [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis], in none of which [thesis] occurs and none
    of whose variables is [thesis]; [None] for a clause of any other
    shape. *)
val case : term -> term -> (term list * term list) option

(** [disjunction thesis clauses]: the right-nested disjunction of the
    existentials [∃xs. a₁ ∧ … ∧ aₙ] of the cases {!case} gives the
    [clauses], the one existential for a single clause and [⊥] for none.
    Every clause must have a case. *)
val disjunction : term -> term list -> term

(** [clauses env thesis ~rules assumptions] sorts the [assumptions], under
    the metavariables [env] has fixed, into the clauses that conclude
    [thesis] and the rest, when [thesis] is a proposition variable, not a
    metavariable, that occurs in none of the [rules] and in no assumption
    but those clauses.  Gives [None] otherwise, and also while an
    assumption mentions a metavariable, which a later choice might bind to
    a term mentioning [thesis].  The clauses are given as the search will
    see them, instantiated under [env]. *)
val clauses : Search.env -> term -> rules:term list -> term list -> (term list * term list) option

(** [prove thesis clauses th]: [thesis] from a proof [th] of
    [disjunction thesis clauses], by cases on the disjunction, each through
    its clause, and from [⊥] without one.  The theorem rests on the
    [clauses] as hypotheses, in place of the disjunction. *)
val prove : term -> term list -> thm -> thm
