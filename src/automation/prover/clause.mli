(** Clauses, and the kernel derivations behind them.

    A clause [l1 ∨ ... ∨ ln] is held as the theorem [{l1', ..., ln'} ⊢ ⊥], where
    [l'] is [¬a] for a positive literal [a] and [a] for a negative one.  Reading
    a negative literal as an assertion rather than as a double denial is what
    keeps the calculus intuitionistic: every rule below is then a rearrangement
    of hypotheses by [discharge], [not_intro] and {!Conversion.cut_hypothesis},
    or the discharge of one against a reflexivity, and none of them reaches for
    a schema.  A refutation is therefore only as classical, and only as
    choice-laden, as the clauses it was given — which is the whole reason for
    clausifying separately.

    Two further things follow from the representation.  The kernel keeps
    hypotheses as a set modulo alpha, so two literals that unify become one
    the moment a substitution is applied and factoring needs no rule of its
    own.  A clause's theorem is lazy: it is built only when needed for
    reconstruction, checking, or renaming it apart for an inference —
    never for deciding subsumption.

    The theorem also rests on the formulae the problem was stated in, so its
    hypotheses are not only the literals.  {!verify} checks that every literal
    a clause claims really is among them; it does not ask the converse,
    which it could not tell from a source formula, and does not need to,
    since a hypothesis left undischarged is refused when the proof is
    finished whereas a literal quietly discharged would not be noticed.

    Nothing here is trusted: unification computes substitutions, the
    inferences say which theorems to combine, and the kernel builds them. *)

open Kernel

(** {1 Literals} *)

(** A literal: an atom, asserted or denied. *)
type literal = { sign : bool; atom : term }

(** The hypothesis a literal contributes to its clause's theorem. *)
val hypothesis : literal -> term

(** The same literal with the other sign. *)
val negate : literal -> literal

(** The literal a term denotes, reading a leading negation as the sign. *)
val literal_of_term : term -> literal

(** The term a literal denotes. *)
val term_of_literal : literal -> term

(** Whether two literals are the same, up to alpha-equivalence. *)
val same_literal : literal -> literal -> bool

(** The two sides of an equational literal. *)
val dest_equation : literal -> (term * term) option

(** {1 Clauses} *)

(** A clause: its literals as a set, the derivation behind it, the variables
    and type variables an inference may instantiate, and a weight for the
    search to choose by. *)
type t

(** [make vars type_variables lits proof] is the clause of those literals,
    standing on that derivation.  The caller owes the invariant {!verify}
    checks. *)
val make : term list -> simple_type list -> literal list -> thm Lazy.t -> t

(** A clause from [Γ ⊢ l1 ∨ ... ∨ ln], read as a right-nested
    disjunction. *)
val of_thm : term list -> simple_type list -> thm -> t

(** The derivation, built on the first demand and kept. *)
val theorem : t -> thm

(** The literals, sorted and without repetition. *)
val literals : t -> literal list

(** The atoms of the literals. *)
val terms : t -> term list

(** Whether this is the empty clause, whose theorem is the refutation. *)
val is_empty : t -> bool

(** The variables an inference may instantiate. *)
val variables : t -> term list

(** How heavy the clause is: its literals and the size of their atoms,
    capped at [max_int] when the count cannot be represented. *)
val weight : t -> int

(** {1 Substitution and unification} *)

(** A substitution for terms and for types. Type ranges are transitively
    resolved for the kernel's simultaneous substitution; term bindings are
    acyclic and agree with those instantiated types. *)
type subst

(** First-order unification over the given variables and type variables,
    with an occurs check on both. Term occurrences are checked after the
    current capture-avoiding substitution, respecting binders. A λ-abstraction
    unifies only with one it is already alpha-equivalent to: clause literals
    are quantifier-free, and guessing past that belongs to a higher-order search. *)
val unify : term list -> simple_type list -> term -> term -> subst option

(** Apply a substitution to the literals and their derivation. Remaining
    flexible variables retain their instantiated types; rigid variables
    introduced by a replacement do not become flexible. *)
val instantiate : subst -> t -> t

(** [rename avoid c] freshens [c]'s flexible term and type variables apart
    from the terms in [avoid] and from every free variable of [c]'s own
    derivation, which it therefore forces. [avoid_types] also excludes type
    variables not represented in those terms. Rigid term variables are not
    renamed, though their types follow the type renaming.  The binary
    inferences below rename their premises apart in the same way, from the
    literals and derivations of both, so that a substitution they apply to a
    derivation can never reach a rigid variable or type variable of the
    other premise, even one hidden in its hypotheses, nor a type variable
    that is flexible in one premise and rigid in the other.  The renaming is
    returned so a chosen literal can be carried across; sorting may change
    its position in the renamed clause. *)
val rename : ?avoid_types:simple_type list -> term list -> t -> t * subst

(** {1 The calculus}

    Each rule returns [None], or no clause, where it does not apply, which
    includes the case of an inference the term order refuses as not worth
    making.  Before anything is renamed or unified, two terms are compared
    by the symbol heading them — a constant, or a variable no substitution
    may replace, with its number of arguments — and a pair whose heads
    differ is dropped at once.

    Where a clause holds a negative literal, the first of them is
    {e selected}, and the clause then takes part in an inference only
    through that literal: it is never the positive side of a resolution,
    never supplies an equation to rewrite with, and is never factored for
    equality; a negative literal is resolved, rewritten in or resolved
    against reflexivity only if it is the selected one.  This is the
    selection strategy of the superposition calculus, which keeps it
    complete. *)

(** [resolve order c1 l1 c2 l2] resolves the two clauses on literals of
    opposite sign whose atoms unify. *)
val resolve : Order.t -> t -> literal -> t -> literal -> t option

(** [inferences order c1 c2] is every resolution between the two clauses
    and every superposition of either's equations into the other, at the
    positions {!positions} offers with [fixed].  The clauses are renamed
    apart once for all of them, and not at all where no pair of literals
    could unify. [step] is called while enumerating candidate pairs and
    positions and before each attempted inference; its exceptions propagate. *)
val inferences : Order.t -> ?step:(unit -> unit) -> ?fixed:term list -> t -> t -> t list

(** Factoring: two literals of one clause, of the same sign, whose atoms
    unify.  The substitution alone does the work. *)
val factor : t -> literal -> literal -> t option

(** Equality resolution: a negative equational literal whose sides unify is
    discharged against reflexivity.  The literal must be the selected
    one. *)
val eq_resolve : t -> literal -> t option

(** The positions of a term superposition rewrites at: the term itself,
    each argument of an application, and the body of an abstraction, and so
    on down.  The head of an application and its partial applications are
    not offered, being no terms of first-order logic, nor is anything
    inside an abstraction at the head; nor is a variable, though a [fixed]
    variable, none by default, is offered as a constant would be.  A
    position is a path: [0] to the function of an application, [1] to its
    argument, [2] under an abstraction. [step] is called during traversal;
    its exceptions propagate. *)
val positions : ?step:(unit -> unit) -> ?fixed:term list -> term -> int list list

(** [superpose order eq l into k path] rewrites the subterm of [k] at
    [path] with the equation [l], which must be a positive equational
    literal of [eq].  The subterm may be anything but a variable of [into]
    that an inference may instantiate.  Both orientations are tried, and the one that would
    make the term grow is dropped; where the order cannot say, both are
    returned and the search pays for it. *)
val superpose : Order.t -> t -> literal -> t -> literal -> int list -> t list

(** Equality factoring, which superposition needs to be complete: two
    positive equations with a side of each unifying leave the second
    discharged and their other sides denied equal.  Each equation is read
    both ways round, so there is a conclusion for each orientation that
    unifies.  None is drawn where the other sides become the same, since
    ordinary factoring gives that clause already. *)
val eq_factor : t -> literal -> literal -> t list

(** {1 Redundancy} *)

(** Whether a clause holds a literal together with its negation, or an
    asserted reflexivity, and so says nothing. *)
val tautology : t -> bool

(** [subsumes c d] is whether every literal of [c] matches one of [d] under
    a single substitution of [c]'s variables alone, so that [d] says no more
    than [c] and may be dropped.  A subsumed clause needs no derivation,
    which is why nothing is returned but the answer, and neither clause's
    derivation is forced to find it. Restrictive literals are matched first.
    At most [limit] candidate checks and unification attempts are made
    (positive, default 4096); exhausting this local heuristic limit returns
    [false], safely retaining a potentially redundant clause. [step] is called
    for every such attempt, and its exceptions propagate. *)
val subsumes : ?step:(unit -> unit) -> ?limit:int -> t -> t -> bool

(** A changing set of clauses, kept so that subsumption asks only the
    clauses that could pass it.  {!subsumes} [c d] is false whenever some
    literal of [c] has a known head (a declared constant, or a variable [c]
    may not instantiate, with its number of arguments) that no literal of
    [d] of the same sign has, unless such a literal of [d] has a head that
    admits anything.  The index files each clause by those heads and asks
    the [subsumes] it is given only of the clauses that pass this test, in
    the order newest first.  An answer is therefore the one asking every
    clause in that order would give; what is saved is the failed checks,
    and the steps they would have charged. *)
module Index : sig
  type clause := t
  type t

  val create : unit -> t

  (** Add a clause, as the newest. *)
  val add : t -> clause -> unit

  (** [subsumed index ~subsumes d] is whether [subsumes c d] for some
      clause [c] of the index. *)
  val subsumed : t -> subsumes:(clause -> clause -> bool) -> clause -> bool

  (** [remove_subsumed index ~subsumes c] removes every clause [d] of the
      index with [subsumes c d]. *)
  val remove_subsumed : t -> subsumes:(clause -> clause -> bool) -> clause -> unit

  (** The clauses of the index, newest first. *)
  val clauses : t -> clause list
end

(** {1 Checking} *)

(** Check that a clause's literals really are among its theorem's
    hypotheses, forcing its derivation; raise [Invalid_argument] otherwise.
    Searches never call this: the kernel's final checks vouch for a proof. *)
val verify : t -> unit
