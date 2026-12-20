(** A reduction order on first-order terms: weight, then the
    lexicographic order of Polish notation.

    Superposition needs a {e reduction order}: an order on terms that is
    well founded, stable under substitution and stable under context.  With
    one in hand the calculus may refuse an inference whose conclusion is no
    smaller than what it came from, and rewriting with an oriented equation
    terminates.

    Every symbol and variable occurrence weighs one.  A heavier term is
    greater, provided it holds every variable at least as often; terms of
    the same weight are compared, under the same variable condition, by
    their symbols read in Polish (prefix) notation, the first difference
    deciding by the precedence.  This simplifies the Knuth--Bendix order,
    whose tie-break compares arguments by the whole order again: here the
    arguments are compared by the Polish order alone.  The implementation
    says why it is still well founded and stable under substitution and
    context.

    The precedence is read off the problem: a symbol used at greater arity
    is greater, a rarer symbol is greater than a common one of the same
    arity, and the kernel's declaration stamp settles what is left.  A
    symbol of the ordering is a declaration together with the number of
    arguments it is applied to and the type it is used at, so a
    polymorphic constant at two ground instances is two symbols, ordered by
    their types.  A type variable no substitution will replace is rigid,
    and orders like a nullary type constructor.  So the order is total on
    ground terms — terms with no flexible type variables, and no free term
    variables but fixed ones — and does not depend on the order in which
    the problem was given.  Where two instances of one declaration differ in
    a type that still holds a flexible type variable, the order declines,
    since a type substitution could yet make them one.

    The comparison is first-order.  A term holding a λ-abstraction, or a
    variable applied to arguments that {!make} was not told is fixed, is
    reported {!Un} rather than guessed at:
    neither belongs to the signature the ordering is over, and for the
    second, stability under substitution genuinely fails.  Clause literals
    are quantifier-free, so this does not arise in the ordinary way; where
    it does the prover loses the right to restrict an inference and must
    make them all, which costs time and not completeness.

    Nothing here is trusted: the order decides only which inferences are
    worth making, and every theorem is built afterwards through the
    kernel. *)

open Kernel

(** {1 Comparison} *)

(** The result of a comparison.  [Un] is returned both for terms the order
    genuinely leaves apart, such as two distinct variables, and for terms it
    declines to judge. *)
type cmp = Lt | Eq | Gt | Un

(** A precedence over the symbols of one problem. *)
type t

(** The precedence for a problem, given the terms it is stated in.  A symbol
    the precedence never saw sits below every one it did.  The [fixed]
    variables, none by default, are those no substitution will replace: each
    is a symbol of the signature like a constant, may head an application,
    and is not counted as a variable. [step] is called during construction
    and subsequent comparisons; its exceptions propagate. *)
val make : ?step:(unit -> unit) -> ?fixed:term list -> term list -> t

(** Compare two terms.  [Eq] is exactly alpha-equivalence.
    [flexible_types] are the type variables a substitution may still
    replace; the rest are rigid.  Without it every type variable is
    flexible. *)
val compare : t -> ?flexible_types:simple_type list -> term -> term -> cmp

(** Whether the first term is strictly greater than the second, with
    [flexible_types] as for {!compare}. *)
val greater : t -> ?flexible_types:simple_type list -> term -> term -> bool
