(** First-order and higher-order matching modulo alpha and eta, with type
    matching, and the eta conversions they rest on.  Nothing here is
    trusted.  The matches take a {!fallback} for a pattern that does not
    meet a term structurally; {!Dictionary_matching} supplies one that
    matches through class dictionaries. *)

open Kernel

(** {1 Eta}

    Higher-order matching solves a pattern variable applied to bound
    variables with the function it names, [g h] rather than [λj. g h j],
    and so compares the terms a pattern variable stands for, and the
    instance with the target, up to eta.  Its instance may therefore differ
    from its target by eta alone; these say so and bridge the difference. *)

(** The eta-short form of a term: every [λx. f x], [x] not free in [f],
    contracted to [f], innermost first.  A term with no such redex is
    returned as it is, physically.  Each physically distinct node is
    normalised once, so a term with sharing keeps it. Traversal uses an
    explicit stack and charges the active work budget. *)
val eta_norm : term -> term

(** Whether two terms are the same up to alpha and eta. *)
val eta_equal : term -> term -> bool

(** [⊢ tm = eta_norm tm]. *)
val eta_conversion : Conversion.conversion

(** [⊢ tm = tm'], [tm'] the eta-short form of [tm] but for the abstraction
    each of the logic's quantifiers binds, which is kept, its body alone
    normalised: [∀x. P (λy. f x y) x] becomes [∀x. P (f x) x], where the
    eta-short form is [forall (P (f x))].  So the form keeps every quantifier a
    proof search takes apart, while terms that differ by eta below their
    quantifiers' binders have one form, up to alpha.  A quantifier applied
    to a term that is not an abstraction is left as it is. *)
val binder_eta_conversion : Conversion.conversion

(** [eta_bridge target th] concludes [target] from [th], whose conclusion
    is the same up to eta. *)
val eta_bridge : term -> thm -> thm

(** {1 First-order matching} *)

(** An ordinary mismatch, with its reason. *)
exception Match_miss of string

(** Fail with an ordinary mismatch. *)
val miss : string -> 'a

(** Match two types, extending a type instantiation; a mismatch is a
    {!Match_miss}. *)
val match_type : simple_type -> simple_type -> (simple_type * type_variable) list -> (simple_type * type_variable) list

(** A term and type instantiation, as matching builds it: [(replacement,
    variable)] pairs. *)
type substitution = (term * var) list * (simple_type * type_variable) list

(** The binders a match has entered, each pattern binder paired with the
    target binder it corresponds to. *)
type binders = (term * term) list

(** [structural_match go lconsts binders pat tm s]: one step of first-order
    matching, [go] matching the subterms.  A pattern variable outside
    [lconsts] takes the term it meets, provided no bound variable of the
    target escapes; everything else must agree up to eta, an abstraction
    meeting a term that is not one by applying that term to a fresh
    variable. *)
val structural_match :
  (binders -> term -> term -> substitution -> substitution) -> term list -> binders -> term -> term ->
  substitution -> substitution

(** What a match tries where a pattern does not meet a term structurally:
    given the recursive match, the binders, the pattern, the term, the
    substitution so far and the failure, it returns an extended
    substitution or raises.  It sets [inverted] when its answer equals the
    target only up to some normalisation, which turns off the final check
    that the instance is the target. *)
type fallback =
  inverted:bool ref -> (binders -> term -> term -> substitution -> substitution) -> binders -> term -> term ->
  substitution -> exn -> substitution

(** [first_order ~fixed ~fallback lconsts pat tm]: the instantiations taking
    [pat] to [tm] up to eta, by {!structural_match} and [fallback] (which
    by default re-raises the failure).  The variables of [lconsts] are not
    instantiated, nor are the type variables of their types or of [fixed].
    A matchable variable applied is treated as far as it can be without
    guessing: applied to distinct bound variables, it is solved for the
    abstraction over them where the structural match misses; applied to
    anything else, it is matched once another of its occurrences has made
    it an abstraction, as the beta-reduced pattern it then is, its other
    occurrences being matched first.  A mismatch is a {!Match_miss}. *)
val first_order : ?fixed:simple_type list -> ?fallback:fallback -> term list -> term -> term -> substitution

(** {1 Higher-order matching}

    A {e pattern} is a term in which every matchable variable that is applied
    at all is applied to distinct variables bound within the term.  Matching
    one is decidable and has a single most general answer; matching outside
    that fragment has neither, so it is refused rather than guessed at.

    This is not how a split rule finds its redex.  The left side of a split
    rule is a matchable head applied to a matchable {e variable}, which is
    not a pattern, and every subterm of the target would answer it equally
    well; {!Simp.split_conversion} is given the scrutinee and builds the
    abstraction itself. *)

(** The beta-normal form of a term.  An instantiation found by
    {!higher_order} puts a redex wherever the pattern applied a variable, so
    what it produces is normalised before use.  A subterm with no redex is
    returned as it is, physically, and each physically distinct node is
    normalised once, so a term with sharing keeps it. Traversal uses an
    explicit stack and charges the active work budget. *)
val beta_norm : term -> term

(** A pattern outside the fragment: matching it has no single most general
    answer, so it is refused rather than guessed at. *)
exception Not_a_pattern of string

(** [higher_order ~fixed ~fallback lconsts pat tm]: the instantiations
    taking [pat] to [tm] after beta-normalisation, a matchable variable
    applied to [k] of the pattern's binders being matched at an abstraction
    over the [k] corresponding binders of the target.  Otherwise as
    {!first_order}; a pattern outside the fragment raises
    {!Not_a_pattern}. *)
val higher_order : ?fixed:simple_type list -> ?fallback:fallback -> term list -> term -> term -> substitution

(** Whether a term is a pattern. *)
val is_pattern : term list -> term -> bool

(** Whether a pattern contains an applied matchable variable, and therefore
    needs higher-order matching to cover all its instances. First-order
    patterns and terms outside the pattern fragment return [false]. *)
val is_higher_pattern : term list -> term -> bool
