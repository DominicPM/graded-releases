(** Matching modulo class dictionaries: the records of class operations,
    instance equations and coherence laws, the matches that use them, and
    the canonical form of dictionaries.  Nothing here is trusted. *)

open Kernel

(** {1 Dictionaries}

    A class-generic law reaches its operations through a dictionary, as in
    [add (plus_of d) x y], while a concrete term names the instance's own
    operation, [add plus_nat x y].  The two agree through the equations the
    instances supply, such as [plus_of monoid_nat = plus_nat], and matching
    may use such an equation backwards: that is what lets a generic law be
    used at an instance.  An instance with a context supplies each equation
    for every dictionary of the context, [∀c. plus_of (monoid_word c) =
    plus_word c]; used backwards it is instantiated at the dictionary the
    term carries, whether closed or a variable of the goal.

    Where a class inherits one ancestor along two routes, as a ring reaches
    addition through its semiring and through its additive group, a
    dictionary of the ancestor has two spellings. The class's coherence
    laws, [∀d. p d = q d] with [q] the canonical route, say they agree, so
    matching compares two dictionaries of a class by the dictionary they
    are coerced from, and {!canonical_dictionaries_conversion} then puts both
    spellings in the canonical one the elaborator writes. *)

(** The operations of the classes, and the equations between an operation
    applied to a dictionary and what it reduces to. *)
type dictionaries

(** No operations and no equations: matching is purely syntactic. *)
val no_dictionaries : dictionaries

(** Record constants as class operations: methods and superclass
    coercions, whose argument is a dictionary. *)
val add_operations : dictionaries -> constant symbol list -> dictionaries

(** The class operations, in the order recorded.  Records that differ only
    in their equations or resolver share the list, physically. *)
val operations : dictionaries -> constant symbol list

(** Record constants as superclass coercions, from one class's dictionary
    to a superclass's at the same carrier; they are operations too. *)
val add_coercions : dictionaries -> term list -> dictionaries

(** Record those of the theorems that are equations [op a = t] of an
    operation applied to one argument, unconditional and closed, and
    possibly quantified over dictionaries that occur in [a], as an instance
    with a context supplies them; matching reads backwards only those whose
    dictionaries all occur in [t] too, a superclass that needs less of the
    instance's context leaving some out; and those that are coherence laws
    [∀d. p d = q d] between two routes of recorded coercions from one
    dictionary; the rest are ignored. *)
val add_equations : dictionaries -> thm list -> dictionaries

(** Whether {!add_equations} would record the theorem: it is an equation
    of either kind, not recorded already. *)
val records : dictionaries -> thm -> bool

(** Whether a theorem is a sort's coherence premise where it is assumed:
    an equation between coercion routes from two dictionary variables, the
    canonical one on the right possibly empty, which {!add_equations}
    records with its variables fixed. *)
val local_coherence : dictionaries -> thm -> bool

(** Forget the recorded equations that say what one of the theorems says. *)
val remove_equations : dictionaries -> thm list -> dictionaries

val merge_dictionaries : dictionaries list -> dictionaries
(** The operations, coercions and equations of every import, each at its
    first registration, the equations of the later ones read against all the
    operations and coercions; the first resolver given. *)

(** The first with only the equations absent from the second. The
    operations, coercions and coherence laws are those of the classes, which
    are generated with each class and stay whole with it. *)
val difference_dictionaries : dictionaries -> dictionaries -> dictionaries

(** Whether two records hold the same operations, equations, coercions,
    classes and coherence laws, physically and in the same order, and the
    same resolver and unfoldings: whether two ways of making one join agree,
    as a validation asks. *)
val same_dictionaries : dictionaries -> dictionaries -> bool

(** Settle a dictionary by class inference as well: [resolve ~scope ty] is
    the canonical dictionary of the class type [ty] among the variables of
    [scope], reaching one by superclass coercions where it must, or [None].
    Only the front end knows the classes, so it is the front end that
    supplies this, when it applies rules to a goal; merging keeps the first
    one given. *)
val with_resolver : dictionaries -> (scope:(string * simple_type) list -> simple_type -> term option) -> dictionaries

(** Settle a coercion of an instance's dictionary by the instance's own
    equations as well: [unfold name] is the superclass equations [∀ds. c (i
    ds) = t] the instance [name] was declared with, wherever its declaring
    theory is in the ancestry.  They belong to the instance, as a constant's
    definition belongs to it, so a dictionary reached through an imported
    instance is grounded even where the instance it then reaches is declared
    by a theory not imported.  Only the front end can look the instances up,
    so it is the front end that supplies this; merging keeps the first one
    given. *)
val with_unfoldings : dictionaries -> (string -> thm list) -> dictionaries

(** The superclass equations {!with_unfoldings} gives for the coercions
    applied in [tm] to a dictionary built by an instance: for each
    application [c (i …)] in it, those of [i]'s equations whose left side
    applies [c]. *)
val instance_equations : dictionaries -> term -> thm list

(** The dictionary of a class type among the variables of [scope], by the
    resolver {!with_resolver} supplied, and [None] without one. *)
val resolve_dictionary : dictionaries -> scope:(string * simple_type) list -> simple_type -> term option

(** The recorded equations. *)
val dictionary_equations : dictionaries -> thm list

(** The dictionaries of a type, [d : C τ], that the recorded equations
    mention, in the order they were recorded: a class's instances at [τ].
    An equation quantified over the dictionaries of a context names no
    dictionary of its own and gives none. *)
val dictionary_instances : dictionaries -> simple_type -> term list

(** Whether a term is a dictionary: its type is one of the recorded
    classes applied to a carrier. *)
val is_dictionary : dictionaries -> term -> bool

(** Whether any class is recorded, so that some term can be a dictionary:
    without one, {!is_dictionary} holds of no term. *)
val has_classes : dictionaries -> bool

(** [⊢ t = t'] with every route of coercions in [t'] the canonical one the
    coherence laws lead to, and then the recorded coherence premises, which
    is the route the elaborator writes.
    Subterms physically among [settled] are known canonical already and are
    not visited: a rule instantiated at a match need only have the rule's own
    part made canonical, not the target subterms matching bound into it. *)
val canonical_dictionaries_conversion : ?settled:term list -> dictionaries -> Conversion.conversion

(** {!canonical_dictionaries_conversion} when it changes anything: [None]
    where every route is canonical already, with no inference made. *)
val canonical_dictionaries : ?settled:term list -> dictionaries -> term -> thm option

(** Whether a term is a recorded superclass coercion. *)
val is_coercion : dictionaries -> term -> bool

(** A dictionary term as its root and the coercions applied to it, listed
    from the root outwards. *)
val chain : dictionaries -> term -> term * term list

(** The two sides of a recorded equation [∀ds. op a = t]. *)
val equation_sides : thm -> term * term

type roots
(** The roots of the dictionaries a term carries that are free in it, each
    once, in the order they occur. *)

val roots : ?control:Search_control.t -> ?scope:term list -> dictionaries -> term -> roots
(** The roots of [pattern]'s dictionaries, charging [control] a step for
    each subterm visited, followed by the dictionaries among [scope] (none
    by default) that are not among them: the dictionary variables of an
    enclosing proof, from which a target's dictionary may be settled where
    the pattern's own reach none of its class. Read once, they serve every
    target matched against [pattern] ({!settlements}). *)

val no_roots : roots -> bool
(** Whether the term carries no dictionary, so that nothing is settled. *)

(** [settlements dictionaries ~fixed ~flexible (roots pattern)]: the ways of
    settling the dictionary variables among [flexible], of a term that
    [pattern] is to match, from the dictionaries [pattern] itself carries.
    Matching instantiates only the pattern, so a target that quantifies its
    own dictionary, as a class-generic fact does, meets a pattern whose
    dictionary is a projection of a stronger one only once its dictionary
    is that projection: each choice takes every such variable to a root of
    [pattern]'s dictionaries coerced to the variable's class, or, where no
    route of coercions leads there, to the dictionary the resolver gives
    the variable's class at the root's carrier over the root's free
    dictionaries, as an instance with a context does; and its type
    variables, which must not be among [fixed], to the root's carrier.  A
    value that several roots give, as an instance at a concrete carrier
    does from each of the carrier's roots, is one choice.  Each
    is an instantiation for the target, as {!term_match} gives one; a
    variable no root reaches is left as it is, and none is given when no
    variable is settled. Given [aligned], the pattern and the target as
    they stand, an instance is consulted only at a root of the pattern's
    dictionaries that stands where the target has a dictionary over the
    variable, where the two have the same shape, so that a variable is not
    settled at the carrier of some other part of the pattern; a variable
    the alignment reaches nowhere may still take any root. Choices are
    produced lazily and charge [control] while roots, routes and
    combinations are explored. *)
val settlements :
  ?control:Search_control.t -> ?aligned:term * term -> dictionaries -> fixed:simple_type list -> flexible:term list -> roots -> ((term * var) list * (simple_type * type_variable) list) Seq.t

(** {1 Matching} *)

(** First-order matching modulo alpha- and eta-equivalence, with type
    matching.  [term_match ~fixed lconsts pat tm] gives term and type
    instantiations taking [pat] to a term that is [tm] up to eta: an
    abstraction meets a term that is not one by applying that term to a
    fresh bound variable, so [P (λn. a n)] matches [P a] and conversely, and
    {!Matching.eta_bridge} closes the difference. The variables in [lconsts] are not instantiated,
    and neither are the type variables of their types nor those in [fixed]
    (none by default): a theorem's hypotheses are left as they are when
    [lconsts] holds their free variables and [fixed] their type variables,
    as {!Rewrite.hypothesis_types} gives them.

    With [dictionaries], an application of an operation that does not match
    may still match through one of their equations used backwards, and a
    dictionary may match another of its class coerced from the same root,
    a pattern variable at that root standing for the target's root coerced
    to its class; the instantiated pattern is then equal to [tm] only once
    both have their dictionaries normalised by
    {!Rewrite.normalise_dictionaries_conversion}. When an instance needs
    context omitted by one operation, failed local dictionary resolution may
    also use the free parameters of the complete target [tm]. Target binders
    cannot supply escaping dictionaries, and every candidate must still
    agree through its recorded instance equations. Cyclic or excessively
    expanding instance equations raise {!Search_control.Resource_limit},
    rather than being reported as an ordinary mismatch. *)
val term_match :
  ?fixed:simple_type list -> ?dictionaries:dictionaries -> term list -> term -> term -> (term * var) list * (simple_type * type_variable) list

(** Optional matching. Only an ordinary mismatch becomes [None]; malformed
    or revoked kernel values and proof-construction errors propagate. *)
val term_match_opt :
  ?fixed:simple_type list -> ?dictionaries:dictionaries -> term list -> term -> term -> ((term * var) list * (simple_type * type_variable) list) option

(** [higher_match lconsts pat tm] gives the instantiations taking [pat] to
    [tm] after beta-normalisation: a matchable variable applied to [k] of the
    pattern's binders is matched at an abstraction over the [k] corresponding
    binders of the target, which must therefore be the only ones of the
    target's binders free in the part it matches.  The variables of [lconsts]
    are not instantiated, nor are the type variables of their types or of
    [fixed], as for {!term_match}, and an abstraction meets a term that is
    not one up to eta as there.  A pattern outside the fragment fails. *)
val higher_match :
  ?fixed:simple_type list -> ?dictionaries:dictionaries -> term list -> term -> term -> (term * var) list * (simple_type * type_variable) list

(** {!higher_match} with an ordinary mismatch as [None].  A pattern outside
    the fragment still fails, as {!term_match_opt} lets a malformed argument
    propagate. *)
val higher_match_opt :
  ?fixed:simple_type list -> ?dictionaries:dictionaries -> term list -> term -> term -> ((term * var) list * (simple_type * type_variable) list) option
