(** The trusted kernel of graded higher-order logic.

    A theorem is a sequent [ctx; hyps |- conclusion @ grade].  The variable
    context [ctx] lists the variables in scope, so that types may be empty
    and a variable is a witness only over its context.  The [grade] is an
    upper bound on the foundational principles the derivation used: a named
    world from the paper's Figure 1.

    The type {!thm} is abstract.  Its values exist only as results of the
    primitive rules and declaration principles below, and of {!share},
    which re-presents a theorem it is given as the same judgement.  The trusted
    code is the library [graded_trusted], compiled on its own from
    [src/trusted] so that it can depend on nothing else.  Outside it, only
    this module, {!World}, {!Work_budget} and {!Util} are visible; its
    certificates and hash-consed sets are private.  {!Work_budget} grants
    no authority, but the [poll] callbacks it is given are client code, run
    from inside kernel operations: one may raise, which abandons the
    operation without producing a theorem, and none can observe the
    operation's intermediate state.

    Types and terms are private: they can be inspected by pattern matching
    but built only through the checked constructors, so every type and term
    is well formed and uses at most one declaration of each name.  Every
    symbol, compound term and theorem carries a {!certificate} naming the
    declaration identities it depends on, including those that inference
    erased from its syntax; a signature admits it only if it declares each
    of them.

    Kernel values are compared with the functions of this module, never
    with polymorphic equality, [compare] or [Hashtbl.hash]: symbols and
    compound terms carry certificates, whose comparison is expensive and
    says nothing about the value.

    Kernel values are acyclic: no symbol, type, term, grade or theorem
    contains itself, so traversals of their representation terminate.
    Caches of what the kernel derives from a value live outside it, in
    tables keyed by stamp or by physical identity.

    The kernel is initialised with the nine connective definitions, the
    natural numbers object and the thirteen foundational schemas before any
    client code runs, so those names always carry their intended meaning.

    Sharing: terms and types are trees in the interface but DAGs in memory, and
    a term built by repeated sharing can be exponentially larger than its
    representation.  {!term_type_variables}, {!type_variables} and the summary
    of a type visit each physically distinct node once, so their work is linear
    in the number of distinct nodes.  {!is_free_in} rules a variable out from
    its term's filter in constant time and otherwise looks it up in the term's
    free-variable set.  An abstraction clears its binder's bit from the
    filter where a walk of at most 64 nodes of its body, entering only
    those whose filters hold that bit, finds no other free variable setting
    it ({!Summary}), so that a closed term, its own binders included, is
    usually known closed in constant time and no traversal enters it.  {!free_set} visits each
    distinct node whose set is not cached once, merging the sets of its parts,
    so its work is linear in the total size of the sets it computes.
    {!free_variables}, {!free_variables_of_list} and {!free_variables_within}
    are built on {!free_set}: {!free_variables} and {!free_variables_of_list}
    then visit each distinct node at most once more, entering neither a closed
    subterm nor a function whose free variables are all free in its argument.

    {!substitute} visits each distinct node at most once for each distinct
    substitution it is reached under: the one given, restricted at each
    abstraction to the variables free in it and extended there by the renaming
    of a binder that would capture, substitutions being compared by their
    contents.  It does not enter a subterm whose recorded variable filter rules
    out every substituted variable, nor an abstraction in which no substituted
    variable is free; it decides capture from {!free_set}, computing the set of each node
    at most once, and substitutes each body once.  {!instantiate} first
    instantiates without renaming, visiting each distinct node once, until it
    meets two distinct variables with equal instances.  Only then can a binder
    capture, and it starts again, visiting each distinct node at most once for
    each distinct renaming of captured binders it is reached under, restricted
    at each abstraction to the variables free in it, and deciding capture from
    {!free_set} as {!substitute} does.  Both return unchanged subterms
    themselves.  The declaration principles and {!abstraction_congruence} use
    only these traversals.  The structural comparisons {!term_equal},
    {!term_compare}, {!alpha_compare} and {!alpha_equal} stop at physically
    equal subterms (outside a correspondence between binders that rename one
    of the subterms' variables, for the last two).

    A compound type records its support and certificate when it is built, and
    a compound term its type, support and certificate, so {!type_of},
    {!type_support}, {!term_support} and the certificates of types and terms
    take constant time.  The free-variable set of a term
    ({!free_set}) is cached likewise once computed.  Contexts and
    free-variable sets are kept as hash-consed sets, so
    the rules' checks that a term lies over its context, and the work of a
    rule on a context, cost the parts in which the sets differ rather than
    the whole context.

    Stack use: {!free_variables}, {!free_variables_of_list}, {!free_set},
    {!free_variables_within}, {!is_free_in}, {!term_type_variables} and
    {!type_variables} keep their pending work in
    explicit lists, so their stack depth is constant.  The remaining operations
    on syntax, among them {!substitute}, {!instantiate}, {!alpha_compare},
    {!type_equal}, {!term_equal}, {!term_compare}, {!substitute_types} and the
    merging of hypothesis lists, recurse on the depth of a term or type or on
    the length of a list.  They rely on the growable stack of OCaml 5, whose
    default limit (about 1 GiB on 64-bit systems, set by the [l] parameter of
    [OCAMLRUNPARAM]) is far beyond the depth of any term built in practice; a
    deeper term raises [Stack_overflow] and never produces a theorem.

    An operation whose condition does not hold raises {!Refused}.  Any
    other exception, [Failure] and [Invalid_argument] among them, is a
    defect of the kernel or of its caller, never a judgement about the
    input. *)

type origin =
  | Kernel_condition
      (** A kernel rule's side condition did not hold, a declaration clashed
          with one already made, or a theory image was malformed or did not
          match its signature.  The kernel refuses with this origin alone. *)
  | Grade_exceeded
      (** A proof was found, but its grade is above the bound of the goal it
          was to prove. *)
  | Not_applicable
      (** What a reader wrote cannot be accepted, or a method or derived rule
          does not apply to what it was given: an answer about the input,
          which a caller may meet by trying something else. *)
  | Fault
      (** A proof procedure's own certificate or replay was rejected: a
          defect of Graded, not an answer about the goal, for which no other
          method stands in. *)
(** Where a refusal comes from.  Handlers decide by the origin, never by
    the wording of the reason. *)

exception Refused of {origin : origin; reason : string}
(** An operation refused its input.  A kernel operation refuses with origin
    {!Kernel_condition} and a reason that reads ["<operation>: <condition>"],
    naming the kernel operation and the condition that did not hold.
    Clients that try a rule and fall back when it does not apply catch this
    exception.  It is also the refusal of every layer above the kernel,
    where it is named [Refusal.Refused] and carries the other origins. *)

type signature
(** Immutable declaration environment. Operations return extensions without
    changing their input. Independently declared names have distinct identities. *)

(** {1 Syntax} *)

(** The kind of a symbol that names a type constructor. *)
type type_constructor

(** The kind of a symbol that names a constant. *)
type constant

type 'kind declaration
(** Opaque declaration metadata carried by a symbol of the given kind. *)

type certificate
(** Opaque nominal dependencies retained by symbols, terms and theorems. *)

type 'kind symbol = private {
  name : string;
  stamp : int;
  declaration : 'kind declaration;
  certificate : certificate;
}
(** A declaration identity allocated by the kernel, indexed by the kind of
    declaration it names, so that a type constructor and a constant
    cannot stand for one another. Stamps are never reused; names are
    only for lookup and display. Clients cannot construct symbols. *)

type type_summary
(** What the kernel records of a compound type when it builds it: a hash of
    its whole structure, its certificate and its support, so that none of
    them is recomputed by walking the type.  Patterns ignore it. *)

(** Simple types: type variables and applied type constructors.  The
    constructors [prop] and [fun] are primitive; every other constructor is
    declared through the kernel.  An application
    [Type_application (constructor, arguments, _)] carries its
    {!type_summary}. *)
type simple_type = private
  | Type_variable of string
  | Type_application of type_constructor symbol * simple_type list * type_summary

type summary
(** What the kernel records of a compound term when it builds it: a hash of
    its whole structure, its certificate, its support and its type, so that
    none of them is recomputed by walking the term, and an identity that
    tells it apart from structurally equal copies built apart, for the
    kernel's tables of physical nodes.  Patterns ignore it.  Because copies
    differ in their identity, polymorphic equality, comparison and hashing
    do not decide the structure of terms: compare them with {!term_equal},
    {!alpha_equal} or {!term_compare}, and hash them with {!term_hash}. *)

(** A variable: a name and a type, with their hash, computed when it is made.
    A variable is identified by its name and type together.  A binder is a
    [var], so an abstraction cannot bind anything but a variable. *)
type var = private { var_name : string; var_ty : simple_type; var_hash : int }

(** Terms of the simply typed lambda calculus with named variables.
    Constants carry the type instance at which they are used.  An application
    [Application (f, x, _)] and an abstraction [Abstraction (v, body, _)]
    carry their {!summary}. *)
type term = private
  | Variable of var
  | Constant of constant symbol * simple_type
  | Application of term * term * summary
  | Abstraction of var * term * summary

(** {1 Comparison}

    Types and terms are compared structurally, bound variable names
    included (see {!alpha_compare} for alpha-equivalence); a symbol is its
    identity.  The orders put names before identities, so they do not
    depend on the order in which declarations were made. *)

(** Whether two symbols are the same declaration. *)
val symbol_equal : 'kind symbol -> 'kind symbol -> bool

(** A total order on symbols: by name, then by identity. *)
val symbol_compare : 'kind symbol -> 'kind symbol -> int

(** Structural equality of types. *)
val type_equal : simple_type -> simple_type -> bool

(** A total order on types, consistent with {!type_equal}. *)
val type_compare : simple_type -> simple_type -> int

(** Structural equality of terms. *)
val term_equal : term -> term -> bool

(** A total order on terms, consistent with {!term_equal}.  Contexts are
    sorted by it. *)
val term_compare : term -> term -> int

(** A hash consistent with {!term_equal}: structurally equal terms hash
    alike.  It takes constant time, since a compound term or type carries the
    hash of its whole structure, and a variable or constant is hashed by its
    name or declaration and the hash of its type.  Alpha-equivalent terms that
    bind different names may hash differently. *)
val term_hash : term -> int

(** A hash of a term node up to physical identity, for tables that compare
    nodes with [( == )]: a compound term is hashed by the identity in its
    {!summary}, so structurally equal copies built apart hash apart, and a
    variable or constant by {!term_hash}.  It takes constant time.  It is
    not consistent with {!term_equal}, differs between runs, and is never
    part of a term's structure, an image or a fingerprint. *)
val node_hash : term -> int

(** Theorems, constructible only by this module.  The grade of a theorem
    is a named world: {!World.join} and {!World.leq} combine and compare
    grades. *)
type thm

(** {1 Types} *)

(** The declared type constructors with their arities, in canonical name order.
    This builds the whole list: to look one constructor up use
    {!type_arity_opt}, and to search or accumulate use {!exists_type} and
    {!fold_types}, which build nothing. *)
val types : signature -> (string * int) list

(** [exists_type predicate signature] is whether [predicate name arity] holds
    of some declared type constructor.  It visits them in no particular order
    and stops at the first that satisfies it. *)
val exists_type : (string -> int -> bool) -> signature -> bool

(** [fold_types visit signature initial] folds [visit] over the declared type
    constructors in canonical name order, without listing them. *)
val fold_types : (string -> int -> 'a -> 'a) -> signature -> 'a -> 'a

(** The arity of a declared type constructor; fails if it is undeclared. *)
val type_arity : signature -> string -> int

(** The arity of a type constructor, or [None] if it is undeclared. *)
val type_arity_opt : signature -> string -> int option

(** The support of a declared type constructor. *)
val type_constructor_support : signature -> string -> World.t

(** The identity of a declared type constructor, to recognise it in syntax
    with {!symbol_equal}. *)
val type_symbol : signature -> string -> type_constructor symbol

(** The symbol of a type constructor, or [None] if it is undeclared. *)
val type_symbol_opt : signature -> string -> type_constructor symbol option

(** Apply a declared type constructor to arguments, checking its arity and
    that the arguments use only the signature's declarations. *)
val make_type : signature -> string * simple_type list -> simple_type

(** A type as written: type variables, and constructors applied by name. *)
type type_syntax = Named_variable of string | Named_application of string * type_syntax list

(** The type that a {!type_syntax} names in a signature, as {!make_type}
    would build it from the leaves up.  It fails where a constructor is
    undeclared or is applied to a different number of arguments.  Every
    constructor it applies is the signature's own, whose declarations the
    signature contains, so unlike {!make_type} it checks no certificate
    against the signature. *)
val make_named_type : signature -> type_syntax -> simple_type

(** A type variable. *)
val make_type_variable : string -> simple_type

(** Whether a type is a type variable. *)
val is_type_variable : simple_type -> bool

(** A type variable: the key of a type substitution.  It is a type, to
    which it coerces with [:>], and only {!to_type_variable} makes one, so a
    type substitution has no other keys. *)
type type_variable = private simple_type

(** The type variable a type is; fails if it is a type application. *)
val to_type_variable : simple_type -> type_variable

(** The type variables occurring in a type, each once, ordered by their
    last occurrences from left to right. *)
val type_variables : simple_type -> simple_type list

(** Simultaneous substitution of types for type variables, given as
    [(replacement, variable)] pairs.  Fails if the result would use
    conflicting declarations. *)
val substitute_types : (simple_type * type_variable) list -> simple_type -> simple_type

(** The type [prop] of propositions, interpreted by the subobject classifier. *)
val prop_type : simple_type

(** The type variable [α]. *)
val alpha_type : simple_type

(** The type variable [β]. *)
val beta_type : simple_type

(** {1 Terms} *)

(** The declared constants with their generic types, in canonical name order.
    This builds the whole list: to look one constant up use
    {!constant_type_opt}, and to search or accumulate use {!exists_constant}
    and {!fold_constants}, which build nothing. *)
val constants : signature -> (string * simple_type) list

(** [exists_constant predicate signature] is whether [predicate name ty]
    holds of some declared constant.  It visits them in no particular order
    and stops at the first that satisfies it. *)
val exists_constant : (string -> simple_type -> bool) -> signature -> bool

(** [fold_constants visit signature initial] folds [visit] over the declared
    constants in canonical name order, without listing them. *)
val fold_constants : (string -> simple_type -> 'a -> 'a) -> signature -> 'a -> 'a

(** The generic type of a declared constant. *)
val constant_type : signature -> string -> simple_type

(** The generic type of a constant, or [None] if it is undeclared. *)
val constant_type_opt : signature -> string -> simple_type option

(** The support of a declared constant. *)
val constant_support : signature -> string -> World.t

(** The identity of a declared constant, to recognise it in syntax with
    {!symbol_equal}. *)
val constant_symbol : signature -> string -> constant symbol

(** The symbol of a constant, or [None] if it is undeclared. *)
val constant_symbol_opt : signature -> string -> constant symbol option

(** The type of a term. *)
val type_of : term -> simple_type

(** A total order on terms that identifies exactly the alpha-equivalent ones.
    As {!alpha_equal}, outside binders it orders a pair of nodes once, so
    ordering copies built apart, as joining and sorting a theorem's
    hypotheses does, costs time linear in their nodes. *)
val alpha_compare : term -> term -> int

(** Whether two terms are alpha-equivalent: exactly when {!alpha_compare} gives
    [0], and at no greater cost.  Outside binders a pair of nodes is compared
    once, so two copies of a shared term built apart compare in time linear
    in their nodes, not in the paths through them. *)
val alpha_equal : term -> term -> bool

(** Whether a term is a variable. *)
val is_variable : term -> bool

(** A variable of the given name and type. *)
val make_variable : string * simple_type -> term

(** The variable a term is, as the key of a substitution; fails if it is not
    a variable. *)
val to_variable : term -> var

(** A variable as a term. *)
val var_term : var -> term

(** A declared constant at the instance of its generic type given by a
    type substitution. *)
val make_constant : signature -> string * (simple_type * type_variable) list -> term

(** The constant with the type variable [α] of its generic type replaced by
    the given type, as {!make_constant} builds it at [α := ty], without
    looking the constant up or building its type again on a cache hit.
    Fails if the instance and the symbol use conflicting declarations.
    Cache hits and misses charge no proof work. *)
val constant_at : constant symbol -> simple_type -> term

(** A declared constant at the given type, which must be an instance of its
    generic type; fails otherwise.  It is the constant {!make_constant}
    builds at the substitution taking the generic type to this one, without
    building that type again. *)
val make_constant_at_type : signature -> string * simple_type -> term

(** An abstraction; the binder must be a variable, and the binder and the
    body must not use conflicting declarations. *)
val make_abstraction : term * term -> term

(** An application; the argument must have the function's domain type, and
    the function and the argument must not use conflicting declarations. *)
val make_application : term * term -> term

(** The free variables of a term, each once, ordered by their last
    occurrences from left to right. *)
val free_variables : term -> term list

(** The free variables of a list of terms. *)
val free_variables_of_list : term list -> term list

(** The free variables of a term, sorted by {!term_compare} without
    duplicates.  The set of a compound term is computed from those of its
    parts and kept in a bounded per-domain cache, with the list once it is
    asked for, so a later request usually costs constant time and returns
    the same list. *)
val free_set : term -> term list

(** Whether every free variable of the term is in the list.  A list
    sorted by {!term_compare} without duplicates, as a context is, is
    merged against the term's free-variable set; any other list is sorted
    first. *)
val free_variables_within : term list -> term -> bool

(** Whether a variable occurs free in a term. *)
val is_free_in : term -> term -> bool

(** What a term records of its free variables when it is built, read as
    plain data, for tests and diagnostics: no inference rests on it. *)
module Summary : sig
  val filter : term -> int
  (** The term's filter of its free variables: it holds the bit of every
      free variable, and a variable's filter is its bit alone. *)

  val admits : term -> term -> bool
  (** [admits tm v] is whether the term's filter of its free variables
      leaves the variable [v] possible: it is [true] for every variable
      free in [tm], and [false] proves [v] not free. Fails on a term that
      is not a variable. *)

  val closed : term -> bool
  (** Whether the filter rules out every variable, which proves the term
      closed in constant time. Where every walk that built the term
      finished, it holds exactly when the term is closed, binders and
      all. *)
end

(** The type variables occurring anywhere in a term, each once, ordered as
    by {!type_variables}, reading a term's binders before their bodies and
    functions before their arguments. *)
val term_type_variables : term -> simple_type list

(** A variant of a variable, obtained by priming, free in none of the terms;
    it fails on a term that is not a variable. *)
val variant : term list -> term -> term

(** Simultaneous capture-avoiding substitution of terms for variables,
    given as [(replacement, variable)] pairs of equal types; of several
    pairs for one variable, the first applies.  A bound variable is renamed,
    by priming, exactly where a replacement substituted beneath it has it
    free.  Fails if a replacement's type differs from its variable's, or
    if the result would use conflicting declarations. *)
val substitute : (term * var) list -> term -> term

(** Instantiation of type variables throughout a term, renaming bound
    variables that would otherwise be captured.  Fails if the result would
    use conflicting declarations. *)
val instantiate : (simple_type * type_variable) list -> term -> term

(** The support of a type: the join of the supports of its constructors. *)
val type_support : simple_type -> World.t

(** The support of a term: the join of the supports of the constants and
    type constructors occurring in it, including those in its types. *)
val term_support : term -> World.t

(** {1 Theorems} *)

(** The context, hypotheses, conclusion and grade of a theorem. *)
val destruct_theorem : thm -> term list * term list * term * World.t

(** The variable context, sorted by {!term_compare} without duplicates.
    The kernel keeps a context as a set and lists it once, when first
    asked. *)
val context : thm -> term list

(** The hypotheses, sorted by {!alpha_compare}. *)
val hypotheses : thm -> term list

(** The conclusion. *)
val conclusion : thm -> term

(** The grade: an upper bound on the foundational requirements of the
    derivation. *)
val grade : thm -> World.t

val axiom_dependencies : thm -> string list
(** The foundational axiom names in the theorem's actual declaration
    certificate, including dependencies erased from its visible syntax,
    in canonical name order. This observes evidence and constructs none;
    nominal identities are never exposed or deserialised. *)

(** A variable context handed to a primitive rule.  The rules take this type
    rather than a list, so a list is checked to hold only variables, and
    normalised, once, when the context is made. *)
module Context : sig
  type t

  (** The context of the given variables, in any order and with any
      repetition; fails if an entry is not a variable. *)
  val of_terms : term list -> t
end

(** {1 The primitive rules of Figure 2}

    Rules combining theorems join their contexts, hypotheses and grades;
    rules handed syntax join its support into the grade.  A rule whose
    premises or syntax use conflicting declarations of one name fails. *)

(** [reflexivity ~context:ctx t] is [ctx; |- t = t], at the support of
    [ctx] and [t].  Without [context], the context is the free variables of
    [t]. *)
val reflexivity : ?context:Context.t -> term -> thm

(** From [l = m] and [m' = r], with [m] and [m'] alpha-equivalent, derive [l = r]. *)
val transitivity : thm -> thm -> thm

(** From [f = g] and [x = y] derive [f x = g y]: the paper's MkComb. *)
val application_congruence : thm -> thm -> thm

(** [application_congruence_at node th1 th2] is [application_congruence th1
    th2] with [node] itself as the left side [f x] of its conclusion, where
    [node] is an application whose function and argument are physically [f]
    and [x], and is [application_congruence th1 th2] otherwise.  The
    conclusion is the same term either way: no node is built that
    [application_congruence] would not build.  A caller rebuilding a term it
    holds, as a congruence over the spine of an evaluated call does, so
    keeps its own node as the left side, and a later transitivity meets the
    middle terms physically rather than comparing two separately built
    copies. *)
val application_congruence_at : term -> thm -> thm -> thm

(** [abstraction_congruence x th]: from [ctx, x; hyps |- l = r], with [x] free
    in no hypothesis, derive [ctx; hyps |- (\x. l) = (\x. r)], removing [x] from
    the context.  {!instantiate_variables} also drops the variables it replaces,
    and {!instantiate_type_variables} merges variables that its instantiation
    makes equal. *)
val abstraction_congruence : term -> thm -> thm

(** [beta ~context:ctx ((\x. b) x)] is [ctx; |- (\x. b) x = b].  Without
    [context], the context is the free variables of the redex. *)
val beta : ?context:Context.t -> term -> thm

(** [assume ~context:ctx p] is [ctx; {p} |- p] for a proposition [p] over
    [ctx].  Without [context], the context is the free variables of [p]. *)
val assume : ?context:Context.t -> term -> thm

(** From [l = r] and [l'], with [l] and [l'] alpha-equivalent, derive [r]. *)
val equality_modus_ponens : thm -> thm -> thm

(** From [G1 |- p] and [G2 |- q] derive [(G1 - q) u (G2 - p) |- p = q]:
    the paper's DeductAntisym. *)
val deduction_antisymmetry : thm -> thm -> thm

(** Instantiate type variables throughout a theorem, including its
    context, joining the support of the replacement types. *)
val instantiate_type_variables : (simple_type * type_variable) list -> thm -> thm

(** [instantiate_variables ~context:ctx' theta th] substitutes terms over
    the new context [ctx'] for variables of [th].  Every variable of the old
    context that is not replaced must remain in [ctx'], so weakening is the
    case of an empty substitution.  Joins the support of [ctx'] and of the
    replacements.  Without [context], the new context is the least one
    accepted: the variables of the old context that are not replaced and
    the free variables of the replacements. *)
val instantiate_variables : ?context:Context.t -> (term * var) list -> thm -> thm

(** [lift g th] raises the grade of [th] to [g], which must be above it: a
    result of a weaker world may be used in a stronger one. *)
val lift : World.t -> thm -> thm

(** {1 The recorded theory and the three kinds of declaration} *)

(** Every recorded foundational schema, in canonical name order. *)
val axioms : signature -> (string * thm) list

(** The recorded foundational schema of a name, if there is one. *)
val axiom : signature -> string -> thm option

(** The term definitions and unique specifications, by constant name, in
    canonical name order. *)
val definitions : signature -> (string * thm) list

(** The definition or unique specification of a constant, if it has one. *)
val definition : signature -> string -> thm option

(** [new_basic_definition (c = t)] defines [c] by the closed term [t],
    whose type variables must occur in its type.  The constant and the
    returned [|- c = t] carry the support of [t]. *)
val new_basic_definition : signature -> term -> signature * thm

(** [new_specification c th] introduces [c] from a closed theorem
    [|- ?!x. P x] whose type variables all occur in the type of [x], and
    returns [|- P c].  The constant's support is the grade of [th] joined
    with the support of [P]. The returned theorem retains the dependencies
    of [th] even if [P] ignores its argument. *)
val new_specification : signature -> string -> thm -> signature * thm

(** The comprehension types, with their representation constants and laws,
    in canonical name order. *)
val type_definitions : signature -> (string * (string * thm * thm)) list

(** The representation constant and laws of a comprehension type, if the
    type is one. *)
val type_definition : signature -> string -> (string * thm * thm) option

(** [new_basic_type_definition ~type_name ~rep_name ~parameters p] carves
    the new type [type_name] out of the host type of the closed predicate
    [p], with the representation constant [rep_name].  [parameters] lists
    the type variables of [p], each once, in the order in which the new
    type constructor takes them as arguments; it fails if an entry is not a
    type variable, is repeated, or the set differs from the type variables
    of [p].  No witness is required, so the type may be empty, and no
    abstraction map is produced.  Returns the injectivity law
    [|- !a b. rep a = rep b ==> a = b] and the range law
    [|- !r. p r = (?s. rep s = r)], both at the support of [p]. *)
val new_basic_type_definition :
  signature -> type_name:string -> rep_name:string -> parameters:simple_type list -> term -> signature * (thm * thm)

(** Reapply an existing type constructor to new arguments, checking its
    arity and that the arguments use no conflicting declarations. *)
val apply_type : type_constructor symbol -> simple_type list -> simple_type

module Signature : sig
  type t = signature

  val initial : t
  (** Connectives, natural numbers object and the thirteen foundational schemas. *)

  val merge : t -> t -> t
  (** Commutative import join; conflicting identities at the same name are rejected.
      Declaration enumeration is independent of import and allocation order. *)

  val declarations : t -> int
  (** The number of declarations, in constant time.  A join copies the
      smaller of two signatures into the larger, so joining a list in
      decreasing order of this number copies least. *)

  val admits : t -> thm -> bool
  (** Whether the signature declares every declaration the theorem depends
      on, including those erased by inference. *)

  val admits_term : t -> term -> bool
  (** Whether the signature declares every declaration the term uses: its
      constants and the type constructors of its types. *)

  val admits_type : t -> simple_type -> bool
  (** Whether the signature declares every type constructor of the type. *)

  val declared_since : origin:t -> t -> string list * string list
  (** [declared_since ~origin s]: the type constructors and the constants
      that [s] declares and [origin] does not, each in name order.  Its
      cost is bounded by the declarations in which the two differ, not by
      the declarations they share. *)

  val same_declarations : t -> t -> bool
  (** Whether two signatures declare exactly the same identities under the
      same names, whatever the order of their declarations and imports. *)
end

(** {1 Sharing and caches} *)

val share_term : term -> term
(** The term made of interned nodes: one node for each structure, shared by
    every domain, held weakly, so that terms made apart share what they have
    in common. The result is {!term_equal} to the argument, and the argument
    itself where it is interned already. Charges no work. *)

val share : thm -> thm
(** Re-presentation, not inference: the theorem itself, with its
    hypotheses and conclusion made of interned nodes as {!share_term} makes
    them; its context is a hash-consed set already. Its certificate, grade
    and context set are the argument's; its
    hypotheses, in the same order, and its conclusion are {!term_equal} to
    the argument's. Every rule compares syntax by structure, so no
    operation tells the two apart except by physical identity. A theory
    shares the theorems it keeps, so that theorems checked apart do not each
    hold a copy of their common statements. Charges no work. *)

val make_sharer : unit -> thm -> thm
(** As {!share}, using a bounded traversal memo across successive
    theorems with common subterms. Use the returned function on its
    creating domain and only for the batch that needs it: its memo is not
    synchronised, so a call from any other domain raises [Invalid_argument]. *)

val forget_caches : unit -> unit
(** Drop the calling domain's memos of certificate unions, of constant
    instances and of free-variable sets. They are recomputed alike when next
    asked for, so this changes no result; it lets an idle domain hold no
    term, nor certificate of a signature, that nothing else uses. *)

(** {1 Theory images}

    A theory image records checked theorems so that a later process can admit
    them without re-deriving them.  {!Image.theorem} is the one operation of
    this kernel that produces a theorem without a derivation: it trusts that
    its bytes are an authentic record, written by {!Image.encode} with this
    kernel, of theorems this kernel derived.  Which bytes to trust is decided
    outside the kernel.  Admitting anything needs the {!Image.authority},
    which a process can claim once, so only the claimant and code it lends
    the authority to can use this exception.  That bounds which code admits,
    not which bytes are admitted: those are only as authentic as whatever
    vouches for them, such as a seal.  {!Image.disable} withdraws the
    operation from a process for good, and {!Image.admitted} counts its uses.

    Admission checks what can be checked cheaply.  Types and terms are rebuilt
    through the checked constructors above, against the receiving signature.
    Context entries must be variables, and the hypotheses and conclusion
    propositions over the context.  Every declaration the theorem depends on,
    both those its statement mentions and those its proof used invisibly, the
    foundational axioms among them, is recorded with a fingerprint of its
    meaning: a digest of its kind, name, generic type or arity, support and
    defining theorem, in which the declarations a definition mentions appear
    by their own fingerprints.  The receiving signature's declaration of each
    name must have the recorded fingerprint, so a theorem never survives a
    change in the meaning of anything it depends on.  The admitted theorem's
    certificate joins the receiving declarations' certificates, so its
    {!axiom_dependencies} contain the recorded ones; its grade is the recorded
    grade, which must lie above the support of every recorded declaration and
    of its statement.  A recorded basic definition is made again by
    {!new_basic_definition}, admitting nothing, so that it and every theorem
    over it have the certificates they had when recorded. *)
module Image : sig
  val format : int
  (** The version of the byte format, part of every image. *)

  val encode : ?origin:signature -> ?types:simple_type list -> ?terms:term list -> signature -> thm list -> string
  (** Record theorems, in order, with the fingerprints of their declarations
      in the signature, and the [types] and [terms], in order, as roots of
      their own.  Fails if the signature does not admit one.  Terms shared
      between and within them are recorded once.  With [origin], which the
      signature extends, also record every declaration the signature makes
      beyond it, in the order they were made: a constant by the predicate
      its defining theorem instantiates, its support and the declarations
      its unique existence used, a comprehension type by its parameters and
      predicate, each with its fingerprint. *)

  val recorded_alike : thm -> thm -> bool
  (** Whether {!encode} records two theorems alike: the same context,
      hypotheses and conclusion, structurally, the same grade and the same
      certificate.  No operation of this module tells such theorems apart
      except by physical identity, so a writer that records each such class
      once records the same bytes however its theorems happen to be shared.
      Observes and charges no work. *)

  type t
  (** A decoded image: plain data, from which no theorem has been built.  Its
      memo of rebuilt syntax is guarded by a lock, so it may be used from any
      domain. *)

  val decode : string -> t
  (** Read an image's structure, checking that every reference is to an
      entry already read and that the bytes are exactly one image.  Builds no
      kernel value; fails on malformed input. *)

  val size : t -> int
  (** The number of theorems recorded. *)

  val types : t -> int
  (** The number of type roots recorded. *)

  val terms : t -> int
  (** The number of term roots recorded. *)

  val declarations : t -> int
  (** The number of declarations recorded. *)

  type authority
  (** The right to make theorems and declarations from an image's bytes. *)

  val claim : unit -> authority
  (** The authority, once per process: every later claim raises [Failure], a
      defect rather than a refusal, so a holder that claims it while
      initialising shuts every other caller out, and one that finds it
      claimed fails loudly. *)

  val declare : authority -> signature -> t -> signature
  (** Make the recorded declarations in [signature], in order: a constant
      recorded with the predicate [λc. c = r], for a closed [r], and only
      axioms as uses by {!new_basic_definition} from [c = r], admitting
      nothing, as it was made, so that it has the certificate it had; that
      certificate must then hold exactly the recorded uses beyond [r].  Any
      other constant is made by {!new_specification} from the unique
      existence of its recorded predicate at its recorded support, which is
      admitted as the image's other theorems are, keeping in the constant's
      certificate every axiom that unique existence depended on, and a
      comprehension type by {!new_basic_type_definition}.  Each declaration
      made must have its
      recorded fingerprint, so it means exactly what it meant; the
      declarations a recorded predicate mentions must have theirs, as for
      {!theorem}.  Fails, declaring nothing, if one does not. *)

  val stages : authority -> signature -> t -> signature array
  (** The signatures {!declare} passes through: [signature], then the one
      after each recorded declaration in turn, the last {!declare}'s
      result.  A theory recorded with another checked partway through it,
      such as the theory a proof method was defined in, takes that one's
      signature from its stage. *)

  val type_ : signature -> t -> int -> simple_type
  (** Rebuild a type root in [signature], whose declaration of every type
      constructor it mentions must have the recorded fingerprint.  A type
      carries no authority; fails as {!theorem} does. *)

  val term : signature -> t -> int -> term
  (** Rebuild a term root in [signature], checking the fingerprint of every
      declaration it mentions, as {!type_} does.  A term carries no
      authority, and building one admits no theorem. *)

  val theorem : authority -> signature -> t -> int -> thm
  (** [theorem authority signature image index] admits the theorem at [index] into
      [signature], after the checks described above.  Fails if any check
      fails, if images are disabled, or if a name it records is not declared
      in [signature]. *)

  val admitted : unit -> int
  (** How many times this process has used the authority to make a theorem
      without a derivation: each theorem admitted by {!theorem}, and each
      recorded unique existence {!stages} admits to declare a constant that
      is not a basic definition. *)

  val disable : unit -> unit
  (** Refuse every later {!theorem}, {!stages}, {!declare}, {!type_} and
      {!term} in this process. Irreversible. *)

  val disabled : unit -> bool
end
