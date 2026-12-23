(** Derived syntax: constructors and destructors for types, the
    connectives, the quantifiers and the natural numbers.  Nothing here is
    trusted; every term is built by the kernel's checked constructors. *)

open Kernel

(** {1 Inspecting terms, types and grades}

    These read the kernel's private representations and need nothing from
    the trusted base beyond them. *)

(** The constructor and arguments of a type application. *)
val destruct_type : simple_type -> string * simple_type list

(** The name of a type variable. *)
val destruct_type_variable : simple_type -> string

(** Whether a type is an application of a constructor. *)
val is_type_application : simple_type -> bool

(** Whether a term is a constant. *)
val is_constant : term -> bool

(** Whether a term is an abstraction. *)
val is_abstraction : term -> bool

(** Whether a term is an application. *)
val is_application : term -> bool

(** The name and type of a variable. *)
val destruct_variable : term -> string * simple_type

(** The name and type instance of a constant. *)
val destruct_constant : term -> string * simple_type

(** The function and argument of an application. *)
val destruct_application : term -> term * term

(** The binder and body of an abstraction. *)
val destruct_abstraction : term -> term * term

(** The function part of an application. *)
val operator : term -> term

(** The argument of an application. *)
val operand : term -> term

(** {1 Types} *)

(** The identity of the function type constructor, which every signature
    shares. *)
val function_symbol : type_constructor symbol

(** The function type [ty1 -> ty2]. *)
val make_function_type : simple_type * simple_type -> simple_type

(** The domain and codomain of a function type. *)
val destruct_function_type : simple_type -> simple_type * simple_type

(** The type [nat] of the reference natural numbers. *)
val nat_type : simple_type

(** One-way matching: [type_match pat ty sofar] extends the
    [(replacement, variable)] list [sofar] so that it takes [pat] to [ty];
    fails if there is no such instantiation. *)
val type_match : simple_type -> simple_type -> (simple_type * type_variable) list -> (simple_type * type_variable) list

(** {1 Terms} *)

val at_type : term -> simple_type -> term
(** Instantiate a certified term at an instance of its type. This operation
    uses its declaration identities directly, without resolving names again. *)

(** [make_applications (f, [x1; ...; xn])] is [f x1 ... xn]. *)
val make_applications : term * term list -> term

(** [make_abstractions ([x1; ...; xn], b)] is [λx1 ... xn. b]. *)
val make_abstractions : term list * term -> term

(** The head and arguments of an iterated application. *)
val strip_applications : term -> term * term list

(** The bound variable of an abstraction. *)
val bound_variable : term -> term

(** The body of an abstraction. *)
val body : term -> term

(** {1 Comparison} *)


(** A total order on theorems by their logical content: conclusion,
    hypotheses and context up to alpha-equivalence, then grade.  Two
    theorems it calls equal say the same thing at the same grade. *)
val compare_thm : thm -> thm -> int

(** {1 Equality and the connectives} *)

(** The equation [l = r]. *)
val make_equation : term * term -> term

(** Whether a term is an equation. *)
val is_equation : term -> bool

(** The two sides of an equation. *)
val destruct_equation : term -> term * term

(** The left side of an equation. *)
val left_side : term -> term

(** The right side of an equation. *)
val right_side : term -> term

(** The proposition [⊤]. *)
val truth_term : term

(** The proposition [⊥]. *)
val falsity_term : term

(** Apply a certified binary operator to two terms. *)
val make_binary : term -> term * term -> term

(** Conjunction. *)
val make_conjunction : term * term -> term

(** Implication. *)
val make_implication : term * term -> term

(** Disjunction. *)
val make_disjunction : term * term -> term

(** Bi-implication, which is equality at [prop]. *)
val make_iff : term * term -> term

(** The conjuncts of a conjunction. *)
val destruct_conjunction : term -> term * term

(** The antecedent and consequent of an implication. *)
val destruct_implication : term -> term * term

(** The disjuncts of a disjunction. *)
val destruct_disjunction : term -> term * term

(** The sides of an equation, or [None] for any other term. *)
val as_equation : term -> (term * term) option

(** The conjuncts of a conjunction, or [None] for any other term. *)
val as_conjunction : term -> (term * term) option

(** The antecedent and consequent of an implication, or [None] for any other
    term. *)
val as_implication : term -> (term * term) option

(** The disjuncts of a disjunction, or [None] for any other term. *)
val as_disjunction : term -> (term * term) option

(** Whether a term is a conjunction. *)
val is_conjunction : term -> bool

(** Whether a term is an implication. *)
val is_implication : term -> bool

(** Whether a term is a disjunction. *)
val is_disjunction : term -> bool

(** Negation. *)
val make_negation : term -> term

(** The body of a negation. *)
val destruct_negation : term -> term

(** The body of a negation, or [None] for any other term. *)
val as_negation : term -> term option

(** Whether a term is a negation. *)
val is_negation : term -> bool

(** The right-nested conjunction of a list; [⊤] for the empty list. *)
val make_conjunctions : term list -> term

(** The right-nested disjunction of a non-empty list. *)
val make_disjunctions : term list -> term

(** The [k] operands of a right-nested application of a binary operator,
    given its destructor: none for [k = 0], the term itself for [k = 1]. A
    negative [k] raises [Invalid_argument]. *)
val split_n : ('a -> 'a * 'a) -> int -> 'a -> 'a list

(** {1 Quantifiers} *)

(** Universal quantification. *)
val make_forall : term * term -> term

(** Existential quantification. *)
val make_exists : term * term -> term

(** Unique existence. *)
val make_unique_exists : term * term -> term

(** The variable and body of a universal quantification. *)
val destruct_forall : term -> term * term

(** The variable and body of an existential quantification. *)
val destruct_exists : term -> term * term

(** The variable and body of a unique existence. *)
val destruct_unique_exists : term -> term * term

(** The variable and body of a universal quantification, or [None] for any
    other term. *)
val as_forall : term -> (term * term) option

(** The variable and body of an existential quantification, or [None] for
    any other term. *)
val as_exists : term -> (term * term) option

(** The variable and body of a unique existential quantification, or [None]
    for any other term. *)
val as_unique_exists : term -> (term * term) option

(** Whether a term is a universal quantification. *)
val is_forall : term -> bool

(** Whether a term is an existential quantification. *)
val is_exists : term -> bool

(** Whether a term is a unique existence. *)
val is_unique_exists : term -> bool

(** Universal quantification over several variables, the first outermost. *)
val make_iterated_forall : term list * term -> term

(** Existential quantification over several variables, the first outermost. *)
val make_iterated_exists : term list * term -> term

(** The variables and body of an iterated universal quantification. *)
val strip_forall : term -> term list * term

(** The variables and body of an iterated existential quantification. *)
val strip_exists : term -> term list * term

(** {1 Connectives by identity} *)

(** The top connective of a proposition, told by the identity of its
    constant, never its name: a user constant spelled like a connective is
    [Other]. A quantifier is recognised only applied to an abstraction. *)
type connective =
  | Truth
  | Falsity
  | Conj of term * term
  | Disj of term * term
  | Imp of term * term
  | Neg of term
  | Eq of term * term  (** at any type, including [prop], where it is [⇔] *)
  | Forall of term * term  (** the bound variable and the body *)
  | Exists of term * term
  | Uexists of term * term
  | Other

(** The connective at the top of a term. *)
val connective : term -> connective

(** Whether a term applies the universal quantifier to anything, an
    abstraction or not. *)
val is_universal : term -> bool

(** Whether a term applies the existential quantifier to anything. *)
val is_existential : term -> bool

(** Whether a term applies the unique-existence quantifier to anything. *)
val is_unique_existential : term -> bool

(** Whether a symbol is one of the logic's equality, connectives or
    quantifiers. *)
val is_logical_symbol : constant symbol -> bool

(** {1 Natural numbers and contexts} *)

(** Zero of the reference natural numbers. *)
val zero_term : term

(** The successor of a natural number. *)
val make_successor : term -> term

(** Union of two variable contexts, as sets sorted by {!Kernel.term_compare}.
    A context that holds every term of the other is returned itself, and
    otherwise the result shares what tails of the inputs it can, so that
    importing a theory's context into one that extends it copies nothing. *)
val context_union : term list -> term list -> term list

(** Variables as a context: sorted by {!Kernel.term_compare}, each once, so
    that {!context_union} can merge it. *)
val variable_set : term list -> term list

(** Membership by {!Kernel.term_equal}. *)
val term_member : term -> term list -> bool

(** The free variables of [terms], each once, in the order
    {!Kernel.free_variables_of_list} gives them, with each term traversed on
    its own. One traversal of many terms records all their nodes in one
    table keyed by identity. There the separately built copies of a common
    subterm, which a large locale's facts have, fall into one bucket, and
    each lookup walks them all. So prefer this for a goal's assumptions.
    The traversals charge the active work budget as
    {!Kernel.free_variables} does. *)
val free_variables_each : term list -> term list

(** The replacement a substitution gives a variable, if it gives one; of
    several, the first, as {!Kernel.substitute} applies it. *)
val replacement : (term * var) list -> term -> term option

(** Whether a substitution gives a variable a replacement. *)
val replaces : (term * var) list -> term -> bool

(** A substitution with the types of its variables instantiated. *)
val instantiate_variables_of : (simple_type * type_variable) list -> (term * var) list -> (term * var) list

(** Membership by {!Kernel.type_equal}. *)
val type_member : simple_type -> simple_type list -> bool

(** Two types that {!type_unify} cannot make equal, as met in the pairs. *)
exception Type_clash of simple_type * simple_type

(** Most general unification: [type_unify flexible sofar pairs] extends the
    idempotent [(replacement, variable)] list [sofar], instantiating only
    the [flexible] type variables, so that the two sides of each pair are
    equal; raises {!Type_clash} if there is no such instantiation. *)
val type_unify : simple_type list -> (simple_type * type_variable) list -> (simple_type * simple_type) list -> (simple_type * type_variable) list

(** The value paired with a term, keys compared by {!Kernel.term_equal}. *)
val assoc_term : term -> (term * 'a) list -> 'a option

(** The binders of an iterated abstraction, in order, and its body. *)
val strip_abstractions : term -> term list * term

(** The operands of a right-associated conjunction, keeping grouped left
    operands intact. Useful for ordered declaration clauses. *)
val strip_conjunctions : term -> term list

(** The operands of a right-associated disjunction. *)
val strip_disjunctions : term -> term list

(** The antecedents of an iterated implication, in order, and what it
    finally concludes. *)
val strip_implications : term -> term list * term

(** [strip_n_implications n tm] splits off the first [n] antecedents of [tm];
    fails if it has fewer, and raises [Invalid_argument] for a negative [n]. *)
val strip_n_implications : int -> term -> term list * term

(** The number of variable, constant and abstraction occurrences, and, with
    [include_applications], application occurrences too. The count is capped
    at [limit + 1], or [max_int] when [limit] is [max_int]; a negative
    [limit] returns zero. Shared nodes are
    counted once and their sizes reused without losing occurrence multiplicity.
    The worklist uses constant call stack. [step], by default the active
    kernel work budget, is called for each node visit. *)
val term_size : ?step:(unit -> unit) -> ?include_applications:bool -> ?limit:int -> term -> int

(** The name of the constant heading an iterated application, or [""] if
    its head is not a constant: the key the simplifier and the reasoner file
    rules under. *)
val head_name : term -> string

(** [rename_type_variables_apart ~avoid tys] is a fresh type variable for each
    of [tys], named after it with primes added until it clashes with nothing in
    [avoid] and with no other fresh one, paired as [(fresh, original)]: a
    substitution for {!Kernel.instantiate} and
    {!Kernel.instantiate_type_variables} that renames a polymorphic statement
    apart. *)
val rename_type_variables_apart : avoid:simple_type list -> simple_type list -> (simple_type * type_variable) list

val symbol_of_constant : term -> constant symbol
(** The symbol of a term the caller's invariant makes a constant.
    @raise Internal_error.Violated on anything else. *)

(** {2 Testing a shape}

    The destructors above refuse a term of another shape with
    {!Refusal.Refused}, as every derived operation refuses what it cannot
    accept.  These answer the question directly, for code that branches on
    the answer, so that no handler has to tell a refusal from a defect. *)

val as_function_type : simple_type -> (simple_type * simple_type) option
val as_constant : term -> (string * simple_type) option

val as_type : simple_type -> (string * simple_type list) option
val as_application : term -> (term * term) option

val type_match_opt :
  simple_type -> simple_type -> (simple_type * type_variable) list -> (simple_type * type_variable) list option
(** {!type_match}, with [None] where the types do not match. *)

val instantiate_opt : (simple_type * type_variable) list -> term -> term option
(** {!Kernel.instantiate}, with [None] where the instance would combine
    conflicting declarations. *)

val substitute_opt : (term * var) list -> term -> term option
(** {!Kernel.substitute}, with [None] where a replacement does not fit or the
    result would combine conflicting declarations. *)

val declares_constant : signature -> string -> bool
(** Whether the signature declares a constant of this name. *)

val declares_type : signature -> string -> bool
(** Whether the signature declares a type constructor of this name. *)
