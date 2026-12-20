(** Structured requests accepted by the kernel service. References are claims
    made by an untrusted client; only the service resolves them to objects. *)

(** An object the service holds for a client: the session of the extension
    it was made for, and its slot there.  A reference from another session
    is refused. *)
type reference = { session : int; slot : int }

(** An argument of an operation in a batch: an object made earlier, or the
    [item]th result of the batch's [step]th operation, which must precede
    the operation using it. *)
type argument = Existing of reference | Result of { step : int; item : int }

(** The logical constants, named without their kernel spellings. *)
type logical_constant =
  | Equality | Truth | Falsity | Conjunction | Disjunction | Implication
  | Negation | Universal | Existential | Unique_existential

(** A constant: a logical one, or a declared one by its qualified name. *)
type constant_name = Logical of logical_constant | Named of Ident.t

(** A type to construct: a type variable, or a declared type constructor
    applied to types. *)
type type_expression =
  | Type_variable of string
  | Type_application of Ident.t * argument list

(** A term to construct: a variable of a type, a constant at an instance of
    its type variables, an application, an abstraction of a variable, or a
    term with types or variables substituted. *)
type term_expression =
  | Variable of string * argument
  | Constant_instance of constant_name * (argument * argument) list
  | Application of argument * argument
  | Abstraction of argument * argument
  | Substitute_types of (argument * argument) list * argument
  | Substitute_terms of (argument * argument) list * argument

(** A primitive rule of the kernel and its arguments: [reflexivity],
    [transitivity], [application_congruence], [abstraction_congruence], [beta],
    [assume], [equality_modus_ponens], [deduction_antisymmetry],
    [instantiate_type_variables], [instantiate_variables] and [lift], in
    that order.  A list of arguments before the rest is
    the context of the result. *)
type rule =
  | Reflexivity of argument list * argument
  | Transitivity of argument * argument
  | Combination of argument * argument
  | Abstract of argument * argument
  | Beta of argument list * argument
  | Assume of argument list * argument
  | Equality_elimination of argument * argument
  | Deduction_antisymmetry of argument * argument
  | Instantiate_types of (argument * argument) list * argument
  | Instantiate_terms of argument list * (argument * argument) list * argument
  | Lift of World.t * argument

(** Operations construct syntax, apply primitive rules and look up facts of
    the current theory. None declares a type, constant or definition:
    logical declarations come only from checked source commands.  [Fact]
    gives a fact's theorems, [Axiom_fact] a foundational schema, [Definition_fact] a
    constant's definition and [Comprehension_facts] the injectivity and range
    theorems of a type defined by comprehension. *)
type operation =
  | Make_type of type_expression
  | Make_term of term_expression
  | Infer of rule
  | Fact of Ident.t
  | Axiom_fact of Ident.t
  | Definition_fact of constant_name
  | Comprehension_facts of Ident.t

val constant_name : constant_name -> string
(** Canonical kernel spelling, after decoding the structured constant name. *)
