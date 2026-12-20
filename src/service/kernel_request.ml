(** Structured requests accepted by the kernel service. References are claims
    made by an untrusted client; only the service resolves them to objects. *)
type reference = { session : int; slot : int }

type argument = Existing of reference | Result of { step : int; item : int }

type logical_constant =
  | Equality | Truth | Falsity | Conjunction | Disjunction | Implication
  | Negation | Universal | Existential | Unique_existential

type constant_name = Logical of logical_constant | Named of Ident.t

type type_expression =
  | Type_variable of string
  | Type_application of Ident.t * argument list

type term_expression =
  | Variable of string * argument
  | Constant_instance of constant_name * (argument * argument) list
  | Application of argument * argument
  | Abstraction of argument * argument
  | Substitute_types of (argument * argument) list * argument
  | Substitute_terms of (argument * argument) list * argument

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

type operation =
  | Make_type of type_expression
  | Make_term of term_expression
  | Infer of rule
  | Fact of Ident.t
  | Axiom_fact of Ident.t
  | Definition_fact of constant_name
  | Comprehension_facts of Ident.t

let constant_name = function
  | Named name -> Ident.to_string name
  | Logical Equality -> "="
  | Logical Truth -> "T"
  | Logical Falsity -> "F"
  | Logical Conjunction -> "/\\"
  | Logical Disjunction -> "\\/"
  | Logical Implication -> "==>"
  | Logical Negation -> "~"
  | Logical Universal -> "!"
  | Logical Existential -> "?"
  | Logical Unique_existential -> "?!"
