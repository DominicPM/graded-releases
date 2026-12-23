open Kernel

type source =
  | Datatype of Datatype_registry.t
  | View of Codata_view.t  (** The constructor view of a codata type, analysed through its observation. *)

type interface = {
  source : source;  (** What the constructors construct. *)
  constructors : term list;  (** The constructors at the scrutinee's type, in the case analysis's order. *)
  operator : string option;  (** The case analysis's constant, if one is in scope. *)
  exhaustion : thm;  (** That every value is one of the constructors, [⊢ ∀d. ∨_c ∃args. d = c args]. *)
}
(** How a value is taken apart: a datatype's constructors, or a codata
    type's view constructors, which match the same way. *)

type tree = Leaf of int  (** The leaf's index in {!t.leaves}. *) | Split of split | Test of split

and split = { scrutinee : term; interface : interface; branches : branch list }
(** A split of a variable, with one branch per constructor. *)

and branch = { constructor : term; fields : term list; subtree : tree }
(** A constructor and the fresh variables for its fields. *)

type leaf = {
  equation : int;
  arguments : term list;
  body : term;
  path : (term * var) list;
  guards : term list;
  variables : term list;
  presented : (term * var) list;
}
(** A completed equation: the source equation it instantiates, counting from zero; every argument, over the
    leaf's variables; its right side; the path's splits [(C ys, s)], outermost first; the leaf's variables in
    order of occurrence; and their readable names, as [(readable, variable)] pairs, for every variable but the
    fixed ones. The right side still applies the function's variable. *)

type literal = { condition : term; value : term; literal : term }
(** A test that matches a literal pattern: its condition [test value literal], the scrutinee of its
    {!Test} node, with the value tested and the closed literal. Code generation reads a chain of these on one
    value as a native match on literals. *)

type t = {
  function_ : term;
  prefix : term list;
  columns : term list;
  names : string list;
  result : simple_type;
  tree : tree;
  leaves : leaf array;
  literals : literal list;
}
(** A compiled definition: the function's variable, its fixed leading arguments, the variables for all its
    arguments, the names the equations give those, the result type, the tree and its leaves, and the tests
    of its literal patterns, in the order the tree makes them, each once. *)

val literal_test : t -> term -> literal option
(** The literal pattern a {!Test} node's scrutinee tests, if it is one. *)

val internal : string -> bool
(** Whether a binder name is internal, such as a wildcard's: it names nothing
    the source wrote. *)

val presented_names :
  Syntax_context.t -> avoid:term list -> fixed:term list -> path:(term * var) list -> bindings:(term * var) list ->
  term list -> (term * var) list
(** [presented_names syntax ~avoid ~fixed ~path ~bindings variables]: the
    readable names of a leaf's [variables], as {!leaf.presented} gives them,
    for every variable but the [fixed] ones, named apart from [avoid] and
    from each other. [bindings] pairs each value the leaf's clause binds, a
    column or field before the leaf's [path] is applied, with the pattern
    variable bound to it. A variable the clause names keeps that name, and
    one standing for a wildcard is named after its field, primed apart. A
    variable that completion introduced, a field of a variable the clause
    names or of a wildcard, which the clause does not see, is named after
    the field its datatype declares, or else after the field's name at the
    split. That name is kept unless another variable of the leaf has it,
    and is otherwise numbered with the first free subscript after its stem,
    as [t₃] beside [t₁] and [t₂]: the names the clause gives the leaf's
    variables are reserved for them, so none of them is primed. *)

val case_operator : Syntax_context.t -> string -> (string * string list) option
(** The case analysis in scope over the constructors of the datatype that
    has the constructor of the given canonical name: the canonical name of
    its combinator and the constructors in the order the combinator takes
    their functions. It is the datatype's derived eliminator, unless a
    theory declares another case analysis over the same constructors. *)

val interface_syntax : Syntax_context.t -> simple_type -> string -> interface
(** The interface at a type of the datatype or view that has the
    constructor of the given canonical name. *)

val datatype : interface -> Datatype_registry.t
(** The datatype an interface analyses, for structural recursion over it;
    a view is refused with {!Refusal.Refused}, since codata has no structural
    recursion. *)

val arity : interface -> term -> int
(** The number of fields of one of the interface's constructors. *)

(** The facts a case analysis rests on: its constructors' distinctness and
    injectivity, and its exhaustion. *)
type case_facts = {
  rules : thm list;
      (** At the scrutinee's type, the injectivity rules and the exhaustion,
          with the distinctness rules of a datatype or view that states them. *)
  distinctness : Constructor_distinctness.t option;
      (** The basis of a datatype that derives its distinctness from an
          index, an enumeration or an indexed datatype. Its rules are not
          among [rules]: each is proved from the basis, at any instance of
          the type, only when an equation of two constructions needs it. *)
}

val case_facts : interface -> simple_type -> case_facts
(** The facts a case analysis over the interface rests on, at the
    scrutinee's type. A datatype's distinctness derived from an index is
    left as its basis, so no rule of it is proved here. *)

val fixed_parameters : package:string -> count:int -> Definition_spec.t -> term list
(** The fixed parameters of a definition, its first [count] arguments: the
    same variables in every equation, which every recursive call passes on
    unchanged. Pattern matching and structural and well-founded recursion
    share this rule; a breach is refused with {!Refusal.Refused}, naming the
    equation, worded for [package]. *)

val compile_match :
  Syntax_context.t ->
  ?control:Search_control.t ->
  ?fixed:term list ->
  ?cancelled:(unit -> bool) ->
  ?case_expression:bool ->
  prefix:int ->
  ?root:int ->
  Match_spec.t ->
  t
(** The decision tree of a validated presentation whose first [prefix]
    arguments are fixed parameters. A presentation that is invalid, does not
    cover every case or has an unreachable clause is refused with
    {!Refusal.Refused}; a [prefix] beyond the arity is [Invalid_argument]. *)

val term_of_syntax : Syntax_context.t -> simple_type -> (int -> term) -> tree -> term
(** The tree as nested case analyses with the given leaf terms; a split
    whose datatype has no case analysis is refused with {!Refusal.Refused}. *)

val map_tree : (term -> term) -> tree -> tree
val map_tests : (term * var) list -> ((term * var) list -> term -> term) -> tree -> tree
