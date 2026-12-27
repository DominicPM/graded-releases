(** The finite evaluation model that runs selected recursive definitions.

    A backend executes a selected recursive definition by writing its body as
    one step of a source computation datatype and proving, from the model's
    laws, that every finite evaluation of that step agrees with the selected
    equations. A package records the computation datatype, its three
    basic constructors in declaration order, an optional fourth sequential
    constructor, the list datatype its many-call
    constructor holds, the evaluation relation and one law fact for each role.
    The types of all of these are checked against the shapes below, so a name
    only locates a declaration. A law need only be a closed theorem within the
    requested grade that mentions what its role describes: every use of it is
    a kernel-checked proof, which fails on a statement of any other meaning. Registration selects no target and
    grants no native authority.

    A recursion through a function-space field has a second kind of model,
    {!branching}, whose steps call the function at a whole family of inputs.
    It is a separate provider, so the two kinds never compete. *)

type role = Native_recursion_spec.role =
  | Return | Recur | Calls | Results_nil | Results_cons | Settle | Branch | Bind
(** The declaration's vocabulary, which {!Native_recursion_spec} describes. *)

type law = private {
  role : role;
  fact : Ident.t;
  theorem : Kernel.thm;  (** The closed law statement. *)
  origin : Source.range option;
}

type entry = private {
  name : Ident.t;
  computation : string;  (** The computation type constructor, of two parameters. *)
  return_ : string;  (** [Return : β → computation α β]. *)
  recur : string;  (** [Recur : α → (β → β) → computation α β]. *)
  calls : string;  (** [Calls : α → list α → (β → list β → β) → computation α β]. *)
  bind : string option;
      (** Optional [Bind : α → (β → computation α β) → computation α β].
          Models restricted to independent calls need not supply this capability. *)
  list : string;  (** The list type constructor that [calls] holds. *)
  nil : string;  (** [Nil : list α]. *)
  cons : string;  (** [Cons : α → list α → list α]. *)
  relation : string;
      (** [evaluates : (α → computation α β) → computation α β → β → prop]. *)
  laws : law list;  (** In role order, each role exactly once. *)
  origin : Source.range option;
}

(** The model of a recursion through a function-space field, such as a fold
    over a tree with a child at every branch index: a step settles on a value
    or calls the function at every member of a family of inputs indexed by
    a third type. *)
type branching = private {
  name : Ident.t;
  computation : string;  (** The computation type constructor, of three parameters. *)
  settle : string;  (** [Settle : β → branching α β ρ]. *)
  branch : string;  (** [Branch : (ρ → α) → ((ρ → β) → β) → branching α β ρ]. *)
  relation : string;
      (** [branch_evaluates : (α → branching α β ρ) → branching α β ρ → β → prop]. *)
  laws : law list;  (** The [settle] and then the [branch] law. *)
  origin : Source.range option;
}

val role_keyword : role -> string
(** The declaration keyword of a role, as {!Native_recursion_spec} spells it. *)

val make : ?control:Search_control.t -> ?bind:string -> Kernel.signature -> name:Ident.t -> computation:string ->
  constructors:string * string * string -> list:string -> list_constructors:string * string ->
  relation:string -> laws:(role * Ident.t * Kernel.thm * Source.range option) list ->
  origin:Source.range option -> entry
(** Check the constant types against the shapes above, at two distinct type
    variables, and the laws: one closed theorem per role, in role order. Each
    evaluation law mentions the relation and its own constructor, and each
    results law its own list constructor. Invalid packages raise
    {!Refusal.Refused}. *)

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> entry -> unit
(** Recheck an entry as {!make} does; [admit] also bounds every law's grade
    and every constant's support by the request. An invalid entry raises
    {!Refusal.Refused}. *)

val find : entry -> role -> law
(** The law of a role the entry has: return, recur, calls, the two results
    roles, and bind when it has a [Bind] constructor. Asking for any other
    role breaks the caller's precondition and raises [Invalid_argument]. *)

val pack : entry -> Target_mapping_package.t
val project : Target_mapping_package.t -> entry option
(** One nominal provider in the general catalogue. *)

val make_branching : ?control:Search_control.t -> Kernel.signature -> name:Ident.t -> computation:string ->
  constructors:string * string -> relation:string -> laws:(role * Ident.t * Kernel.thm * Source.range option) list ->
  origin:Source.range option -> branching
(** Check a branching model as {!make} checks a finite one: the constant types
    against the shapes of {!branching} at three distinct type variables, and
    one closed law for each of [settle] and [branch], in that order, each
    mentioning the relation and its own constructor. *)

val validate_branching : ?control:Search_control.t -> Kernel.signature -> branching -> unit
val admit_branching : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> branching -> unit
(** Recheck a branching model as {!validate} and {!admit} recheck an entry. *)

val find_branching : branching -> role -> law
(** The [settle] or [branch] law of a branching model. Any other role
    raises [Invalid_argument]. *)

val pack_branching : branching -> Target_mapping_package.t
val project_branching : Target_mapping_package.t -> branching option
(** A second nominal provider, so that a finite and a branching model are
    told apart by their kind. *)
