(** What the Rust and OCaml backends share around and within lowering: the
    checks that admit a native input, the attribution of a refusal to the item
    being lowered, and the questions both ask of a source type. A backend
    receives a {!t} from {!run} and passes it explicitly. *)

exception Refused of Problem.t list
(** Lowering cannot go on. {!run} turns this into its [Error] and reports the
    problems against the active item. *)

val refuse : Problem.code -> string -> 'a
(** [refuse code message] raises {!Refused} with one unlocated problem. *)

val required : ('a, Problem.t list) result -> 'a
(** The value of a successful check; {!Refused} with its problems otherwise. *)

type t
(** One lowering of one admitted input. *)

val control : t -> Graded.Search_control.t
val input : t -> Functional_native.input
val mapping_context : t -> Mapping_entry.context
val natural_view : t -> Mapping_natural.view option
val natural : t -> Natural_model.t option
(** The selected natural model, if the selected view has one. *)

val carrier : t -> Graded.Kernel.simple_type -> Graded.Kernel.simple_type option
(** A comprehension instance without a selected view is presented as its
    carrier; see {!Functional_ir.carriers}. *)

val run :
  ?control:Graded.Search_control.t ->
  on_event:(Functional_native.event -> unit) ->
  support:Mapping_consumption.support ->
  Functional_native.input ->
  (t -> 'program) ->
  ('program, Problem.t list) result
(** Admit the input and lower it. The execution receipts, mapping capabilities,
    operations and mappings are checked in that order before the backend
    runs. *)

val begin_item : t -> Graded.Kernel.term -> unit
(** Report that a definition starts lowering and make it the active item. *)

val complete : t -> Graded.Kernel.term -> unit
(** Report that a definition has lowered and clear the active item. *)

val blaming : t -> Graded.Kernel.term -> (unit -> 'a) -> 'a
(** Attribute a refusal during the work to this constant, so that only the roots
    using it are refused. *)

val within : t -> Datatype_layout.group -> (unit -> 'a) -> 'a
(** {!blaming} a datatype's first constructor, if it has one. *)

val independently : t -> (Functional_program.definition -> 'a) -> Functional_program.definition -> 'a option
(** [independently context lower definition] lowers a definition that calls
    none withheld before it. A refusal of its lowering is reported against
    the active item and recorded, and the definition is withheld, as is one
    calling a withheld definition, which is not lowered at all; so is every
    instance sharing a withheld definition's item. Lowering then goes on
    with the next definition, so that one pass finds every refusal of a
    definition independent of the others, and partial publication sets aside
    all their roots at once. *)

val refused : t -> unit
(** Raise {!Refused} with every refusal {!independently} recorded, if any:
    no program is built from a lowering that withheld a definition. *)

val mapping_support :
  backend:string ->
  language:string ->
  unsigned:(Mapping_unsigned.view -> (unit, Problem.t list) result) ->
  control:Graded.Search_control.t ->
  Mapping_entry.t ->
  (unit, Problem.t list) result
(** The capability hook of a backend named [backend], spelled [language] in
    messages. A presentation, array, natural model or codata contract must have
    been selected for this backend, [unsigned] judges an unsigned view's
    storage, and any other entry is an external one. *)

val native_natural : t -> Graded.Kernel.simple_type -> bool
(** Whether a type is presented as the selected natural model. *)

val opaque_quotient : t -> Graded.Kernel.simple_type -> bool
(** Whether a type is a quotient with a selected external representation. *)

val codata : t -> Graded.Kernel.simple_type -> Codata_external.t option
(** The external observation contract selected for a type. *)

val native_codata :
  t -> Graded.Kernel.simple_type ->
  (Functional_native.codata_binding * Graded.Kernel.simple_type list) option
(** The placed lazy type of a codata type without an external contract, with
    the arguments of this instance. *)

val codata_fields : t -> Graded.Kernel.simple_type -> Graded.Kernel.simple_type list
(** The types an instance's layer holds: each observation's indices and
    result. *)

val codata_boundary : t -> Graded.Kernel.simple_type -> bool
(** Whether a type may cross an external observer's boundary: ground and first
    order, with no external representation but a selected codata carrier. *)

val datatype_layout : t -> Datatype_layout.t
(** The layout of the program's datatypes, built once, on first use. *)

type runtime
(** What the program's runtime order reaches. *)

val runtime : t -> runtime
val runtime_order : runtime -> Functional_program.definition list

val runtime_operation : runtime -> Graded.Kernel.term -> bool
(** Whether a mapped operation is reached at run time. *)

val runtime_group : runtime -> Datatype_layout.group -> bool
(** Whether any instance of a layout group is used at run time. *)

val unsigned_body_admissible :
  control:Graded.Search_control.t ->
  viewed_type:(Graded.Kernel.simple_type -> bool) ->
  mentions_unsigned:(Graded.Kernel.simple_type -> bool) ->
  unsigned_function:(Graded.Kernel.term -> bool) ->
  protected:(Graded.Kernel.term -> bool) ->
  arity:(Graded.Kernel.term -> int) ->
  formals:int list ->
  Functional_ir.expression ->
  bool
(** Whether a body stays within what a function over unsigned views may do: a
    viewed value is a formal, an addition, a decode, a call of another admitted
    function, or a branch or let of those, and no other subexpression mentions
    a view. [formals] are the bound identifiers of the viewed parameters. *)

val constructor_linker :
  Doc_ir.linker ->
  (string * string) list ->
  Doc_ir.linker
(** A documentation linker in which a reference to a source constructor names
    its target spelling, such as [None] for the absent value of a native
    option. *)

val check_natural_result : t -> Natural_operation.kind -> Graded.Kernel.simple_type -> unit
(** Refuses a natural operation of the given source type whose result
    layout the selected model cannot return: a comparison needs the native
    Boolean whose truth is the model's, and division the native tuple. *)
