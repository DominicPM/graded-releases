(** Open backend boundary for general functional native candidates.
    Layouts address actual source type instances and constructor symbols. *)
type datatype_field = {name : string; visibility : Layout.visibility; projection : Source_normalisation.receipt option}
(** Optional projection receipts are revalidated against the exact constructor
    slot before transporting documentation from a source field selector. *)

type datatype_representation = Variant | Record of datatype_field list | Tuple
  | Native_boolean of {false_constructor : Graded.Kernel.term; true_constructor : Graded.Kernel.term}
  | Native_option of {none_constructor : Graded.Kernel.term; some_constructor : Graded.Kernel.term}
  | Native_list of {nil_constructor : Graded.Kernel.term; cons_constructor : Graded.Kernel.term}
  | Native_array of {constructor : Graded.Kernel.term}
(** These lawful layouts reorganize actual admitted constructors and fields.
    They grant no external operation contract or source proof authority.
    [Native_option] presents a nullary and a unary constructor as the target's
    own optional type, its absent and present values. [Native_list] presents
    an empty constructor and an element-plus-recursive-tail constructor as
    the target's ordered list representation. [Native_array] presents a
    single constructor wrapping a list as the target's growable array, the
    constructor converting from that list and a match on it back to it. *)
type codata_binding = {
  source : Graded.Kernel.simple_type;  (** The codata declaration at its declared parameters. *)
  destination : Layout.destination;  (** The lazy codata type, shared by every instance. *)
  layer : Layout.destination;
      (** The type of one forced layer: a value for each observation, an
          indexed observation as a function of its indices. *)
  fields : string list;  (** The layer's field for each observation, in declared order. *)
  cell : Layout.destination option;
      (** The target's own name for the shared lazy cell holding a layer,
          when the backend names that cell ({!Generator.S.named_codata_cells}). *)
  documentation : Doc_ir.t option;
}
(** The native presentation of a codata type the codata package registered
    and no external observation contract maps: a lazily computed layer of
    its observations. Observing forces one layer and reads one field; the
    package's coinduction principle makes the layer's fields determine the
    value. Laziness and sharing are target properties, not theorems. *)

type datatype_binding = {
  source : Graded.Kernel.simple_type;
  scheme : Graded.Kernel.simple_type option;
      (** [Some] requests the original admitted declaration shared across
          instances. [None] requests a separate instance representation. *)
  destination : Layout.destination;
  representation : datatype_representation option;
      (** [None] is the implicit backend default. [Some Variant] is an explicit
          request, including an explicit datatype table without a [form]. *)
  layout_source : Graded.Source.range option;
      (** Original configuration location for layout diagnostics. *)
  constructors : (Graded.Kernel.term * string) list;
  constructor_documentation : (Graded.Kernel.term * Doc_ir.t) list;
  documentation : Doc_ir.t option;
}
type parameter_binding = {
  constant : Graded.Kernel.term;
  names : string list;
  source : Graded.Source.range option;
}
type input = {
  source : Functional_program.t;
  values : Layout.binding list;
  datatypes : datatype_binding list;
  codata : codata_binding list;
  parameters : parameter_binding list;
  mappings : Mapping.t;
}

val operations_valid : ?control:Graded.Search_control.t -> input -> (unit, Problem.t list) result
(** External operations must name exact recovered typed definitions and expose
    first-order argument/result types. Unused and mismatched instances fail.
    The native input must retain the exact mapping entries used by its checked
    source program; replacing even a structurally similar package is refused.
    This validates mapping selection, without granting any proof authority.
    Representation and native path policies remain backend-owned. *)

val parameter_bindings : ?control:Graded.Search_control.t -> ?separate_type_namespace:bool -> policy:Layout.policy ->
  input -> ((Graded.Kernel.term * (int * string) list) list, Problem.t list) result
(** Validate exact parameter names against recovered binder identities, including
    leading source lambdas. Names must be distinct valid target identifiers and
    cannot shadow placed global values. Type names also reserve parameter names
    unless [separate_type_namespace] is enabled. Unknown or repeated declarations fail.
    Explicit names are never repaired or silently renamed. *)

type state = Lowering | Lowered | Failed | Blocked | Serialized
type cause = Generation_failure
(** A reference to the complete diagnostics of the enclosing generation. *)
type event = {constant : Graded.Kernel.term; state : state; problems : Problem.t list; cause : cause option}
val event_json : event -> Graded_wire.Json.t
val documentation_valid : datatype_binding -> (unit, Problem.t list) result

val field_documentation : ?control:Graded.Search_control.t -> input -> datatype_binding -> datatype_field -> Doc_ir.t option
(** Look up the actual selected projection's doc-comment in retained checked
    contexts. Layout validation must establish its exact slot correspondence.
    A comment the field inherits from its datatype's own source block is
    rendered on the datatype alone, so the field then has none. *)

val definition_documentation : Doc_ir.t option list -> Functional_program.definition -> Doc_ir.t option
(** A definition's own doc-comment. A projection that inherits its comment
    from the source block of one of the given datatype comments has none, as
    that comment already renders on the datatype. *)

val constructor_documents : datatype_binding -> (Graded.Kernel.term * Doc_ir.t) list
(** Keep constructor-specific comments. Documentation inherited from the exact
    same source block as the datatype is rendered on the datatype once.
    Explicit identical text at another source location is preserved. *)
