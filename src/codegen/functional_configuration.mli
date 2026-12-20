(** Resolve explicit functional layouts against actual recovered type instances
    and declarations. Bare constant selectors apply to every recovered instance;
    typed selectors require exact kernel term identity. Overlapping rules fail
    through the ordinary layout allocator. Defaults come from the selected
    backend. Without an explicit form, a type keeps the presentation selected
    for it in the source program's mappings ({!Mapping_presentation}), as the
    target's own Boolean, option or tuple; explicit forms win. The
    constant-name policy applies only to zero-argument values of a presented
    Boolean type without an explicit form or name. A declared structure
    defaults to a record named by its selectors when every slot has exactly
    one checked projection receipt and the names are valid, distinct and
    unreserved target identifiers. Otherwise it keeps the variant default.
    With [polymorphic_datatypes], a declaration is shared across its
    instances unless a layout selects an instance. A declaration internal
    to a package's construction, such as a corecursive definition's
    resumption datatype, that the program uses at a single instance with an
    argument that is a compound type over type variables, is declared at
    that instance instead. Every other declaration is a public interface
    and keeps its declared parameters, whichever roots are exported.
    Presentations are revalidated in the source program's current world, and
    nothing is recognised by name.
    Selector and layout-setting source ranges remain distinct. The native input
    retains the source program's exact previously resolved mapping selection;
    this layout pass does not resolve or merge mappings.
    Unless [scoped_constructors] says that the target scopes each constructor
    by its type, two variant declarations placed together whose constructors
    share a name are each placed instead in the module named after their
    source namespace, when no explicit module placement is configured. With
    [named_codata_cells], each codata type is also allocated a name for the
    target's shared lazy cell of its layer. *)
val resolve : ?control:Graded.Search_control.t -> ?contexts:Graded.Theory.t list -> ?polymorphic_datatypes:bool ->
  ?separate_type_namespace:bool -> ?scoped_constructors:bool -> ?named_codata_cells:bool ->
  policy:Layout.policy -> default_file:string ->
  datatype_name:(string list -> string) -> constructor_name:(Graded.Kernel.term -> string) ->
  Graded.Theory.t -> Profile.target -> Functional_program.t ->
  (Functional_native.input, Problem.t list) result
