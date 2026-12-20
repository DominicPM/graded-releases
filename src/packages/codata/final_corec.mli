(** Corecursors for the internal container-tree carrier. *)
type t = private {
  state_type : Kernel.simple_type;
  constant : Kernel.term;
  representation : Kernel.thm;
  computation : Kernel.thm;
}
val define : Environment.t -> name:Ident.t -> Final_tree.t -> Container.t -> t

val inhabited : Syntax_context.t -> parameters:Kernel.simple_type list ->
  unit:Kernel.term -> unit_unique:Kernel.thm -> Final_tree.t -> Container.t -> t -> Kernel.thm
(** Conditional inhabitance follows from inhabitance of the layer's shapes,
    which {!Inhabitance.prove} gives: for a layer whose shapes a datatype's
    constructors build, on condition of the fields of its chosen
    constructor when the search finds none. Recursive positions need no
    inhabitant, since every position holds the unit state.
    No default recursive element is postulated. *)
