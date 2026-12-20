(** Structural dependencies between actual datatype instances. This analysis
    grants no representation or execution authority. *)
type t

val build : ?control:Graded.Search_control.t ->
  (Graded.Kernel.simple_type * Graded.Kernel.simple_type list) list -> t
(** Unknown field types remain external leaves. Traversals are iterative;
    repeated fields and shared subgraphs are analysed once. *)

val same_component : t -> parent:Graded.Kernel.simple_type -> field:Graded.Kernel.simple_type -> bool
(** Whether both vertices share a strongly connected component. Applied to
    actual field dependencies, this detects which fields require indirection. *)

val closed_acyclic : t -> Graded.Kernel.simple_type -> bool
(** Every reachable field is another graph vertex and no cycle is reachable.
    For the owning Rust representation this permits unconditional [Copy]. *)

val dependency_order : t -> Graded.Kernel.simple_type list list
(** Strongly connected groups in dependency-first order. Every supplied vertex
    occurs once; members of each group retain their input order. Unknown leaves
    remain external and do not introduce declarations. *)
