(** Constructive closure of certified containers under fixed-domain functions. *)
val make : tuple:(module Tuple.S) -> Kernel.signature ->
  domain:Kernel.simple_type -> Container.t -> Container.t

val related_equation : tuple:(module Tuple.S) -> ?target:Kernel.simple_type -> domain:Kernel.simple_type ->
  Container.t -> Kernel.thm
(** [⊢ ∀R left right. related R left right = (∀index. related_inner R
    (left index) (right index))]: lifting a relation through a fixed-domain
    function is pointwise lifting, including when the index type is empty.
    The relation is to [target], by default the live parameter. *)

val member_equation : tuple:(module Tuple.S) -> domain:Kernel.simple_type -> Container.t -> Kernel.thm
(** [⊢ ∀y value. member y value = ∃index. member_inner y (value index)]: a
    function stores exactly what its values store, with membership stated
    by {!Container.member} at both containers. *)
