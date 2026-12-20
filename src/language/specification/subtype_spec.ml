[@@@warning "+4"]

(** Syntax front ends retain their explicit parameter order in this record. *)
type t = {
  name : Ident.t;
  representation : Ident.t;
  parameters : string list;
  predicate : Kernel.term;
}

let of_predicate ~name ~representation predicate =
  let parameters = Kernel.term_type_variables predicate |> List.sort Kernel.type_compare |> List.map Syntax.destruct_type_variable in
  {name; representation; parameters; predicate}
