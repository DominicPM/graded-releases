[@@@warning "+4"]

(** Unique specification cannot be replaced by mere existence in this logic. *)
type t = { name : Ident.t; context : Ident.t list; predicate : Kernel.term }

let goal registry spec =
  let variable, body = Syntax.destruct_abstraction spec.predicate in
  if not (Kernel.type_equal (Kernel.type_of body) Kernel.prop_type) then Refusal.refuse "specification: expected a predicate";
  if not (List.is_empty (Kernel.free_variables spec.predicate)) then Refusal.refuse "specification: the predicate must be closed";
  let rec check_context classes ty = match classes with
    | [] -> ()
    | class_ :: rest ->
        let registered = match Class_registry.find registry class_ with
          | Some registered -> registered
          | None -> Refusal.refuse ("specification: unknown class " ^ Ident.to_string class_) in
        (match Syntax.as_function_type ty with
         | Some (domain, codomain) when Class_registry.is_dictionary registered domain -> check_context rest codomain
         | _ ->
             Refusal.refuse "specification: class context does not match the leading dictionary types") in
  check_context spec.context (Kernel.type_of variable);
  let parameters = Kernel.type_variables (Kernel.type_of variable) in
  if not (List.for_all (fun variable -> Syntax.type_member variable parameters) (Kernel.term_type_variables spec.predicate)) then
    Refusal.refuse "specification: predicate type variables must occur in the constant's type";
  Syntax.make_unique_exists (variable, body)
