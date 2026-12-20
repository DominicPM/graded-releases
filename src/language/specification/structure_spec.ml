[@@@warning "+4"]

(** A structure presentation, before any logical declaration. Constructing this
    value declares nothing and proves nothing. *)
type field = { name : Ident.t; ty : Kernel.simple_type }

type t = { name : Ident.t; parameters : string list; fields : field list }

let check spec =
  if spec.fields = [] then Refusal.refuse "structure: a structure must have at least one field";
  let names = List.map (fun (field : field) -> Ident.to_string field.name) spec.fields in
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    Refusal.refuse "structure: the field names must be distinct";
  (* Each field is also bound, by its basename, as the constructor's argument
     and the update's parameter, so qualified names must differ there too. *)
  let basenames = List.map (fun (field : field) -> Ident.basename field.name) spec.fields in
  List.iteri
    (fun index basename ->
      if List.mem basename (List.filteri (fun other _ -> other < index) basenames) then
        Refusal.refuse ("structure: the fields must have distinct basenames, but " ^ basename ^ " names more than one"))
    basenames;
  if List.length (List.sort_uniq String.compare spec.parameters) <> List.length spec.parameters then
    Refusal.refuse "structure: the type parameters must be distinct";
  (* A name that is neither a parameter nor a declared type is read as a
     type variable, so a misspelt or undeclared type surfaces here. *)
  List.iter
    (fun (field : field) ->
      List.iter
        (fun variable ->
          let variable = Syntax.destruct_type_variable variable in
          if not (List.mem variable spec.parameters) then
            Refusal.refuse
              ("structure: the type of field " ^ Ident.basename field.name ^ " mentions " ^ variable
             ^ ", which is neither a declared type nor a parameter of " ^ Ident.basename spec.name))
        (Kernel.type_variables field.ty))
    spec.fields
