[@@@warning "+4"]

(** A type-class presentation, before any logical declaration. Constructing
    this value declares nothing and proves nothing. *)
type superclass = { name : Ident.t; ty : Kernel.simple_type }

type method_ = { name : Ident.t; ty : Kernel.simple_type }

type law = { name : Ident.t; statement : Kernel.term }

type t = {
  name : Ident.t;
  parameter : string;
  superclasses : superclass list;
  methods : method_ list;
  laws : law list;
}

let operations spec =
  List.map (fun (super : superclass) -> (super.name, super.ty)) spec.superclasses
  @ List.map (fun (method_ : method_) -> (method_.name, method_.ty)) spec.methods

let variables spec =
  List.map (fun (name, ty) -> Kernel.make_variable (Ident.basename name, ty)) (operations spec)

let coherence_prefix = "coherence_"

let coherence_law index = Ident.of_string (coherence_prefix ^ string_of_int index)

let reserved name =
  match Ident.components name with
  | [ name ] ->
      String.starts_with ~prefix:coherence_prefix name
      && (let digits = String.sub name (String.length coherence_prefix) (String.length name - String.length coherence_prefix) in
          digits <> "" && String.for_all (function '0' .. '9' -> true | _ -> false) digits)
  | _ -> false

let distinct kind names =
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    Refusal.refuse ("class: the " ^ kind ^ " must be distinct")

let check spec =
  let operations = operations spec in
  if operations = [] then Refusal.refuse "class: a class must declare at least one method or superclass";
  distinct "operation names" (List.map (fun (name, _) -> Ident.to_string name) operations);
  distinct "operation names" (List.map (fun (name, _) -> Ident.basename name) operations);
  distinct "law names" (List.map (fun (law : law) -> Ident.to_string law.name) spec.laws);
  if List.mem (Ident.to_string spec.name) (List.map (fun (name, _) -> Ident.to_string name) operations) then
    Refusal.refuse "class: an operation may not share the class's own name";
  List.iter
    (fun (name, ty) ->
      List.iter
        (fun variable ->
          let variable = Syntax.destruct_type_variable variable in
          if variable <> spec.parameter then
            Refusal.refuse
              ("class: the operation " ^ Ident.to_string name ^ " mentions " ^ variable
             ^ ", which is not the class parameter"))
        (Kernel.type_variables ty))
    operations;
  (* A class whose operations never mention its parameter is not a class: the
     comprehension would carry no type argument and the parameter would have
     nowhere to go.  Rejected here so it is reported in the user's terms. *)
  if
    not
      (List.exists
         (fun (_, ty) ->
           List.exists (fun variable -> Syntax.destruct_type_variable variable = spec.parameter) (Kernel.type_variables ty))
         operations)
  then Refusal.refuse ("class: no operation mentions the parameter " ^ spec.parameter);
  let variables = variables spec in
  List.iter
    (fun (law : law) ->
      List.iter
        (fun free ->
          if not (List.exists (Kernel.term_equal free) variables) then
            Refusal.refuse
              ("class: the law " ^ Ident.to_string law.name ^ " mentions "
             ^ fst (Syntax.destruct_variable free) ^ ", which is not an operation of the class"))
        (Kernel.free_variables law.statement))
    spec.laws
