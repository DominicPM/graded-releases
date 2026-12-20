[@@@warning "+4"]

open Kernel

let mentions (datatype : Datatype.t) ty =
  let head = fst (Syntax.destruct_type datatype.ty) in
  let rec go = function
    | Type_variable _ -> false
    | Type_application ({name; _}, arguments, _) -> name = head || List.exists go arguments in
  go ty

let infer (context : Syntax_context.t) ~scope ~type_class (datatype : Datatype.t) =
  let show ty = Printer.string_of_type_in (Printer.options context) scope ty in
  let ( let* ) = Result.bind in
  let field (constructor : Datatype.constructor) found = function
    | Datatype.Rec | Datatype.Nested _ -> Ok found
    | Datatype.Field ty when mentions datatype ty ->
        Error (Printf.sprintf "%s has a field of type %s, which nests %s inside another type"
                 (Ident.basename constructor.name) (show ty) (show datatype.ty))
    | Datatype.Field ty ->
        let target = Kernel.make_type context.signature (Ident.to_string type_class, [ ty ]) in
        match Dictionary.requirements context target with
        | Ok needed -> Ok (found @ needed)
        | Error message ->
            Error (Printf.sprintf "%s has a field of type %s: %s"
                     (Ident.basename constructor.name) (show ty) message) in
  let* found = List.fold_left (fun found (constructor : Datatype.constructor) ->
      List.fold_left (fun found argument ->
          let* found = found in field constructor found argument) found constructor.arguments)
      (Ok []) datatype.constructors in
  let classes = context.classes in
  let name c = Ident.to_string c in
  Ok (List.concat_map (fun parameter ->
      let required = List.filter_map (fun (c, v) -> if v = parameter then Some c else None) found in
      let closure = Class_registry.superclass_closure classes required in
      let reached class_ = List.exists (fun other ->
          name other <> name class_
          && Class_registry.coercion classes ~from:other ~into:class_ <> Class_registry.Unreachable) closure in
      List.filter (fun c -> not (reached c)) closure
      |> List.sort_uniq (fun a b -> String.compare (name a) (name b))
      |> List.map (fun c -> (c, parameter))) (Kernel.type_variables datatype.ty))
