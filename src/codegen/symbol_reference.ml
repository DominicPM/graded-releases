[@@@warning "+4"]

open Graded.Kernel
let type_text ty =
  let buffer = Buffer.create 128 in
  let rec write = function
    | [] -> Buffer.contents buffer
    | item :: rest ->
        let append text =
          if String.length text > 131_072 - Buffer.length buffer then
            raise (Graded.Search_control.Resource_limit "export type diagnostic exceeds 128 KiB");
          Buffer.add_string buffer text in
        match item with
        | `Text text -> append text; write rest
        | `Type (Type_variable name) -> append name; write rest
        | `Type (Type_application (symbol, [], _)) -> append symbol.name; write rest
        | `Type (Type_application (symbol, arguments, _)) ->
            append symbol.name; append "(";
            let arguments = List.fold_left (fun pending argument -> `Text ", " :: `Type argument :: pending) [] (List.rev arguments) in
            let arguments = match arguments with _ :: rest -> rest | [] -> [] in
            write (arguments @ (`Text ")" :: rest)) in
  write [`Type ty]
let[@warning "-4"] name constant = match fst (Graded.Syntax.strip_applications constant) with
  | Constant (symbol, _) -> symbol.name | _ -> invalid_arg "expected a constant"
let fixed_digest fixed =
  let buffer = Buffer.create 128 and nodes = ref 0 in
  let add text =
    if String.length text > 131_072 - Buffer.length buffer then
      raise (Graded.Search_control.Resource_limit "export fixed-argument diagnostic exceeds 128 KiB");
    Buffer.add_string buffer text in
  let field text = add (string_of_int (String.length text)); add ":"; add text in
  let rec write = function
    | [] -> ()
    | term :: rest ->
        Graded.Work_budget.step ();
        incr nodes;
        if !nodes > 100_000 then
          raise (Graded.Search_control.Resource_limit "export fixed-argument diagnostic exceeds 100000 nodes");
        (match term with
         | Variable { var_name = name; var_ty = ty; _ } -> add "v"; field name; field (type_text ty); write rest
         | Constant (symbol, ty) -> add "c"; field symbol.name; field (type_text ty); write rest
         | Application (left, right, _) -> add "a"; write (left :: right :: rest)
         | Abstraction (binder, body, _) -> add "l"; write (var_term binder :: body :: rest)) in
  write fixed;
  Digest.BLAKE256.(to_hex (string (Buffer.contents buffer)))
let json constant =
  let module J = Graded_wire.Json in
  let head, fixed = Graded.Syntax.strip_applications constant in
  J.Object (["constant", J.String (name constant); "type", J.String (type_text (type_of head))] @
    if fixed = [] then [] else ["fixedArguments", J.integer (List.length fixed);
      "fixedDigestAlgorithm", J.String "BLAKE2b-256"; "fixedDigest", J.String (fixed_digest fixed)])
