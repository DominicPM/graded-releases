[@@@warning "+4"]

open Kernel

type limits = { nodes : int; depth : int; bytes : int }
let default_limits = {nodes = 100_000; depth = 128; bytes = 16 * 1024 * 1024}
type usage = { nodes_used : int; depth_used : int; bytes_used : int }
let empty_usage = {nodes_used = 0; depth_used = 0; bytes_used = 0}
exception Limit_exceeded of string
type pending = Term of term * int | Type of simple_type * int * bool
             | Types of simple_type list * int * bool | Roots of term list

let measure ?(limits = default_limits) ?(types = []) ?(initial = empty_usage) ~step roots =
  step ();
  if limits.nodes < 1 || limits.depth < 0 || limits.bytes < 1 then invalid_arg "quotation bounds must be positive (depth may be zero)";
  if initial.nodes_used > limits.nodes || initial.depth_used > limits.depth || initial.bytes_used > limits.bytes then
    raise (Limit_exceeded "prior syntax exceeds the receiving bound");
  let nodes = ref (limits.nodes - initial.nodes_used) and bytes = ref (limits.bytes - initial.bytes_used)
  and deepest = ref initial.depth_used in
  let label text =
    if String.length text > !bytes then raise (Limit_exceeded "syntax labels exceed the byte bound");
    bytes := !bytes - String.length text in
  let charge depth =
    step ();
    if depth > limits.depth then raise (Limit_exceeded "syntax exceeds the depth bound");
    if !nodes = 0 then raise (Limit_exceeded "syntax exceeds the expanded node bound");
    decr nodes; deepest := max depth !deepest in
  let same_name left right =
    String.length left = String.length right &&
    let rec compare at =
      if at = String.length left then true else begin
        if at mod 64 = 0 then step ();
        left.[at] = right.[at] && compare (at + 1)
      end in
    compare 0 in
  let key_name (variable : type_variable) = match (variable :> simple_type) with Type_variable name -> name | Type_application _ -> Internal_error.violated "a type variable is not a variable" in
  let rec count amount = function
    | [] -> ()
    | _ :: rest -> step (); if amount = 128 then invalid_arg "more than 128 quotation type substitutions"; count (amount + 1) rest in
  count 0 types;
  let rec walk = function
    | [] -> ()
    | Roots [] :: pending -> walk pending
    | Roots (term :: rest) :: pending -> walk (Term (term, 0) :: Roots rest :: pending)
    | Term (term, depth) :: pending ->
        charge depth;
        (match term with
         | Variable { var_name = name; var_ty = ty; _ } -> label name; walk (Type (ty, depth + 1, true) :: pending)
         | Constant (symbol, ty) -> label symbol.name; walk (Type (ty, depth + 1, true) :: pending)
         | Application (left, right, _) ->
             walk (Term (left, depth + 1) :: Term (right, depth + 1) :: pending)
         | Abstraction (binder, right, _) ->
             walk (Term (var_term binder, depth + 1) :: Term (right, depth + 1) :: pending))
    | Types ([], _, _) :: pending -> walk pending
    | Types (ty :: rest, depth, replace) :: pending ->
        walk (Type (ty, depth, replace) :: Types (rest, depth, replace) :: pending)
    | Type (ty, depth, replace) :: pending ->
        charge depth;
        (match ty with
         | Type_variable name ->
             label name;
             let replacement = if not replace then None else List.find_map (fun (actual, variable) ->
                 step (); if same_name name (key_name variable) then Some actual else None) types in
             (match replacement with None -> walk pending | Some actual -> walk (Type (actual, depth, false) :: pending))
         | Type_application (symbol, arguments, _) ->
             label symbol.name;
             walk (Types (arguments, depth + 1, replace) :: pending)) in
  let rec keys = function
    | [] -> ()
    | (actual, (variable : type_variable)) :: rest ->
        step ();
        label (key_name variable);
        if List.exists (fun (_, other) -> step (); same_name (key_name variable) (key_name other)) rest then
          invalid_arg "duplicate quotation type substitution";
        (* Unused replacements must also pass the ordinary input bound. *)
        walk [Type (actual, 0, false)];
        keys rest in
  keys types;
  walk [Roots roots];
  {nodes_used = limits.nodes - !nodes; depth_used = !deepest; bytes_used = limits.bytes - !bytes}

let check ?limits ?types ~step roots = ignore (measure ?limits ?types ~step roots)
