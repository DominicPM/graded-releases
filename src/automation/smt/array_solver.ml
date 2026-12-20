[@@@warning "+4"]

(** Typed read/store schemas produce only ordinary kernel theorems. *)
open Kernel
open Syntax

type limits = { syntax : int; depth : int; bytes : int; reads : int; lemmas : int }
let default_limits = {syntax = 100_000; depth = 128; bytes = 4 * 1024 * 1024; reads = 128; lemmas = 512}
let refuse message = Refusal.refuse ("smt arrays: " ^ message)
let require condition message = if not condition then refuse message
let validate limits =
  require (limits.syntax > 0 && limits.depth > 0 && limits.bytes > 0
           && limits.reads > 0 && limits.lemmas > 0) "limits must be positive"

(* Count expanded substituted syntax without constructing it. Replacements
   are simultaneous: an actual replacement is never substituted a second time.
   This also prevents compact shared DAGs from hiding comparison/expansion work. *)
let bounded limits control ?(types : (simple_type * type_variable) list = []) ?(terms = []) roots =
  validate limits;
  let remaining = ref limits.syntax and bytes = ref limits.bytes in
  let step depth =
    Search_control.step control;
    require (depth <= limits.depth) "syntax exceeds the depth bound";
    require (!remaining > 0) "syntax exceeds the expanded work bound";
    decr remaining in
  let label text =
    require (String.length text <= !bytes) "syntax labels exceed the byte bound";
    bytes := !bytes - String.length text in
  let name_equal left right =
    if String.length left <> String.length right then false else
    let rec loop i =
      if i = String.length left then true else (
        if i mod 64 = 0 then Search_control.step control;
        left.[i] = right.[i] && loop (i + 1)) in
    loop 0 in
  let type_replacement name = List.find_map (fun (replacement, (variable : type_variable)) ->
      Search_control.step control;
      match (variable :> simple_type) with
      | Type_variable other when name_equal name other -> Some replacement
      | Type_variable _ | Type_application _ -> None) types in
  let term_replacement value = List.find_map (fun (variable, replacement) ->
      Search_control.step control;
      match variable, value with
      | Variable { var_name = left; var_ty = ty; _ }, Variable { var_name = right; var_ty = other; _ } when name_equal left right && type_equal ty other -> Some replacement
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None) terms in
  let rec walk = function
    | [] -> ()
    | `Roots [] :: pending -> walk pending
    | `Roots (root :: rest) :: pending -> walk (`Term (root, 0, true) :: `Roots rest :: pending)
    | `Type (ty, depth, replace) :: pending ->
        step depth;
        (match ty with
         | Type_variable name ->
             label name;
             (match if replace then type_replacement name else None with
              | None -> walk pending
              | Some replacement -> walk (`Type (replacement, depth, false) :: pending))
         | Type_application (symbol, arguments, _) ->
             label symbol.name;
             walk (`Types (arguments, depth + 1, replace) :: pending))
    | `Types ([], _, _) :: pending -> walk pending
    | `Types (ty :: rest, depth, replace) :: pending ->
        walk (`Type (ty, depth, replace) :: `Types (rest, depth, replace) :: pending)
    | `Term (value, depth, replace) :: pending ->
        step depth;
        (match if replace && is_variable value then term_replacement value else None with
         | Some replacement -> walk (`Term (replacement, depth, false) :: pending)
         | None ->
             let pending = `Type (type_of value, 0, replace) :: pending in
             match value with
             | Variable { var_name = name; _ } -> label name; walk pending
             | Constant (symbol, _) -> label symbol.name; walk pending
             | Application (left, right, _) ->
                 walk (`Term (left, depth + 1, replace) :: `Term (right, depth + 1, replace) :: pending)
             | Abstraction (binder, right, _) ->
                 walk (`Term (var_term binder, depth + 1, replace) :: `Term (right, depth + 1, replace) :: pending)) in
  walk [`Roots roots]

type schema = { theorem : thm; pattern : term; operands : term list }
type t = {
  update : term; carrier : simple_type; dictionaries : simple_type list; same : schema; other : schema;
  constant : (term * schema) option;
}

let symbol value = match fst (strip_applications value) with
  | Constant (symbol, _) -> symbol | Variable _ | Application _ | Abstraction _ -> refuse "update role must have an actual constant head"
let same_head update value =
  match fst (strip_applications value) with
  | Constant (head, _) -> head.stamp = (symbol update).stamp
  | Variable _ | Application _ | Abstraction _ -> false

let store_parts value =
  let rest, written = destruct_application value in
  let rest, index = destruct_application rest in
  let operation, array = destruct_application rest in
  operation, array, index, written

let read_parts value =
  let rest, read = destruct_application value in
  let operation, array, index, written = store_parts rest in
  operation, array, index, written, read

let variables values =
  List.for_all is_variable values
  && let rec distinct = function [] -> true | head :: rest ->
       not (List.exists (term_equal head) rest) && distinct rest in distinct values

exception Type_mismatch

let rec match_type control types pattern actual =
  Search_control.step control;
  match pattern, actual with
  | Type_variable _, _ ->
      (match List.find_opt (fun (_, (variable : type_variable)) -> type_equal (variable :> simple_type) pattern) !types with
       | Some (previous, _) -> if not (type_equal previous actual) then raise Type_mismatch
       | None -> types := (actual, to_type_variable pattern) :: !types)
  | Type_application (left, xs, _), Type_application (right, ys, _) when left.stamp = right.stamp ->
      if List.length xs <> List.length ys then raise Type_mismatch;
      List.iter2 (match_type control types) xs ys
  | Type_application _, (Type_variable _ | Type_application _) -> raise Type_mismatch

let compatible control pattern actual =
  match match_type control (ref []) pattern actual with
  | () -> true | exception Type_mismatch -> false

let schema control update other theorem =
  let quantified, theorem = Logic.specialise_all_variables [] theorem in
  let body = conclusion theorem in
  require (not other || is_implication body)
    "ReadOther must be guarded by the read-index/store-index disequality";
  let guard, equation = if other then let guard, equation = destruct_implication body in Some guard, equation else None, body in
  require (is_equation equation) "a law must state the value of a read";
  let left, right = destruct_equation equation in
  (* A read of a store: the operation, perhaps after closed arguments,
     applied to the array, index and written value, then the read index. *)
  require (List.length (snd (strip_applications left)) >= 4) "a law must read from a store";
  let operation, array, index, written, read = read_parts left in
  let head, prefix = strip_applications operation in
  require (same_head update head && compatible control (type_of head) (type_of (fst (strip_applications update))))
    "a law uses another nominal or typed update operation";
  let operands = prefix @ [array; index; written] @ (if other then [read] else []) in
  require (variables operands && List.for_all (fun value -> term_member value quantified) operands)
    "law operands must be distinct universally quantified variables";
  require (List.for_all (fun value -> term_member value operands) (free_variables body))
    "a law has an unbound operand";
  if other then (
    require (alpha_equal (Internal_error.expected "a guard" guard) (make_negation (make_equation (read, index))))
      "ReadOther must retain the exact read-index/store-index disequality guard";
    require (alpha_equal right (make_application (array, read))) "ReadOther has a different source read")
  else (
    require (alpha_equal index read && alpha_equal right written) "ReadSame has different endpoints");
  {theorem; pattern = left; operands}

(* A constant array is [constant v], possibly after closed dictionary
   arguments; its law reads the value back at every index. *)
let constant_schema control constant theorem =
  require (context theorem = [] && hypotheses theorem = []) "ReadConstant must be a closed theorem";
  let quantified, theorem = Logic.specialise_all_variables [] theorem in
  let left, right = match as_equation (conclusion theorem)
    with Some shape -> shape | None -> refuse "ReadConstant must be an equality" in
  let operation, value, index = try
      let rest, index = destruct_application left in
      let operation, value = destruct_application rest in
      operation, value, index
    with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "ReadConstant must read a constant array at an index" in
  let head, prefix = strip_applications operation in
  require (same_head constant head && compatible control (type_of head) (type_of (fst (strip_applications constant))))
    "ReadConstant uses another nominal or typed constant operation";
  require (alpha_equal right value) "ReadConstant must give back the constant value";
  let operands = prefix @ [value; index] in
  require (variables operands && List.for_all (fun value -> term_member value quantified) operands
           && List.for_all (fun value -> term_member value operands) (free_variables (conclusion theorem)))
    "ReadConstant operands must be distinct universally quantified variables";
  {theorem; pattern = left; operands}

let create ?(limits = default_limits) ?(instantiation : (simple_type * type_variable) list = []) ~control ~signature entry =
  Search_control.observe control @@ fun () ->
  require (entry.Reflection_registry.handler = "arrays") "the interface has another handler";
  let rec count left = function
    | [] -> ()
    | _ :: rest -> Search_control.step control; require (left > 0) "too many interface type substitutions"; count (left - 1) rest in
  count 128 instantiation;
  Reflection_registry.validate ~control signature entry;
  let update = Reflection_registry.term entry "update"
  and read_same = Reflection_registry.fact entry "read_same"
  and read_other = Reflection_registry.fact entry "read_other"
  and constant = List.assoc_opt "constant" entry.terms
  and read_constant = List.assoc_opt "read_constant" entry.facts in
  require (Option.is_some constant = Option.is_some read_constant)
    "the constant role and its read_constant law are bound together";
  let replacements = List.concat_map (fun (ty, (variable : type_variable)) ->
      [make_variable ("array_interface_type", ty); make_variable ("array_interface_key", (variable :> simple_type))]) instantiation in
  let carrier_root = make_variable ("array_interface_carrier", entry.carrier) in
  bounded limits control (carrier_root :: update :: conclusion read_same :: conclusion read_other
                         :: Option.to_list constant
                         @ List.map conclusion (Option.to_list read_constant)
                         @ replacements);
  let rec unique = function
    | [] -> ()
    | (_, (variable : type_variable)) :: rest ->
        Search_control.step control;
        require (not (List.exists (fun (_, (other : type_variable)) ->
            Search_control.step control; type_equal (variable :> simple_type) (other :> simple_type)) rest))
          "duplicate interface type substitution";
        unique rest in
  unique instantiation;
  bounded limits control ~types:instantiation (carrier_root :: update :: Option.to_list constant);
  let update = instantiate instantiation update in
  let constant = Option.map (instantiate instantiation) constant in
  (* Fact type variables belong to their own polymorphic theorem schemes,
     not the registration's carrier scope. They are matched independently
     to actual operands below; spelling collisions must not specialize an
     index variable with an unrelated entry-carrier substitution. *)
  ignore (symbol update);
  Option.iter (fun constant -> ignore (symbol constant)) constant;
  require (Signature.admits_term signature update && Signature.admits signature read_same
           && Signature.admits signature read_other
           && Option.fold ~none:true ~some:(Signature.admits_term signature) constant
           && Option.fold ~none:true ~some:(Signature.admits signature) read_constant)
    "instantiated evidence is outside the receiving signature";
  let carrier = substitute_types instantiation entry.carrier in
  let same = schema control update false read_same and other = schema control update true read_other in
  let _, array, _, _, _ = read_parts same.pattern in
  let _, other_array, _, _, _ = read_parts other.pattern in
  require (compatible control (type_of array) carrier && compatible control (type_of other_array) carrier)
    "carrier is not an instance admitted by both source array laws";
  let _, prefix = strip_applications update in
  let source_prefix = List.length same.operands - 3 in
  require (List.length other.operands - 4 = source_prefix && List.length prefix <= source_prefix)
    "source laws or bound update have different dictionary arities";
  let rec skip count ty = if count = 0 then ty else
    let _, result = destruct_function_type ty in skip (count - 1) result in
  let index, element = destruct_function_type carrier in
  let expected = make_function_type (carrier, make_function_type (index, make_function_type (element, carrier))) in
  require (compatible control (skip (source_prefix - List.length prefix) (type_of update)) expected)
    "bound update has another array, index or entry type";
  (* The dictionary types that the bound update leaves unapplied, which a
     store supplies. *)
  let rec arguments count ty = if count = 0 then [] else
    let argument, result = destruct_function_type ty in argument :: arguments (count - 1) result in
  let dictionaries = arguments (source_prefix - List.length prefix) (type_of update) in
  let constant = match constant, read_constant with
    | Some constant, Some read_constant ->
        let schema = constant_schema control constant read_constant in
        let _, bound = strip_applications constant in
        let constant_prefix = List.length schema.operands - 2 in
        require (List.length bound <= constant_prefix) "bound constant has more arguments than its law";
        require (compatible control (skip (constant_prefix - List.length bound) (type_of constant))
                   (make_function_type (element, carrier)))
          "bound constant has another index or entry type";
        Some (constant, schema)
    | _ -> None in
  {update; carrier; dictionaries; same; other; constant}

(* Match the fixed schema's simple operands, never invoke higher-order
   matching or expand a speculative substitution before its preflight. *)
let instantiate_operands limits control schema operands =
  require (List.length operands = List.length schema.operands) "update dictionary prefix differs from its source law";
  let types = ref [] in
  (try List.iter2 (fun pattern actual -> match_type control types (type_of pattern) (type_of actual)) schema.operands operands
   with Type_mismatch -> refuse "source operand types do not match");
  let bindings = List.combine schema.operands operands in
  bounded limits control ~types:!types ~terms:bindings [conclusion schema.theorem];
  let substitutions = List.map (fun (variable, value) ->
      value, to_variable (instantiate !types variable)) bindings in
  Conversion.instantiate_substitution (substitutions, !types) schema.theorem

let instantiate_schema limits control schema actual =
  let operation, array, index, written, read = read_parts actual in
  let _, prefix = strip_applications operation in
  let _, _, source_index, _, source_read = read_parts schema.pattern in
  let other = not (term_equal source_index source_read) in
  let operands = prefix @ [array; index; written] @ (if other then [read] else []) in
  let theorem = instantiate_operands limits control schema operands in
  let equation = if other then snd (destruct_implication (conclusion theorem)) else conclusion theorem in
  require (alpha_equal (left_side equation) actual) "source instantiation changed the actual read";
  theorem

let rec bound_prefix = function
  | [], _ -> true
  | left :: xs, right :: ys -> alpha_equal left right && bound_prefix (xs, ys)
  | _ -> false

let operation_matches descriptor operation =
  if not (same_head descriptor.update operation) then false else
  let _, expected = strip_applications descriptor.update and _, actual = strip_applications operation in
  (* A raw operation may leave dictionary arguments unbound. Its store
     and partial applications still occur in the syntax frontier; only a
     complete source operation prefix denotes an actual read. *)
  List.length actual = List.length descriptor.same.operands - 3
  && bound_prefix (expected, actual)

(* The bound constant role, applied to its complete dictionary prefix. *)
let constant_matches (constant, schema) operation =
  same_head constant operation
  && let _, expected = strip_applications constant and _, actual = strip_applications operation in
  List.length actual = List.length schema.operands - 2 && bound_prefix (expected, actual)

let carrier descriptor = descriptor.carrier

let dictionaries descriptor = descriptor.dictionaries

let binds_constant descriptor = Option.is_some descriptor.constant

let store ~control descriptor value =
  Search_control.step control;
  match store_parts value with
  | operation, array, index, element
      when operation_matches descriptor operation && compatible control descriptor.carrier (type_of array) ->
      Some (array, index, element)
  | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

let constant_array ~control descriptor value =
  Search_control.step control;
  match descriptor.constant with
  | None -> None
  | Some bound ->
      match as_application value with
      | Some (operation, element)
          when constant_matches bound operation && compatible control descriptor.carrier (type_of value) ->
          Some element
      | Some _ | None -> None

let store_read control descriptor read =
  match read_parts read with
  | operation, array, index, _, at
      when operation_matches descriptor operation && compatible control descriptor.carrier (type_of array) ->
      index, at
  | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> refuse "the read is not of a store of the bound update"

let read_same ?(limits = default_limits) ~control descriptor read =
  Search_control.observe control @@ fun () ->
  let index, at = store_read control descriptor read in
  require (alpha_equal index at) "ReadSame reads a store at another index";
  instantiate_schema limits control descriptor.same read

let read_other ?(limits = default_limits) ~control descriptor read =
  Search_control.observe control @@ fun () ->
  ignore (store_read control descriptor read);
  instantiate_schema limits control descriptor.other read

let read_constant ?(limits = default_limits) ~control descriptor read =
  Search_control.observe control @@ fun () ->
  let bound, schema = match descriptor.constant with
    | Some bound -> bound
    | None -> refuse "the interface binds no constant role" in
  let constant, index, operation, value = try
      let constant, index = destruct_application read in
      let operation, value = destruct_application constant in
      constant, index, operation, value
    with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "ReadConstant needs a read of a constant array" in
  require (constant_matches (bound, schema) operation && compatible control descriptor.carrier (type_of constant))
    "the read is not of a constant array of the bound constant role";
  let _, prefix = strip_applications operation in
  let theorem = instantiate_operands limits control schema (prefix @ [value; index]) in
  require (alpha_equal (left_side (conclusion theorem)) read) "source instantiation changed the actual read";
  theorem
