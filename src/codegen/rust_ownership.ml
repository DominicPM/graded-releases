[@@@warning "+4"]

open Graded
open Kernel
open Rust_ir

type context = {
  input : Functional_native.input;
  code : Functional_ir.t;
  destination : Layout.destination;
  parameters : local list;
  datatype_layout : Datatype_layout.t;
  callable_names : string Locals.t;
  named_local : string -> simple_type -> local;
  copy : simple_type -> bool;
  carries_array : simple_type list -> simple_type -> bool;
  selection : string -> int option;
  record_layout : local -> (constructor_ref * string list * simple_type list) option;
  self_call : string -> expression list -> bool;
  shared_callback : local -> bool;
  lent_positions : local -> int list;
  updaters : (constructor_ref * int * int * int) Terms.t ref;
  lent_parameters : int list Terms.t ref;
  current_modules : string list;
  variables : simple_type -> string list;
  ownership : Rust_definition.ownership;
  callbacks : Rust_definition.callbacks;
  calls : Rust_definition.calls;
}

let by_reference ~datatype_layout ~(input : Functional_native.input) ty =
  match[@warning "-4"] Datatype_layout.find datatype_layout ty with
  | Some {binding = {representation = Some (Record _ | Variant | Tuple); _}; _} ->
      Option.is_none (Mapping.representation input.mappings ty)
  | _ -> false

let apply context body =
  let {input; code; destination; parameters; datatype_layout; callable_names; named_local; copy; carries_array; selection;
       record_layout; self_call; shared_callback; lent_positions; updaters; lent_parameters; current_modules; variables;
       ownership = {clone_variables; forced_repeated; clone_callbacks; _};
       callbacks = {lending; fixed; found_lending; _}; calls = {callees; _}} = context in
  let popped = ref [] in
  let rec moves id value = match value with
    | Local local | Callback local | Owned_callback local -> local.id = id
    | Borrow (Local _ | Project (Local _, _, _)) -> false
    | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
      | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
      | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> List.exists (moves id) (children value) in
  let rec recurs value = match value with
    | Call (name, arguments) when self_call name arguments -> true
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.exists recurs (children value) in
  (* An entry is copied only where the loop leaves, so at most once a
     call, never once an iteration. *)
  let rec leaving_moves id value =
    not (recurs value) || match value with
    | Match (scrutinee, branches) ->
        not (moves id scrutinee) && List.for_all (fun (_, _, body) -> leaving_moves id body) branches
    | Conditional (condition, yes, no) -> not (moves id condition) && leaving_moves id yes && leaving_moves id no
    | Let (_, bound, body) -> not (moves id bound) && leaving_moves id body
    | List_match (list, _, nil, _, _, cons) -> not (moves id list) && leaving_moves id nil && leaving_moves id cons
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Convert _
      | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | Project _
      | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Vector _) as value -> not (moves id value) in
  (* A record or other datatype taken apart by reference binds its
     fields by reference. A field of a copy type is read through the
     reference; any other field is only read, or, where the record
     holds an array and the field does not, copied where it is moved,
     which is cheaper than copying the record at each call. *)
  let field_copies = ref false in
  let by_reference = by_reference ~datatype_layout ~input in
  let rec captures_any ids value = match value with
    | Closure closure when closure.escaping
                           && List.exists (fun (local : local) -> List.mem local.id ids) closure.captures -> true
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.exists (captures_any ids) (children value) in
  let native_array ty = match[@warning "-4"] Datatype_layout.find datatype_layout ty with
    | Some {binding = {representation = Some (Native_array _); _}; _} -> true
    | _ -> false in
  let rec only_read ids value = match value with
    | Borrow (Local local | Project (Local local, _, _)) when List.mem local.id ids -> true
    | Match (Local local, branches) when List.mem local.id ids && by_reference local.ty ->
        List.for_all (fun (_, (fields : local list), body) ->
            let ids' = List.map (fun (field : local) -> field.id) fields in
            not (List.exists (fun (field : local) -> field.boxed || is_function field.ty) fields) &&
            not (captures_any ids' body) &&
            only_read (List.filter_map (fun (field : local) ->
                if copy field.ty || (!field_copies && not (carries_array [] field.ty)) then None
                else Some field.id) fields @ ids) body) branches
    (* A selector call on the parameter reads its field through the
       reference, on the same terms as a field taken apart. *)
    | Call (name, [Local local])
      when List.mem local.id ids && Option.is_some (selection name) && not local.boxed
           && List.exists (fun (parameter : local) -> parameter.id = local.id) parameters
           && Option.is_some (record_layout local) ->
        let _, _, types = Internal_error.expected "record_layout" (record_layout local) in
        let field = Internal_error.nth types (Internal_error.expected "selection" (selection name)) in
        copy field || (!field_copies && not (carries_array [] field))
    | Local local | Callback local | Owned_callback local -> not (List.mem local.id ids)
    (* A parameter given to a callback parameter is lent to it, unless the
       callback's convention is settled and takes that argument by value.
       An array is not: a borrowed array parameter is a slice, and a
       callback lent an array receives a reference to its vector. *)
    | Invoke (callable, arguments) when Locals.mem callable.id callable_names ->
        let receives_reference position =
          not (Hashtbl.mem fixed callable.id) || List.mem position (lent_positions callable) in
        List.for_all Fun.id (List.mapi (fun position argument -> match argument with
            | Local local when List.mem local.id ids && not (is_function local.ty) && receives_reference position
                               && not (native_array local.ty)
                               && List.exists (fun (parameter : local) -> parameter.id = local.id) parameters -> true
            | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
              | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
              | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
              | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
              | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as argument -> only_read ids argument) arguments)
    (* A closure that does not outlive the body may read a borrowed
       value through its captured reference. *)
    | Closure closure when List.exists (fun (local : local) -> List.mem local.id ids) closure.captures
                           && closure.escaping -> false
    (* A self call passes a borrowed value on unchanged, or its tail
       taken apart, in its own place, or lends it another local; a value
       computed there is one the body would own, which the borrowed
       parameter cannot receive. *)
    | Call (name, arguments) when self_call name arguments ->
        List.for_all2 (fun (parameter : local) argument -> match argument with
            | Local local | Borrow (Local local) when List.mem local.id ids -> List.mem parameter.id ids
            | Local _ | Borrow (Local _) -> only_read ids argument
            | (Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
              | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
              | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
              | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
              | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as argument -> not (List.mem parameter.id ids) && only_read ids argument) parameters arguments
    | List_match (Local list, collection, nil, head, tail, cons) when List.mem list.id ids ->
        let entry = (head : local).ty in
        not (Locals.mem collection.id (add (uses nil) (uses cons))) &&
        (copy entry || not (moves head.id cons) ||
         (not (carries_array [] entry) && leaving_moves head.id cons)) &&
        (popped := (list, head, cons) :: !popped; only_read ids nil && only_read (tail.id :: ids) cons)
    | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
      | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
      | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> List.for_all (only_read ids) (children value) in
  let rec invoked id value = match value with
    | Invoke (callable, arguments) when Locals.mem callable.id callable_names ->
        List.exists (function Local local -> local.id = id | (Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as argument -> invoked id argument) arguments
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.exists (invoked id) (children value) in
  let lendable (local : local) =
    popped := [];
    field_copies := carries_array [] local.ty;
    Locals.mem local.id (uses body) && only_read [local.id] body &&
    match[@warning "-4"] Datatype_layout.find datatype_layout local.ty with
    | Some {binding = {representation = Some (Native_array _); _}; _} -> !popped = []
    | Some {binding = {representation = Some (Native_list _); _}; _} -> true
    (* A generic value used more than once is lent where it reaches a
       callback parameter, which then receives it by reference. *)
    | _ -> (by_reference local.ty || (match local.ty with
              | Type_variable _ -> Option.value ~default:0 (Locals.find_opt local.id (uses body)) > 1
                                   && invoked local.id body
              | _ -> false))
           && not (copy local.ty) && !popped = [] in
  let lent = if Option.is_some (Mapping.operation input.mappings code.source) then [] else
    List.filter (fun (local : local) ->
        lendable local &&
        (* A popped list needs the loop, which a provisional
           definition of the body shows. *)
        (!popped = [] || Option.is_some (recursion_loop {destination; constant = false;
            parameters = List.map (fun (parameter : local) -> parameter,
              if parameter.id = local.id then Shared (Tuple []) else Tuple []) parameters;
            generics = []; clone_variables = Names.empty; static_variables = Names.empty; result = Tuple [];
            callables = []; conversions = []; body; documentation = None}))) parameters in
  let lent_ids = List.map (fun (local : local) -> local.id) lent in
  let rec unborrow value = match value with
    | Borrow (Local local) when List.mem local.id lent_ids -> Local local
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> map_children unborrow value in
  let body = if lent = [] then body else unborrow body in
  lent_parameters := if lent = [] then Terms.remove code.source !lent_parameters else Terms.add code.source
      (List.filter_map Fun.id (List.mapi (fun index (local : local) ->
          if List.mem local.id lent_ids then Some index else None) parameters)) !lent_parameters;
  let use_counts = uses body in
  let repeated local = Locals.mem local.id !forced_repeated ||
    Option.value ~default:0 (Locals.find_opt local.id use_counts) > 1 in
  let persistent = ref Locals.empty in
  (* The locals an expression moves, outside any borrow, and those it
     only borrows; and whether it calls a callback, whose effects fix
     its place in the evaluation order. A borrowed parameter is a
     reference, which no use moves. *)
  let rec moved value = match value with
    | Local local -> if List.mem local.id lent_ids then [] else [local.id]
    | Borrow (Local _ | Project (Local _, _, _)) -> []
    | (Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
      | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
      | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
      | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _
      | Let _ | Match _ | Vector _) as value -> List.concat_map moved (children value) in
  let rec lent value = match value with
    | Borrow (Local local | Project (Local local, _, _)) -> [local.id]
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.concat_map lent (children value) in
  let rec calls_back value = match value with
    | Callback _ | Owned_callback _ | Invoke _ | Invoke_value _ -> true
    | Closure closure -> closure.escaping || calls_back closure.body
    | (Local _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _
      | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _
      | Clone _ | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _
      | Box _ | Shared_callable _ | Let _ | Match _ | Vector _) as value -> List.exists calls_back (children value) in
  (* Whether evaluating an operand later could change the order of
     effects: it calls a callback, or builds a closure. *)
  let rec effectful value = match value with
    | Closure _ -> true
    | Borrow value | Let (_, _, value) -> effectful value
    | (Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
      | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
      | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
      | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Match _
      | Vector _) as value -> calls_back value in
  (* The records an operand reads a field of by a selector call. *)
  let rec read_fields value = match value with
    | Call (name, [Local local]) when Option.is_some (selection name) -> [local.id]
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.concat_map read_fields (children value) in
  (* An operand that only borrows a local an earlier operand moves, or
     reads one of its fields, is evaluated first, into a local of its
     own, so that the move needs no clone of the whole local. Source
     values are pure; an operand calling a callback, or building a
     closure that outlives the call, keeps its place. So does an
     operand that is itself a closure or a borrow of a local or its
     field, whose borrow of the local would last through the call that
     moves it; a borrow of a value computed from the local holds only
     that owned value, and is evaluated first like any other. *)
  let hoisted arguments rebuild =
    let rec go earlier = function
      | [] -> [], []
      | argument :: rest ->
          let taken = List.concat_map moved earlier in
          let bindings, arguments = go (earlier @ [argument]) rest in
          let rec holds_borrow = function
            | Closure _ | Borrow (Local _ | Project _) -> true
            | Borrow value | Let (_, _, value) -> holds_borrow value
            | Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Match _ | Vector _ -> false in
          if earlier <> [] && not (calls_back argument) && not (holds_borrow argument)
             && List.exists (fun id -> List.mem id taken) (lent argument @ read_fields argument) then begin
            (* The local is read once, where the operand stood, so it
               is moved there and its type is never consulted. *)
            let local = named_local "read" Syntax.nat_type in
            (local, argument) :: bindings, Local local :: arguments
          end else bindings, argument :: arguments in
    let bindings, arguments = go [] arguments in
    if bindings = [] then None
    else Some (List.fold_right (fun (local, value) body -> Let (local, value, body)) bindings (rebuild arguments)) in
  (* A record local that a branch reads only through the selectors of
     its fields, and that nothing reads once the branch is taken, is
     taken apart where the branch starts: each field then moves out
     on its own, instead of the whole record being copied for each
     read but the last. *)
  (* The record an update call rebuilds, when it is a local. *)
  let update_of name = Option.bind (Hashtbl.find_opt callees name) (fun constant -> Terms.find_opt constant !updaters) in
  let updated name arguments = match update_of name with
    | Some (_, _, record, _) when List.length arguments = 2 ->
        (match[@warning "-4"] Internal_error.nth arguments record with Local local -> Some local | _ -> None)
    | _ -> None in
  let rec selected found value =
    let found = match value with
      | Call (name, [Local local]) when Option.is_some (selection name) -> local :: found
      | Project (Local local, _, _) -> local :: found
      | Call (name, arguments) -> Option.fold ~none:found ~some:(fun local -> local :: found) (updated name arguments)
      | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _ -> found in
    List.fold_left selected found (children value) in
  let selected value = List.fold_left (fun found (local : local) ->
      if local.boxed || List.mem local.id lent_ids || List.exists (fun (other : local) -> other.id = local.id) found
      then found else found @ [local]) [] (List.rev (selected [] value)) in
  let rec only_selected id value = match value with
    | Call (name, [Local local]) when local.id = id && Option.is_some (selection name) -> true
    | Project (Local local, _, _) when local.id = id -> true
    | Call (name, arguments) when (match updated name arguments with Some local -> local.id = id | None -> false) ->
        let _, _, record, _ = Internal_error.expected "update_of" (update_of name) in
        List.for_all (only_selected id) (List.filteri (fun index _ -> index <> record) arguments)
    | Local local | Callback local | Owned_callback local -> local.id <> id
    | Invoke (local, arguments) -> local.id <> id && List.for_all (only_selected id) arguments
    | Closure closure when List.exists (fun (local : local) -> local.id = id) closure.captures -> false
    | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
      | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _
      | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> List.for_all (only_selected id) (children value) in
  let take_apart (record : local) value =
    match record_layout record with
    | None -> value
    | Some (constructor, names, types) ->
        let fields = List.map2 named_local names types in
        let rec read value = match value with
          | Call (name, [Local local]) when local.id = record.id && Option.is_some (selection name) ->
              Local (Internal_error.nth fields (Internal_error.expected "selection" (selection name)))
          | Project (Local local, name, _) when local.id = record.id ->
              Local (Internal_error.nth fields (Internal_error.expected "List.find_index" (List.find_index (String.equal name) names)))
          (* An update of the record builds it from its fields, one
             replaced; an update of a record just built replaces that
             field of the construction. *)
          | Call (name, arguments) when (match updated name arguments with
                                         | Some local -> local.id = record.id | None -> false) ->
              let _, index, _, update = Internal_error.expected "update_of" (update_of name) in
              Construct (constructor, List.mapi (fun position (field : local) ->
                  if position = index then read (Internal_error.nth arguments update) else Local field) fields)
          | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> (match[@warning "-4"] map_children read value with
              | Call (name, arguments) as value ->
                  (match update_of name with
                   | Some (built, index, record, update) when List.length arguments = 2 ->
                       (match[@warning "-4"] Internal_error.nth arguments record with
                        | Construct (rebuilt, fields) when absolute_path current_modules rebuilt.path = built.path ->
                            Construct (rebuilt, List.mapi (fun position field ->
                                if position = index then Internal_error.nth arguments update else field) fields)
                        | _ -> value)
                   | _ -> value)
              | value -> value) in
        Match (Local record, [constructor, fields, read value]) in
  (* A single read of one field moves only that field already. *)
  let rec reads id value = match value with
    | Call (name, [Local local]) when local.id = id && Option.is_some (selection name) -> 1
    | Project (Local local, _, _) when local.id = id -> 1
    | Call (name, arguments) when (match updated name arguments with Some local -> local.id = id | None -> false) -> 2
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> List.fold_left (fun count child -> count + reads id child) 0 (children value) in
  (* Whether a value only borrows a local, directly or through a
     nested closure that does not outlive it and only borrows the
     local in turn. *)
  let rec only_borrowed id value = match value with
    | Borrow (Local local | Project (Local local, _, _)) when local.id = id -> true
    | Local local | Callback local | Owned_callback local -> local.id <> id
    | Closure inner when List.exists (fun (local : local) -> local.id = id) inner.captures ->
        not inner.escaping && only_borrowed id inner.body
    | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
      | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
      | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> List.for_all (only_borrowed id) (children value) in
  (* A call the branch makes whatever path it takes, borrowing the
     whole record, directly or through a closure argument that does
     not outlive the call, and reading only locals bound outside the
     branch, is made first, into a local of its own: its result holds
     no borrow, so the record may then be taken apart. *)
  let borrowing_calls (record : local) value =
    let free = uses value in
    let bindings = ref [] in
    let rec lift value = match value with
      | Call (_, arguments)
        when List.exists (function
            | Borrow (Local local) -> local.id = record.id
            | (Closure closure | Borrow (Closure closure)) as argument ->
                List.exists (fun (local : local) -> local.id = record.id) closure.captures
                && only_borrowed record.id argument
            | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Let _ | Match _ | Vector _ -> false) arguments
             && not (calls_back value)
             && Locals.for_all (fun id _ -> Locals.mem id free) (uses value) ->
          let local = named_local "read" Syntax.nat_type in
          bindings := (local, value) :: !bindings;
          Local local
      | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
        | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
        | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
        | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
        | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> map_strict_children lift value in
    let value = lift value in
    List.rev !bindings, value in
  let taken_apart future value =
    let free = uses value in
    List.fold_left (fun value (record : local) ->
        if not (Locals.mem record.id free) || Option.value ~default:0 (Locals.find_opt record.id future) > 0
        then value else
          let bindings, lifted = if only_selected record.id value then [], value else borrowing_calls record value in
          if not (only_selected record.id lifted) || reads record.id lifted < 2 then value
          else List.fold_right (fun (local, call) body -> Let (local, call, body)) bindings
              (take_apart record lifted)) value (selected value) in
  let rec ownership future = function[@warning "-4"]
    | Local local as value ->
        if Option.value ~default:0 (Locals.find_opt local.id future) = 0 || copy local.ty
           || List.mem local.id lent_ids then value
        else (
          if not (is_function local.ty) then
            List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables local.ty);
          Clone value)
    | Clone _ -> Internal_error.violated "a clone is never re-cloned"
    | Callback local -> if repeated local && not (shared_callback local) then Borrow (Callback local) else Callback local
    | Owned_callback local ->
        if Option.value ~default:0 (Locals.find_opt local.id future) > 0 then begin
          clone_callbacks := Locals.add local.id () !clone_callbacks;
          Clone (Callback local)
        end else Callback local
    | Borrow (Callback _) as value -> value
    (* A capture of a repeatable closure is never moved out of it, so a
       borrow of it needs no clone. *)
    | Borrow (Local local | Dereference (Local local)) as value when Locals.mem local.id !persistent -> value
    (* A value is borrowed only by a natural test, which borrows each of
       its operands for the call alone: the borrow needs no clone, and
       the value may still be moved afterwards. *)
    | Borrow (Local local | Project (Local local, _, _)) as value when not (is_function local.ty) -> value
    | Borrow value -> Borrow (ownership future value)
    | Dereference value -> Dereference (ownership future value)
    | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | List_empty as value -> value
    | Negate value -> Negate (ownership future value)
    | Convert (path, constant_safe, value) -> Convert (path, constant_safe, ownership future value)
    | Normalize_unsigned (storage, value) -> Normalize_unsigned (storage, ownership future value)
    | Word (value, operands) -> Word (value, sequence future operands)
    | Conjoin (first, second) ->
        Conjoin (ownership (maximum future (uses second)) first, ownership future second)
    | Disjoin (first, second) ->
        Disjoin (ownership (maximum future (uses second)) first, ownership future second)
    | Equal (first, second) ->
        Equal (ownership (maximum future (uses second)) first, ownership future second)
    | Conditional (condition, yes, no) ->
        let subsequent = maximum future (maximum (uses yes) (uses no)) in
        Conditional (ownership subsequent condition, branch future yes, branch future no)
    | Closure closure ->
        (* A closure that does not outlive the enclosing body, and only
           borrows a value that is used after it, captures a reference
           to the value instead of a copy, and reads through it; a
           callback it borrows so is passed on as that reference. *)
        let referenced = ref [] in
        let initializers = List.filter_map (fun (local : local) ->
            let retained = Option.value ~default:0 (Locals.find_opt local.id future) > 0 in
            let value = if is_function local.ty && Locals.mem local.id callable_names then
                (* A callback the closure passes on owned, such as to a
                   corecursive call whose result outlives the closure,
                   cannot be a borrow of the enclosing one. *)
                if (closure.escaping || owns local closure.body) && retained then begin
                  clone_callbacks := Locals.add local.id () !clone_callbacks;
                  Clone (Callback local)
                end else if retained && not (shared_callback local) then begin
                  referenced := local.id :: !referenced;
                  Borrow (Callback local)
                end else Callback local
              else if local.boxed && retained then (
                List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables local.ty);
                (* Preserve the pattern binding's Box representation in the
                   new environment; its body still projects the contents. *)
                Clone (Local {local with boxed = false}))
              else if retained && not closure.escaping && not local.boxed && not (copy local.ty)
                      && not (List.mem local.id lent_ids) && only_borrowed local.id closure.body then begin
                referenced := local.id :: !referenced;
                Borrow (Local local)
              end
              else ownership future (Local local) in
            match value with
            | Local _ | Callback _ -> None
            | (Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
              | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
              | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
              | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
              | Closure _ | Let _ | Match _ | Vector _) as value -> Some (local, value)) closure.captures in
        let retained = if closure.repeatable then List.fold_left (fun used (local : local) ->
            Locals.add local.id 1 used) Locals.empty closure.captures else Locals.empty in
        let enclosing = !persistent in
        persistent := Locals.union (fun _ () () -> Some ()) enclosing
            (Locals.map (fun _ -> ()) retained);
        let body = ownership retained closure.body in
        persistent := enclosing;
        let rec through value = match value with
          | Borrow (Local local) when List.mem local.id !referenced -> Local local
          | Borrow (Callback local) when List.mem local.id !referenced -> Callback local
          | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> map_children through value in
        let body = if !referenced = [] then body else through body in
        Closure {closure with initializers; body}
    | Box value -> Box (ownership future value)
    | Shared_callable value -> Shared_callable (ownership future value)
    | Project (value, field, local) -> Project (ownership future value, field, local)
    (* An observation borrows its value: a local or a field read in place is not moved. *)
    | Observation (value, field, cloned) ->
        let rec place = function
          | Local _ as value -> value
          | Observation (value, field, false) -> Observation (place value, field, false)
          | (Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> ownership future value in
        Observation (place value, field, cloned)
    (* A field read from a record used again later, or from a borrowed
       record, copies only that field, not the whole record. *)
    | Call (name, [Local local])
      when Option.is_some (selection name) && not local.boxed
           && (List.mem local.id lent_ids || Option.value ~default:0 (Locals.find_opt local.id future) > 0)
           && Option.is_some (record_layout local) ->
        let _, names, types = Internal_error.expected "record_layout" (record_layout local) in
        let index = Internal_error.expected "selection" (selection name) in
        let field = Internal_error.nth names index and field_type = Internal_error.nth types index in
        let read = Project (Local local, field, {id = 0; name = local.name ^ "." ^ field; ty = field_type; boxed = false}) in
        if copy field_type then read else begin
          List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables field_type);
          Clone read
        end
    | Call (name, arguments) ->
        (match hoisted arguments (fun arguments -> Call (name, arguments)) with
         | Some value -> ownership future value
         | None -> Call (name, sequence ~held:true future arguments))
    (* The callback is borrowed for the call while its arguments are
       evaluated, so an argument capturing it clones it. *)
    (* A callback receives by reference each argument it lends; an
       argument copied because the definition uses it again shows the
       callback should lend it, and the definition is lowered again. *)
    | Invoke (local, arguments) ->
        let positions = lent_positions local in
        (* A borrowed parameter is already a reference. *)
        let borrowed = function
          | Local parameter when List.mem parameter.id lent_ids -> true
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
          | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
          | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> false in
        let shown = List.mapi (fun index argument ->
            if List.mem index positions && not (borrowed argument) then Borrow argument else argument) arguments in
        (* An argument moving a local that an earlier argument lends
           would move it while the call holds the borrow. It is
           evaluated first, into a local of its own, when the
           arguments before it have no effects to reorder: source
           values are pure, so only a callback's effects have an order. *)
        let rec moving index earlier = function
          | [] -> None
          | argument :: rest ->
              let held = List.concat_map lent earlier in
              if earlier <> [] && not (List.exists effectful earlier)
                 && List.exists (fun id -> List.mem id held) (moved argument) then Some index
              else moving (index + 1) (earlier @ [argument]) rest in
        (match moving 0 [] shown with
         | Some index ->
            let taken = named_local "moved" (Internal_error.nth (fst (function_type local.ty)) index) in
            ownership future (Let (taken, Internal_error.nth arguments index, Invoke (local, List.mapi (fun position argument ->
                if position = index then Local taken else argument) arguments)))
         | None ->
            let arguments = sequence (add future (Locals.singleton local.id 1)) shown in
            if Locals.mem local.id callable_names && not (Hashtbl.mem fixed local.id) then
              List.iteri (fun index argument -> match[@warning "-4"] argument with
                  | argument when borrowed argument && not (List.mem index (lent_positions local)) ->
                      Hashtbl.replace lending local.id (List.sort_uniq compare (index :: lent_positions local));
                      found_lending := true
                  | Clone (Local copied | Project (_, _, copied)) when not (is_function copied.ty) ->
                      Hashtbl.replace lending local.id (List.sort_uniq compare (index :: lent_positions local));
                      found_lending := true
                  | _ -> ()) arguments;
            Invoke (local, arguments))
    | Invoke_value (value, arguments) ->
        let subsequent = List.fold_left (fun used argument -> add used (uses argument)) future arguments in
        Invoke_value (ownership subsequent value, sequence future arguments)
    | Construct (name, arguments) ->
        (match hoisted arguments (fun arguments -> Construct (name, arguments)) with
         | Some value -> ownership future value
         | None -> Construct (name, sequence future arguments))
    (* A fold of a borrowed array iterates it while it combines, so the
       array stays borrowed through the combining callback's calls. *)
    | Vector (Vector_fold false as operation, arguments) -> Vector (operation, sequence ~held:true future arguments)
    | Vector (operation, arguments) -> Vector (operation, sequence future arguments)
    | List_cons (head, tail, element, collection) ->
        (match sequence future [head; tail] with [head; tail] -> List_cons (head, tail, element, collection) | _ -> Internal_error.violated "sequencing keeps the number of operands")
    | List_match (value, collection, nil, head, tail, cons) ->
        let after = maximum future (maximum (uses nil) (Locals.remove head.id (Locals.remove tail.id (uses cons)))) in
        List_match (ownership after value, collection, branch future nil, head, tail, branch future cons)
    | Let (local, value, body) ->
        let subsequent = add future (Locals.remove local.id (uses body)) in
        Let (local, ownership subsequent value, branch future body)
    | Match (value, branches) ->
        let subsequent = List.fold_left (fun used (_, _, body) -> maximum used (uses body)) future branches in
        Match (ownership subsequent value, List.map (fun (name, fields, body) -> name, fields, branch future body) branches)
  and branch future value = ownership future (taken_apart future value)
  (* A call's argument lent to it stays borrowed until the call, so
     with [held] a later argument moving the same value, or the same
     callback, copies it or borrows it in turn. *)
  and sequence ?(held = false) future = function
    | [] -> []
    | argument :: rest ->
        let remaining = List.fold_left (fun used value -> add used (uses value)) future rest in
        let argument = ownership remaining argument in
        (* A call holds what an earlier argument borrows, directly or
           as a closure's reference, until it returns. *)
        let rec borrowed = function
          | Borrow (Local local | Project (Local local, _, _) | Callback local) -> [local]
          | Closure closure | Borrow (Closure closure) when not closure.escaping -> List.filter_map (function[@warning "-4"]
              | _, Borrow (Local local | Callback local) -> Some local
              | _ -> None) closure.initializers
          | Let (_, _, body) -> borrowed body
          | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
          | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
          | Shared_callable _ | Closure _ | Match _ | Vector _ -> [] in
        let borrowed = borrowed argument in
        let future = if held then List.fold_left (fun future (local : local) ->
            add future (Locals.singleton local.id 1)) future borrowed else future in
        argument :: sequence ~held future rest in
  (* A local holding an array that a bound value moves, and that its
     scope then only lends to calls reading nothing bound since, is
     read by those calls first, each into a local of its own, when the
     scope makes them whatever path it takes: making a pure call early
     costs no more than copying the array would. *)
  let rec early value = match[@warning "-4"] map_children early value with
    | Let (bound_local, bound, _) as value ->
        let outside = Locals.remove bound_local.id (uses value) in
        let rec moved_locals value = match value with
          | Local local when not (List.mem local.id lent_ids) -> [local]
          | Borrow (Local _ | Project (Local _, _, _)) | Closure _ -> []
          | Call (name, [Local _]) when Option.is_some (selection name) -> []
          | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
            | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
            | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
            | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
            | Shared_callable _ | Let _ | Match _ | Vector _) as value -> List.concat_map moved_locals (children value) in
        List.fold_left (fun value (local : local) ->
            match[@warning "-4"] value with
            | Let (bound_local, bound, body) when carries_array [] local.ty ->
                let reads = ref [] in
                let rec lift value = match value with
                  | Call (_, arguments)
                    when List.exists (function
                           | Borrow (Local lent | Project (Local lent, _, _)) -> lent.id = local.id
                           | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _
                           | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _
                           | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
                           | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _
                           | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _
                           | Match _ | Vector _ -> false) arguments
                         && not (calls_back value)
                         && Locals.for_all (fun id _ -> Locals.mem id outside) (uses value) ->
                      let read = named_local "read" Syntax.nat_type in
                      reads := (read, value) :: !reads;
                      Local read
                  | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
                    | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
                    | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _
                    | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
                    | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _) as value -> map_strict_children lift value in
                let lifted = lift body in
                if !reads = [] || Locals.mem local.id (uses lifted) then value
                else List.fold_left (fun body (read, call) -> Let (read, call, body))
                    (Let (bound_local, bound, lifted)) !reads
            | value -> value) value (moved_locals bound)
    | value -> value in
  let body = early body in
  let body = branch Locals.empty body in
  body, lent_ids, repeated
