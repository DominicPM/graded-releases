open Libsail
open Ast
open Ast_util

(* The table of register groups, when the model has one, and the group of
   each of its registers by the register's lens name. A model translated
   without a table keeps its registers in one record. *)
let table : Register_groups.t option ref = ref None
let groups : (string, Register_groups.group) Hashtbl.t = Hashtbl.create 2048

let load_groups path = table := Some (Register_groups.load path)

let group_theory_path ~record group =
  Option.bind !table (fun groups -> Register_groups.theory_path groups ~record group)

let divide registers =
  Hashtbl.reset groups;
  match !table with
  | None -> ()
  | Some table ->
      List.iter (fun (register, group) ->
        Option.iter (Hashtbl.replace groups (Naming.register register)) group)
        (Register_groups.assign table registers)

(* The containing groups of a register, from the state field to its own record. *)
let group_path lens =
  match Hashtbl.find_opt groups lens with
  | None -> []
  | Some group -> Register_groups.path group

let declare ?lens_owner registers =
  Hashtbl.reset Terms.registers;
  Hashtbl.reset Terms.register_owners;
  List.iter (fun (_, id) ->
    let lens = Naming.register (string_of_id id) in
    Naming.declare_global lens;
    List.iter (fun (group : Register_groups.group) -> Naming.declare_global (group.name ^ "_group"))
      (group_path lens);
    Hashtbl.replace Terms.registers (string_of_id id) lens;
    Option.iter (fun owner ->
        let group = Option.map (fun (group : Register_groups.group) -> group.name) (Hashtbl.find_opt groups lens) in
        Hashtbl.replace Terms.register_owners lens (owner group)) lens_owner) registers

(* Whether the last state text has lenses, which need the lens theory, and
   composes them. *)
let lenses = ref false
let composed = ref false
let vector_lengths = ref false
let partial_machine = ref false

let imports () = List.concat_map Library.owners
  ("sail" :: (if !lenses then ["lens"; "mk_lens"] else []) @
   (if !partial_machine then ["partial sail"] else []) @
   (if !composed then ["compose_lens"] else []) @
   (if !vector_lengths then ["list length"; "natural numeral"] else []))

type interface = { memory_request : typ option; fault : typ option; events : (string * typ) list;
                   boolean_queries : string list;
                   integer_choices : string list;
                   unsupported_events : (string * string) list; memory_outcomes : string list;
                   memory_v2 : bool;
                   unsupported_memory_outcomes : string list; error : typ option }

(* An outcome of Sail's concurrency interface that the model instantiates
   keeps its instantiation once rewritten, beside the specification of the
   same name that the rewrite gives it at the model's types. *)
let interface env defs =
  let declared_outcomes = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_outcome (OV_aux (OV_outcome (id, _, _), _), _) -> Some (string_of_id id)
    | _ -> None) defs in
  let declared_types = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_type (TD_aux (aux, _)) -> Some (string_of_id (id_of_type_def_aux aux))
    | _ -> None) defs in
  let outcomes = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with DEF_instantiation (IN_aux (IN_id id, _), _) -> Some (string_of_id id) | _ -> None) defs in
  let instantiated = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_val (VS_aux (VS_val_spec (TypSchm_aux (TypSchm_ts (_, Typ_aux (Typ_fn ([argument], result), _)), _), id, _), _))
      when List.mem (string_of_id id) outcomes -> Some (string_of_id id, argument, result)
    | _ -> None) defs in
  let is_memory name = List.mem name ["sail_mem_read"; "sail_mem_write"] in
  let memory_specs = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_val (VS_aux (VS_val_spec (TypSchm_aux (TypSchm_ts (quantifier, Typ_aux (Typ_fn (arguments, result), _)), _), id, _), _))
      when is_memory (string_of_id id) && List.mem (string_of_id id) outcomes ->
        Some (string_of_id id, quantifier, arguments, result)
    | _ -> None) defs in
  let option_bool = function
    | Typ_aux (Typ_app (id, [A_aux (A_typ (Typ_aux (Typ_id boolean, _)), _)]), _) ->
        string_of_id id = "option" && string_of_id boolean = "bool"
    | _ -> false in
  let memory_signature (name, argument, result) =
    let expected_request = if name = "sail_mem_read" then "Mem_read_request" else "Mem_write_request" in
    if List.mem name declared_outcomes ||
       List.exists (fun type_name -> List.mem type_name declared_types) [expected_request; "result"; "option"; "bitvector"; "bits"]
    then false else
    match argument, result with
    | Typ_aux (Typ_app (request, [A_aux (A_nexp size, _); A_aux (A_nexp _, _); A_aux (A_typ _, _);
                                  A_aux (A_typ _, _); A_aux (A_typ _, _)]), _),
      Typ_aux (Typ_app (result_id, [A_aux (A_typ success, _); A_aux (A_typ _, _)]), _)
      when string_of_id request = expected_request && string_of_id result_id = "result" ->
        if name = "sail_mem_write" then option_bool success
        else (match success with
          | Typ_aux (Typ_tuple [Typ_aux (Typ_app (bits, [A_aux (A_nexp width, _)]), _); tag], _)
            when List.mem (string_of_id bits) ["bitvector"; "bits"] && option_bool tag ->
              Ast_compare.Nexp.compare (nexp_simp width) (nexp_simp (ntimes (nint 8) size)) = 0
          | _ -> false)
    | _ -> false in
  let memory_v2_signature (name, quantifier, arguments, result) =
    let shape (Typ_aux (aux, _)) = aux in
    let named name = function Typ_id id -> string_of_id id = name | _ -> false in
    let vector width element (Typ_aux (aux, _)) = match aux with
      | Typ_app (id, [A_aux (A_nexp n, _); A_aux (A_typ typ, _)]) ->
          string_of_id id = "vector" && Ast_compare.Nexp.compare n width = 0 && element (shape typ)
      | _ -> false in
    let byte = function
      | Typ_app (id, [A_aux (A_nexp n, _)]) ->
          string_of_id id = "bitvector"
          && Option.fold ~none:false ~some:(Big_int.equal (Big_int.of_int 8)) (get_nexp_constant (nexp_simp n))
      | _ -> false in
    let layout_override =
      List.exists (fun name -> List.mem name declared_types) ["result"; "vector"; "bitvector"; "bits"] in
    let decreasing_order =
      match Type_check.Env.get_default_order_opt env with Some (Ord_aux (Ord_dec, _)) -> true | _ -> false in
    if List.mem name declared_outcomes || layout_override || not decreasing_order then None else
    match arguments, shape result with
    | ((Typ_aux (Typ_app (id, [A_aux (A_nexp n, _); A_aux (A_nexp tags, _); _; _; _]), _)) as request) :: rest,
      Typ_app (result_id, [A_aux (A_typ success, _); A_aux (A_typ fault, _)])
      when Types.is_memory_request_v2 (string_of_id id) && string_of_id result_id = "result" ->
        let sizes values tag_values = vector n byte values && vector tags (named "bool") tag_values in
        let payload = match name, rest, shape success with
          | "sail_mem_read", [], Typ_tuple [values; tag_values] -> sizes values tag_values
          | "sail_mem_write", [values; tag_values], unit -> named "unit" unit && sizes values tag_values
          | _ -> false in
        let untagged () =
          try
            let constrained = Type_check.Env.add_typquant Parse_ast.Unknown quantifier env in
            Numeric_proof.prove __POS__ constrained (nc_eq tags (nint 0))
          with Type_error.Type_error _ -> false in
        if payload && untagged () then Some (name, request, fault) else None
    | _ -> None in
  let legacy = List.filter (fun ((name, _, _) as outcome) -> is_memory name && memory_signature outcome) instantiated in
  let version_two = List.filter_map memory_v2_signature memory_specs in
  let legacy, version_two =
    (* One machine has one request type and one fault type. *)
    match legacy, version_two with
    | _ :: _, _ :: _ -> [], []
    | [], (_, request, fault) :: rest when List.exists (fun (_, other, error) ->
        let representation (Typ_aux (aux, _) as typ) = match aux with
          | Typ_app (_, _ :: _ :: parameters) -> List.map string_of_typ_arg parameters
          | _ -> [string_of_typ typ] in
        representation other <> representation request || Ast_compare.Typ.compare fault error <> 0) rest -> [], []
    | _ -> legacy, version_two in
  let memory_outcomes = List.map (fun (name, _, _) -> name) (legacy @ version_two) in
  let unsupported_memory = List.filter (fun name -> is_memory name && not (List.mem name memory_outcomes)) outcomes
    |> List.sort_uniq String.compare in
  (* The outcome leaves the width of a virtual address open, and the
     model's own requests fix it. *)
  let virtual_widths = List.sort_uniq compare (List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_val (VS_aux (VS_val_spec (TypSchm_aux (TypSchm_ts (_, Typ_aux (Typ_fn (_, result), _)), _), _, _), _)) ->
        (match result with
         | Typ_aux (Typ_app (request, [_; A_aux (A_nexp width, _); _; _; _]), _)
           when List.mem (string_of_id request) ["Mem_read_request"; "Mem_write_request"] ->
             Option.map Big_int.to_string (get_nexp_constant (nexp_simp width))
         | _ -> None)
    | _ -> None) defs) in
  let fix_virtual_width (Typ_aux (aux, l) as request) =
    match (aux, virtual_widths) with
    | Typ_app (id, [n; A_aux (A_nexp (Nexp_aux (Nexp_var _, _)), al); pa; ts; ak]), [width] ->
        Typ_aux (Typ_app (id, [n; A_aux (A_nexp (nconstant (Big_int.of_string width)), al); pa; ts; ak]), l)
    | Typ_app (_, [_; A_aux (A_nexp (Nexp_aux (Nexp_var _, _)), _); _; _; _]), _ ->
        failwith "the model's memory requests do not fix one width of a virtual address"
    | _ -> request in
  let abort (Typ_aux (aux, _)) =
    match aux with Typ_app (_, arguments) -> (match List.rev arguments with A_aux (A_typ t, _) :: _ -> Some t | _ -> None) | _ -> None in
  let error = List.find_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_type (TD_aux (TD_variant (id, _, _, _), _)) when string_of_id id = "exception" -> Some (mk_id_typ id)
    | _ -> None) defs in
  let other = List.filter (fun (name, _, _) -> not (List.mem name ["sail_mem_read"; "sail_mem_write"])) instantiated in
  { memory_request = (match version_two, legacy with
      | (_, request, _) :: _, _ -> Some request
      | [], (_, argument, _) :: _ -> Some (fix_virtual_width argument)
      | [], [] -> None);
    fault = (match version_two, legacy with
      | (_, _, fault) :: _, _ -> Some fault
      | [], (_, _, result) :: _ -> abort result
      | [], [] -> None);
    events = List.filter_map (fun (name, argument, result) -> if is_unit_typ result then Some (name, argument) else None) other;
    boolean_queries = [];
    integer_choices = [];
    unsupported_events = List.filter_map (fun (name, _, result) ->
      if is_unit_typ result then None else Some (name, "whose non-unit result is not represented by an event")) other;
    memory_outcomes;
    memory_v2 = version_two <> [];
    unsupported_memory_outcomes = unsupported_memory;
    error }

let event_names interface = List.map fst interface.events

let with_integer_choices env defs names interface =
  if names = [] then interface else
  let bodies = Hashtbl.create 32 in
  let declarations = Hashtbl.create 32 in
  List.iter (fun (DEF_aux (def, _)) ->
    match def with
    | DEF_fundef body -> Hashtbl.replace bodies (string_of_id (id_of_fundef body)) body
    | DEF_internal_mutrec functions ->
        List.iter (fun body -> Hashtbl.replace bodies (string_of_id (id_of_fundef body)) body) functions
    | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> Hashtbl.replace declarations (string_of_id id) ()
    | _ -> ()) defs;
  let rec is_unit_argument (E_aux (expression, _)) =
    match expression with
    | E_typ (_, inner) -> is_unit_argument inner
    | E_lit (L_aux (L_unit, _)) -> true
    | _ -> false in
  let rec is_unit_pattern (P_aux (pattern, _)) =
    match pattern with
    | P_typ (_, inner) -> is_unit_pattern inner
    | P_lit (L_aux (L_unit, _)) -> true
    | _ -> false in
  let rec is_unknown seen name =
    if name = "undefined_int" then
      not (Hashtbl.mem declarations name || Hashtbl.mem bodies name)
    else if List.mem name seen then false
    else match Hashtbl.find_opt bodies name with
    | Some (FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (_, Pat_aux (Pat_exp (pattern, body), _)), _)]), _))
      when is_unit_pattern pattern ->
        let rec forwards (E_aux (expression, _)) =
          match expression with
          | E_typ (_, inner) | E_internal_return inner -> forwards inner
          | E_app (id, [argument]) when is_unit_argument argument ->
              is_unknown (name :: seen) (string_of_id id)
          | _ -> false in
        forwards body
    | _ -> false in
  let choice name =
    let id = mk_id name in
    let integer_result =
      Type_check.Env.has_val_spec id env &&
      (match Type_check.Env.get_val_spec id env with
       | quantifier, Typ_aux (Typ_fn ([argument], result), _) ->
           quant_split quantifier = ([], []) && is_unit_typ argument &&
           Ast_compare.Typ.compare (Type_check.Env.expand_synonyms env result) int_typ = 0
       | _ -> false) in
    if not (integer_result && Hashtbl.mem bodies name && is_unknown [] name)
       || List.mem_assoc name interface.events then
      failwith ("--graded-implementation-integers: " ^ name ^
                " must be a distinct nullary function that only returns an unspecified integer");
    name, unit_typ in
  { interface with events = interface.events @ List.map choice names; integer_choices = names }

let with_external_operations env defs ~events ~queries interface =
  if events = [] && queries = [] then interface else
  let implemented = List.concat_map (fun (DEF_aux (def, _)) ->
    let names bodies = List.map (fun body -> string_of_id (id_of_fundef body)) bodies in
    match def with
    | DEF_fundef body -> names [body]
    | DEF_internal_mutrec bodies -> names bodies
    | _ -> []) defs in
  let operation ~query name =
    let id = mk_id name in
    let flag = if query then "--graded-external-queries" else "--graded-external-events" in
    let reject reason = failwith (flag ^ ": " ^ name ^ " " ^ reason) in
    if List.mem name implemented || List.mem_assoc name interface.events
       || List.mem name interface.memory_outcomes then
      reject "already has a model implementation or outcome";
    if List.mem name events && List.mem name queries then
      reject "was also selected as the other kind of platform operation";
    let open Type_check.Env in
    if not (has_val_spec id env && is_extern id env "lem") then
      reject "must be declared as a Sail external with a Lem binding";
    if not query && is_pure_extern id env then reject "must be impure";
    let valid_result result =
      if query then Ast_compare.Typ.compare (expand_synonyms env result) bool_typ = 0
      else is_unit_typ result in
    match get_val_spec id env with
    | _, Typ_aux (Typ_fn (arguments, result), _) when valid_result result ->
        let payload = match arguments with
          | [] -> unit_typ
          | [argument] -> argument
          | arguments -> mk_typ (Typ_tuple arguments) in
        (* The payload check below permits refinements whose indices erase,
           but refuses widths or type arguments that escape into the event. *)
        name, payload
    | _ -> reject (if query then "must return bool" else "must return unit") in
  { interface with
    events = interface.events @ List.map (operation ~query:false) events @ List.map (operation ~query:true) queries;
    boolean_queries = queries }

let check_events ~declared interface =
  let events, refused = List.partition_map (fun ((name, payload) as event) ->
    try Types.check_closed ~declared payload; Stdlib.Either.Left event
    with Types.Unsupported reason | Naming.Unnamed reason ->
      Stdlib.Either.Right (name, "whose event payload cannot be translated: " ^ reason)) interface.events in
  { interface with events; unsupported_events = interface.unsupported_events @ refused }

let events ~external_events interface =
  match interface.events with
  | [] -> None
  | events ->
      let constructor (name, payload) =
        let head = Naming.constructor_of name in
        match payload with
        | Typ_aux (Typ_id unit, _) when string_of_id unit = "unit" -> head
        | payload -> head ^ " " ^ Types.typ ~atomic:true payload in
      let constructors = String.concat " |\n" (List.map (fun ((name, _) as event) ->
        Documentation.member ~indent:2 ("event." ^ name) ^ "  " ^ constructor event) events) in
      let deriving = Types.deriving_equality "event" (Types.payload_equality_roles (List.map snd events)) in
      let external_docs =
        (if external_events then "/// Selected external operations also report their arguments as events.\n" else "")
        ^ (if interface.boolean_queries <> [] then
            "/// Boolean queries carry the operation's arguments to the platform.\n" else "")
        ^ (if interface.integer_choices <> [] then
            "/// Named integer choices identify which implementation value the model requests.\n" else "") in
      Some
        ("/// The architectural events that the specification reports to its environment:\n\
          /// one for each unit-valued outcome of Sail's concurrency interface that it\n\
          /// instantiates, other than the memory accesses.\n" ^ external_docs ^
          "data event =\n" ^ constructors ^ deriving)

(* The registers whose names and types translate, each with its
   documentation. *)
let translatable registers =
  Types.reset_widths ();
  List.map (fun (typ, id) ->
    match (Naming.register (string_of_id id), Types.typ typ) with
    | exception (Naming.Unnamed reason | Types.Unsupported reason) ->
        prerr_endline (Printf.sprintf "sail_to_graded: register %s left out: %s" (string_of_id id) reason);
        (typ, id), Error reason
    | _ -> (typ, id), Ok ()) registers

type state_section =
  | State_core
  | Register_record of string
  | Vector_lengths
  | Group_lenses
  | Register_lenses of string option

let possible_sections () =
  let names = match !table with
    | None -> []
    | Some table -> List.map (fun (group : Register_groups.group) -> group.name) (Register_groups.groups table) in
  [State_core; Vector_lengths; Group_lenses; Register_lenses None] @
  List.concat_map (fun name -> [Register_record name; Register_lenses (Some name)]) names

type model_type = Sail_type of string | Event_type

type state_fragment = {
  section : state_section;
  dependencies : state_section list;
  imports : string list;
  model_types : model_type list;
  text : string;
}

let capture ~section ~dependencies ~roles ~model_types render =
  Types.restart_imports ();
  let text, source_types = Types.with_model_type_references render in
  let imports = List.concat_map Library.owners roles @ Types.imports_here () in
  let model_types = model_types @ List.map (fun name -> Sail_type name) source_types in
  {section; dependencies = List.sort_uniq compare dependencies;
   imports = List.sort_uniq String.compare imports; model_types; text}

let state_namespace text =
  let indent line = if line = "" then line else "  " ^ line in
  "namespace State where\n\n"
  ^ String.concat "\n" (List.map indent (String.split_on_char '\n' text)) ^ "\n\nend"

type state_group = {
  group : Register_groups.group;
  members : (typ * id * string) list;
  children : state_group list;
}

let render_state ~partial env interface registers =
  Types.reset_widths ();
  partial_machine := partial;
  let registers = List.map (fun (typ, id) -> (typ, id, string_of_id id)) registers in
  lenses := registers <> [];
  let fixed_vectors = List.filter_map (fun (typ, id, _) ->
    let Typ_aux (aux, _) = Type_check.Env.expand_synonyms env typ in
    match aux with
    | Typ_app (vector, [A_aux (A_nexp width, _); A_aux (A_typ _, _)]) when string_of_id vector = "vector" ->
        Option.map (fun size -> (Naming.register (string_of_id id), Big_int.to_string size))
          (get_nexp_constant (nexp_simp width))
    | _ -> None) registers in
  vector_lengths := fixed_vectors <> [];
  let field (typ, id, sail) = Documentation.member ~indent:2 sail ^ "  " ^ Naming.register (string_of_id id) ^ " : " ^ Types.typ typ in
  (* Retain the groups reached by the translated registers, in table order.
     A sliced model need not retain every subgroup of the source model. *)
  let group_of_register (_, id, _) = Hashtbl.find_opt groups (Naming.register (string_of_id id)) in
  let by_group = match !table with
    | None -> []
    | Some table ->
        let declared = Register_groups.groups table in
        let rec children parent =
          List.filter_map (fun (group : Register_groups.group) ->
              if group.parent <> parent then None
              else
                let members = List.filter (fun register -> group_of_register register = Some group) registers in
                let children = children (Some group) in
                if members = [] && children = [] then None
                else Some {group; members; children}) declared in
        children None in
  let group_field snake = snake ^ "_group" and group_type snake = snake ^ "_registers" in
  composed := by_group <> [];
  let child_field qualifier {group; _} =
    "  " ^ group_field group.name ^ " : " ^ qualifier ^ group_type group.name in
  let rec record_pieces {group; members; children} =
    let render qualifier () =
      let fields = List.map field members @ List.map (child_field qualifier) children in
      Documentation.docstring group.documentation ^ "structure " ^ group_type group.name ^ " =\n"
      ^ String.concat ",\n" fields in
    let own = capture ~section:(Register_record group.name)
        ~dependencies:(List.map (fun child -> Register_record child.group.name) children)
        ~roles:[] ~model_types:[] (render "State.") in
    List.concat_map record_pieces children @ [render "" (), own] in
  let record_texts, records = List.split (List.concat_map record_pieces by_group) in
  (* A structure has at least one field, so a model without registers has
     the state [unit]. *)
  let root, invariant, state =
    match registers with
    | [] -> None, None, "unit"
    | registers ->
        (let fields = List.map (fun (_, id, _) -> Naming.register (string_of_id id)) registers in
         let rec group_names {group; children; _} =
           let names = [group_field group.name; group_type group.name] in
           List.iter (fun taken ->
               if List.mem taken fields then
                 failwith (Printf.sprintf "the group %s has the name %s of a register's lens" group.name taken)) names;
           names @ List.concat_map group_names children in
         let names = fields @ List.concat_map group_names by_group in
         let rec name n =
           let candidate = if n = 0 then "vector_lengths" else "vector_lengths_" ^ string_of_int n in
           if List.mem candidate names || List.mem candidate (List.map (fun f -> "with_" ^ f) names)
           then name (n + 1) else candidate in
         let rec variable n =
           let candidate = if n = 0 then "s" else "s_" ^ string_of_int n in
           if List.mem candidate names || candidate = Library.name "list length"
           then variable (n + 1) else candidate in
         let projection qualifier field state =
           let record = List.fold_left (fun record (group : Register_groups.group) ->
               "(" ^ qualifier ^ group_field group.name ^ " " ^ record ^ ")") state (group_path field) in
           qualifier ^ field ^ " " ^ record in
         let invariant = match fixed_vectors with
           | [] -> None
           | vectors ->
               let predicate = name 0 and state = variable 0 in
               let groups = List.concat_map (fun (field, _) ->
                   List.map (fun (group : Register_groups.group) -> Register_record group.name) (group_path field)) vectors in
               let render qualifier () =
                 "/// Lengths of the translated concretely sized vector registers; this does not\n\
                  /// constrain nested vectors or the initial values of registers.\n\
                  def " ^ predicate ^ " : " ^ qualifier ^ "state → prop where\n  " ^ predicate ^ " " ^ state ^ " =\n    " ^
                 String.concat " ∧\n    " (List.map (fun (field, size) ->
                   Library.name "list length" ^ " (" ^ projection qualifier field state ^ ") = " ^ size) vectors) in
               let fragment = capture ~section:Vector_lengths ~dependencies:(State_core :: groups)
                   ~roles:["list length"; "natural numeral"] ~model_types:[] (render "State.") in
               Some (render "" (), fragment) in
         let direct = List.filter (fun register -> Option.is_none (group_of_register register)) registers in
         let layout =
           match direct, by_group with
           | _, [] -> "one field for each"
           | [], _ -> "one record for each group of them"
           | _ -> "in direct fields and grouped records" in
         let dependencies = List.map (fun g -> Register_record g.group.name) by_group in
         let render qualifier () =
           let state_fields = List.map field direct @ List.map (child_field qualifier) by_group in
           "/// The registers of the machine, " ^ layout ^ ".\nstructure state =\n"
           ^ String.concat ",\n" state_fields in
         let root = capture ~section:State_core ~dependencies ~roles:[] ~model_types:[] (render "State.") in
         Some (render "" (), root), invariant, "State.state") in
  (* The memory requests, events, faults and exceptions of the model's
     interface with its environment; a model without one of them makes no
     request of that kind, throws no exception or reports no fault. *)
  let part = function Some t -> Types.typ ~atomic:true t | None -> "unit" in
  (* An equation [head = words], on one line when it fits within the line
     width, and otherwise with the words filling the lines after it, each
     indented by [indent]. *)
  let equation ~indent head words =
    let single = indent ^ head ^ " = " ^ String.concat " " words in
    if Graded.length single <= Graded.line_width then single
    else begin
      let margin = indent ^ "  " in
      String.concat "\n"
        ((indent ^ head ^ " =") :: Graded.fill_words ~first:margin ~margin:(margin ^ "  ") words)
    end in
  let roles = if partial then ["sail"; "partial sail"] else ["sail"] in
  let model_types = if interface.events = [] then [] else [Event_type] in
  let machines = capture ~section:State_core ~dependencies:[] ~roles ~model_types (fun () ->
      let machine_arguments = [state; part interface.memory_request;
        (if interface.events = [] then "unit" else "event"); part interface.fault;
        part interface.error; "α"] in
      let machine =
        "/// A computation of the specification: a Sail computation over the machine's\n\
         /// registers, its memory requests, events and faults, throwing its exceptions.\n"
        ^ equation ~indent:"" "alias machine α"
            (Library.name "sail" :: machine_arguments) in
      if partial then
        machine ^ "\n\n/// A computation of the specification whose control flow may continue indefinitely.\n"
        ^ equation ~indent:"" "alias partial_machine α"
            (Library.name "partial sail" :: machine_arguments)
      else machine) in
  let projection_lens field = [Library.name "mk_lens"; "State." ^ field; "State.with_" ^ field] in
  let composed_lens (group : Register_groups.group) field =
    [Library.name "compose_lens"; group_field group.name; "(" ^ String.concat " " (projection_lens field) ^ ")"] in
  let rec group_lenses {group; children; _} =
    let field = group_field group.name in
    let definition = match group.parent with
      | None -> projection_lens field
      | Some parent -> composed_lens parent field in
    let lens =
      "/// The lens of the registers of the group `" ^ group.name ^ "` in the machine state.\n"
      ^ Graded.declaration_head "def" field (Library.name "lens" ^ " State.state State." ^ group_type group.name)
      ^ equation ~indent:"  " field definition in
    lens :: List.concat_map group_lenses children in
  let lenses = List.map (fun ((typ, id, sail) as register) ->
      let name = Naming.register (string_of_id id) in
      let group = group_of_register register in
      let roles = ["lens"; "mk_lens"] @ if Option.is_some group then ["compose_lens"] else [] in
      let section, dependencies = match group with
        | None -> Register_lenses None, [State_core]
        | Some group -> Register_lenses (Some group.name), [State_core; Register_record group.name; Group_lenses] in
      capture ~section ~dependencies ~roles ~model_types:[] (fun () ->
          let definition = match group with
            | None -> projection_lens name
            | Some group -> composed_lens group name in
          Documentation.block sail
          ^ Graded.declaration_head "def" name (Library.name "lens" ^ " State.state " ^ Types.typ ~atomic:true typ)
          ^ equation ~indent:"  " name definition)) registers in
  let groups = if by_group = [] then None else
      let roles = ["lens"; "mk_lens"] @
                  if List.exists (fun group -> group.children <> []) by_group then ["compose_lens"] else [] in
      Some (capture ~section:Group_lenses ~dependencies:(State_core :: List.map (fun part -> part.section) records)
          ~roles ~model_types:[] (fun () -> String.concat "\n\n" (List.concat_map group_lenses by_group))) in
  let combine section pieces =
    let collect pick = List.concat_map pick pieces |> List.sort_uniq compare in
    {section; dependencies = collect (fun part -> part.dependencies);
     imports = collect (fun part -> part.imports); model_types = collect (fun part -> part.model_types);
     text = String.concat "\n\n" (List.map (fun part -> part.text) pieces)} in
  let in_namespace part = {part with text = state_namespace part.text} in
  let structure = match root with
    | None -> []
    | Some (root, _) -> [state_namespace (String.concat "\n\n"
          (record_texts @ [root] @ List.map fst (Option.to_list invariant)))] in
  let text = String.concat "\n\n"
      (structure @ [machines.text] @ List.map (fun part -> part.text) (Option.to_list groups @ lenses)) in
  let core = combine State_core (List.map (fun (_, part) -> in_namespace part) (Option.to_list root) @ [machines]) in
  let lens_sections = List.map (fun part -> part.section) lenses |> List.sort_uniq compare in
  let lens_fragments = List.map (fun section ->
      combine section (List.filter (fun part -> part.section = section) lenses)) lens_sections in
  let fragments = List.map in_namespace records @ [core]
                  @ List.map (fun (_, part) -> in_namespace part) (Option.to_list invariant)
                  @ Option.to_list groups @ lens_fragments in
  text, fragments

let text ~partial env interface registers = fst (render_state ~partial env interface registers)
let fragments ~partial env interface registers = snd (render_state ~partial env interface registers)
