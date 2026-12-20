open Libsail
open Ast
open Ast_util

(* The front end of the translation: the Sail rewrites that prepare a model, the capture of the
   rewritten model, its source manifest, and the saving and loading of it. Everything that
   decides what a saved model contains is in this module, in Bitfield_getter and in
   Constant_arithmetic; the digest of their sources, [Front_digest.value], is the only
   identity of this plugin that a saved model records, so that the back end that translates
   a model can change without the model being checked and rewritten again. *)

let rewrites =
  let open Rewrites in
  [ ("move_termination_measures", []); ("instantiate_outcomes", [String_arg "lem"; Bool_arg true]);
    ("realize_mappings", []); ("remove_vector_subrange_pats", []); ("remove_duplicate_valspecs", []);
    ("toplevel_string_append", []); ("pat_string_append", []); ("mapping_patterns", []);
    ("undefined", [Bool_arg false]); ("remove_not_pats", []); ("remove_impossible_int_cases", []);
    ("tuple_assignments", []); ("vector_concat_assignments", []); ("simple_assignments", []);
    ("remove_vector_concat", []); ("remove_bitvector_pats", []); ("remove_numeral_pats", []);
    ("pattern_literals", [Literal_arg "lem"]); ("recheck_defs", []); ("guarded_pats", []);
    ("nexp_ids", []); ("split", [String_arg "execute"]); ("remove_bitfield_records", []);
    ("recheck_defs", []); ("top_sort_defs", []); ("const_prop_mutrec", [String_arg "lem"]);
    ("exp_lift_assign", []); ("early_return", []); ("recheck_defs", []);
    ("merge_function_clauses", []); ("recheck_defs", []); ("rewrite_explicit_measure", []);
    ("rewrite_loops_with_escape_effect", []); ("recheck_defs", []); ("infer_effects", [Bool_arg true]);
    ("attach_effects", []); ("remove_blocks", []); ("attach_effects", []); ("letbind_effects", []);
    ("remove_e_assign", []); ("attach_effects", []); ("internal_lets", []);
    ("remove_superfluous_letbinds", []); ("remove_superfluous_returns", []);
    ("merge_function_clauses", []); ("bit_lists_to_lits", []); ("recheck_defs", []);
    ("attach_effects", []) ]

(* Sail 0.20.3's explicit-measure pass renames every intra-group call,
   but creates helpers only for members with measures. Preserve a mixed
   group unchanged: its recursion is still visible to the translation gate.
   In particular, do not invent a measure or reset fuel at an unmeasured
   call, either of which would change the source's termination contract. *)
let preserve_partial_measures rewrite ctx effects env (ast : Type_check.typed_ast) =
  let preserved = Hashtbl.create 16 in
  let measured (FD_aux (FD_function (Rec_aux (kind, _), _, _), _)) =
    match kind with Rec_measure _ -> true | _ -> false in
  let defs = List.map (function
    | DEF_aux (DEF_internal_mutrec functions, annotation)
        when List.exists measured functions && not (List.for_all measured functions) ->
        let functions = List.map (fun (FD_aux (FD_function (recursion, typ, clauses), ann) as definition) ->
          Hashtbl.add preserved (string_of_id (id_of_fundef definition)) definition;
          let Rec_aux (_, loc) = recursion in
          FD_aux (FD_function (Rec_aux (Rec_rec, loc), typ, clauses), ann)) functions in
        DEF_aux (DEF_internal_mutrec functions, annotation)
    | definition -> definition) ast.defs in
  let ctx, (ast : Type_check.typed_ast), effects, env = rewrite ctx effects env { ast with defs } in
  let restore definition =
    match Hashtbl.find_opt preserved (string_of_id (id_of_fundef definition)) with
    | Some original -> original
    | None -> definition in
  let defs = List.map (function
    | DEF_aux (DEF_internal_mutrec functions, annotation) ->
        DEF_aux (DEF_internal_mutrec (List.map restore functions), annotation)
    | definition -> definition) ast.defs in
  ctx, { ast with defs }, effects, env

let prepare (state : Interactive.State.istate) =
  let sequence = Rewrites.instantiate_rewrites rewrites |> List.map (fun (name, rewrite) ->
    name, if name = "rewrite_explicit_measure" then preserve_partial_measures rewrite else rewrite) in
  let ctx, ast, effect_info, env =
    Rewrites.rewrite state.ctx state.effect_info state.env sequence state.ast in
  { state with ctx; ast; effect_info; env }

(* A real source location, excluding virtual and rewrite-generated locations.
   Model declarations and selected Sail-library definitions use their original
   files for provenance. *)
let file_at location =
  let rec written = function
    | Parse_ast.Range (start, _) -> Some start.Sail_file.Position.pos_fname
    | Parse_ast.Unique (_, l) -> written l
    | Parse_ast.Hint (_, _, l) -> written l
    | Parse_ast.Generated _ | Parse_ast.Unknown -> None in
  match written location with
  | None -> None
  | Some handle ->
      let path = Sail_file.to_path handle in
      let name = Sail_file.Path.to_string path in
      if Sail_file.Path.is_virtual path then None else Some name

let written_file definition = file_at (def_loc definition)

let rec generated_origin = function
  | Parse_ast.Generated l | Parse_ast.Unique (_, l) | Parse_ast.Hint (_, _, l) ->
      generated_origin l
  | l -> l

let model_file sail_directory definition =
  match written_file definition with
  | Some name when not (String.starts_with ~prefix:(Filename.concat sail_directory "lib") name) -> Some name
  | _ -> None


(* Retain the source-ordered slices of each bitfield field. The rewrites
   turn bitfields into word abbreviations, so these slices are recovered from
   Sail's generated getters before rewriting. Adjacent slices are combined. *)
let layouts : (string, (string * (int * int) list) list) Hashtbl.t = Hashtbl.create 256
let layout_errors : (string, string) Hashtbl.t = Hashtbl.create 256

let rec constant (E_aux (exp, _) as expression) =
  let position n = Constant_arithmetic.nonnegative_int (Big_int.to_string n) in
  match exp with
  | E_sizeof n ->
      let expanded = Type_check.destruct_atom_nexp (Type_check.env_of expression) (atom_typ n) in
      Option.bind expanded (fun n -> Option.bind (get_nexp_constant (nexp_simp n)) position)
  | E_lit (L_aux (L_num k, _)) -> position k
  | E_app (id, arguments)
      when List.mem (string_of_id id) ["sub_atom"; "add_atom"; "mult_atom"]
        && List.for_all (fun argument -> Option.is_some (constant argument)) arguments ->
      Option.bind (Type_check.destruct_atom_nexp (Type_check.env_of expression) (Type_check.typ_of expression))
        (fun n -> Option.bind (get_nexp_constant (nexp_simp n)) position)
  | _ -> None

let rec slice argument (E_aux (exp, _)) =
  let rec source (E_aux (aux, _)) = match aux with
    | E_typ (_, inner) -> source inner
    | E_field (E_aux (E_id id, _), field) ->
        Ast_compare.Id.compare id argument = 0 && string_of_id field = "bits"
    | _ -> false in
  match exp with
  | E_app (f, [upper; lower]) when string_of_id f = "bitvector_concat" ->
      (match (slice argument upper, slice argument lower) with
       | Some left, Some right -> Some (left @ right)
       | _ -> None)
  | E_app (f, [word; high; low]) when string_of_id f = "subrange_bits" && source word ->
      (match (constant high, constant low) with
       | Some h, Some l when h >= l -> Some [(h, l)]
       | _ -> None)
  | E_typ (_, inner) -> slice argument inner
  | E_block [inner] -> slice argument inner
  | _ -> None

let remember_layouts (ast : Type_check.typed_ast) _ env =
  Hashtbl.reset layouts;
  Hashtbl.reset layout_errors;
  Progress.report "before rewrites";
  let bitfields = List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_type (TD_aux (aux, _)) when Type_check.Env.is_bitfield (id_of_type_def_aux aux) env ->
        Some (string_of_id (id_of_type_def_aux aux))
    | _ -> None) ast.defs in
  (* Even when a getter body is absent, Sail's generated getter, setter and
     updater specifications independently name its field. *)
  let expected = Hashtbl.create 256 and seen = Hashtbl.create 256 in
  let field_of kind name =
    if not (String.starts_with ~prefix:("_" ^ kind ^ "_") name) then None else
    let owner = List.fold_left (fun found owner ->
      let prefix = "_" ^ kind ^ "_" ^ owner ^ "_" in
      if String.starts_with ~prefix name &&
         (match found with None -> true | Some previous -> String.length owner > String.length previous)
      then Some owner else found) None bitfields in
    Option.map (fun owner ->
      let prefix = "_" ^ kind ^ "_" ^ owner ^ "_" in
      (owner, String.sub name (String.length prefix) (String.length name - String.length prefix))) owner in
  let expect name =
    List.iter (fun kind -> match field_of kind name with
      | Some (owner, field) when field <> "bits" -> Hashtbl.replace expected (owner, field) ()
      | _ -> ()) ["get"; "set"; "update"] in
  let remember_getter fundef =
    let name = string_of_id (id_of_fundef fundef) in
    expect name;
    match field_of "get" name with
    | None -> ()
    | Some (owner, field) when field <> "bits" ->
        Hashtbl.replace seen (owner, field) ();
        let ranges = Option.bind (Bitfield_getter.argument_body fundef) (fun (argument, body) -> slice argument body) in
        (match ranges with
         | Some bounds ->
             let bounds = List.fold_right (fun (high, low) rest ->
               match rest with
               | (next_high, next_low) :: tail when next_high < max_int && low = next_high + 1 -> (high, next_low) :: tail
               | _ -> (high, low) :: rest) bounds [] in
             let known = Option.value ~default:[] (Hashtbl.find_opt layouts owner) in
             Hashtbl.replace layouts owner ((field, bounds) :: known)
         | None -> Hashtbl.replace layout_errors owner
             ("bitfield " ^ field ^ " has an unsupported getter or range"))
    | Some _ -> () in
  List.iter (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> expect (string_of_id id)
    | DEF_fundef fundef -> remember_getter fundef
    | DEF_internal_mutrec fundefs -> List.iter remember_getter fundefs
    | _ -> ()) ast.defs;
  let missing = Hashtbl.fold (fun key () all -> if Hashtbl.mem seen key then all else key :: all) expected [] in
  List.iter (fun (owner, field) ->
    Hashtbl.replace layout_errors owner ("bitfield " ^ field ^ " has no supported getter")) (List.sort compare missing)

let layout id = Hashtbl.find_opt layouts (string_of_id id)
let layout_error id = Hashtbl.find_opt layout_errors (string_of_id id)


(* A rewritten model: its definitions written in the model, each with
   the file it was written in, the type environment, Sail's side-effect
   information, which says which functions declared without a body are
   pure, and the bitfield layouts. Source positions are kept only as file
   names, since Sail's own file table does not survive a save. *)
type model = {
  definitions : ((Type_check.tannot, Type_check.env) def * string) list;
  environment : Type_check.env;
  effects : Effects.side_effect_info;
  bitfields : (string * (string * (int * int) list) list) list;
  bitfield_errors : (string * string) list;
}

(* The model's definitions, each with its file. Besides the definitions
   written in the model, Sail's type checker generates for each record
   type [R] the function [undefined_R], which builds an UNKNOWN record
   from an UNKNOWN value of each field; it is kept, with the file of its
   record, so that an UNKNOWN record is built as Sail's own backends
   build it. Referenced default enum-to-number conversions are retained
   after their bodies are checked against their enum, while UNKNOWN
   enumeration values use the library's choice ({!Types.type_def}). *)
let model_of_state (state : Interactive.State.istate) =
  let sail_directory = Reporting.get_sail_dir state.default_sail_dir in
  (* Preserve the model's source locations for grouped members and for
     checked copies produced by constant propagation. Sail can wrap the
     copied declaration's call site and clause locations in Generated. *)
  let keep_origin annotation (FD_aux (FD_function (_, _, clauses), (loc, _)) as fundef) =
    (* Descattering gives the function a generated location wrapping the
       source position. Grouping and explicit measure rewriting can then
       replace the outer definition location with that generated location. *)
    let outer = def_loc (DEF_aux (DEF_fundef fundef, annotation)) in
    let clause_locations =
      List.map (fun (FCL_aux (_, (clause, _))) -> generated_origin clause.loc) clauses in
    let locations = loc :: outer :: generated_origin loc :: clause_locations @ [generated_origin outer] in
    let loc = Option.value ~default:loc (List.find_opt (fun location -> file_at location <> None) locations) in
    DEF_aux (DEF_fundef fundef, { annotation with loc }) in
  let definitions = List.concat_map (fun (DEF_aux (definition, annotation) as original) ->
    match definition with
    | DEF_internal_mutrec fundefs -> List.map (keep_origin annotation) fundefs
    | DEF_fundef fundef when written_file original = None -> [keep_origin annotation fundef]
    | _ -> [original]) state.ast.defs in
  let written = List.filter_map (fun definition ->
    Option.map (fun file -> (definition, file)) (model_file sail_directory definition)) definitions in
  let records = Hashtbl.create 64 in
  List.iter (fun (DEF_aux (definition, _), file) ->
    match definition with
    | DEF_type (TD_aux (TD_record (id, _, _, _), _)) -> Hashtbl.replace records ("undefined_" ^ string_of_id id) file
    | _ -> ()) written;
  (* Rewrites may erase generated locations. Retain an enum conversion only
     after checking its entire rewritten body against the enum's constructor
     order; a model-written declaration is handled by the ordinary path. *)
  let enum_conversions = Hashtbl.create 64 in
  List.iter (fun (DEF_aux (definition, _), file) ->
    match definition with
    | DEF_type (TD_aux (TD_enum (id, members, _), _)) ->
        Hashtbl.replace enum_conversions ("num_of_" ^ string_of_id id) (members, file)
    | _ -> ()) written;
  let conversion_bodies = Hashtbl.create 64 in
  let graph = Callgraph.graph_of_ast { Ast_defs.defs = List.map fst written; comments = [] } in
  (* Retain reachable, checked source definitions from library families
     whose bodies the translator uses. This includes the generated functions
     of hexadecimal and assembly mappings, the definitions used to classify floats and
     the common concurrency interface's marker wrappers. *)
  let library = Filename.concat sail_directory "lib" in
  let hexadecimal = Filename.concat library "hex_bits.sail" in
  let signed_hexadecimal = Filename.concat library "hex_bits_signed.sail" in
  let decimal = Filename.concat library "dec_bits.sail" in
  let mappings = Filename.concat library "mapping.sail" in
  let floating_point = Filename.concat library "float/" in
  let concurrency_common = Filename.concat library "concurrency_interface/common.sail" in
  let source_library file =
    file = hexadecimal || file = signed_hexadecimal || file = decimal
    || file = mappings || file = concurrency_common
    || String.starts_with ~prefix:floating_point file in
  let library_defs = List.filter (fun definition ->
    Option.fold ~none:false ~some:source_library (written_file definition)) definitions in
  let library_defs = match library_defs with
    | [] -> []
    | _ ->
        let ast = { Ast_defs.defs = List.map fst written @ library_defs; comments = [] } in
        let roots = Callgraph.NodeSet.of_list (Callgraph.G.nodes graph) in
        let reachable = Callgraph.G.prune roots Callgraph.NodeSet.empty (Callgraph.graph_of_ast ast) in
        (Callgraph.filter_ast Callgraph.NodeSet.empty reachable ast).defs in
  let referenced = List.fold_left (fun set node ->
    List.fold_left (fun set child -> Callgraph.NodeSet.add child set) set (Callgraph.G.children graph node))
      Callgraph.NodeSet.empty (Callgraph.G.nodes graph) in
  let rec strip (E_aux (aux, _) as exp) = match aux with
    | E_typ (_, e) | E_internal_return e | E_block [e] -> strip e
    | _ -> exp in
  List.iter (fun (DEF_aux (definition, _) as whole) ->
    match definition with
    | DEF_fundef (FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (P_aux (P_id argument, _), body), _)), _)]), _))
      when model_file sail_directory whole = None
           && Callgraph.NodeSet.mem (Callgraph.Function id) referenced ->
        let name = string_of_id id in
        (match Hashtbl.find_opt enum_conversions name, strip body with
         | Some (members, file), E_aux (E_match (E_aux (E_id actual, _), arms), _)
           when Ast_compare.Id.compare argument actual = 0 && List.length members = List.length arms ->
             let matches n ((member, _), Pat_aux (arm, _)) =
               match arm with
               | Pat_exp (P_aux (P_id pattern, _), E_aux (E_lit (L_aux (L_num number, _)), _)) ->
                   Ast_compare.Id.compare member pattern = 0 && Big_int.equal number (Big_int.of_int n)
               | _ -> false in
             if List.for_all Fun.id (List.mapi matches (List.combine members arms)) then
               Hashtbl.replace conversion_bodies name file
         | _ -> ())
    | _ -> ()) definitions;
  (* Retain the original source-backed definitions of referenced Sail-library
     functions whose checked body is a literal unit. They remain ordinary
     functions: their complete argument patterns and guards are translated,
     and calls still evaluate all arguments. External-only variants have no
     body to retain. *)
  let library_unit_bodies = Hashtbl.create 16 in
  List.iter (fun (DEF_aux (definition, _) as whole) ->
    match definition, written_file whole with
    | DEF_fundef (FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (_, body), _)), _)]), _)), Some file
      when model_file sail_directory whole = None
           && String.starts_with ~prefix:(Filename.concat sail_directory "lib") file
           && Callgraph.NodeSet.mem (Callgraph.Function id) referenced ->
        (match strip body with
         | E_aux (E_lit (L_aux (L_unit, _)), _) -> Hashtbl.replace library_unit_bodies (string_of_id id) file
         | _ -> ())
    | _ -> ()) definitions;
  let generated_file (DEF_aux (definition, _) as whole) =
    let name =
      match definition with
      | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> Some (string_of_id id)
      | DEF_fundef fundef -> Some (string_of_id (id_of_fundef fundef))
      | _ -> None in
    if model_file sail_directory whole <> None then None
    else match Option.bind name (Hashtbl.find_opt records) with
      | Some file -> Some file
      | None -> (match Option.bind name (Hashtbl.find_opt conversion_bodies) with
          | Some file -> Some file
          | None -> Option.bind name (Hashtbl.find_opt library_unit_bodies)) in
  let definitions = List.filter_map (fun definition ->
    match model_file sail_directory definition with
    | Some file -> Some (definition, file)
    | None ->
        let file = if List.memq definition library_defs then written_file definition else generated_file definition in
        Option.map (fun file -> (definition, file)) file) definitions in
  { definitions; environment = state.env; effects = state.effect_info;
    bitfields = List.sort compare (Hashtbl.fold (fun owner fields all -> (owner, fields) :: all) layouts []);
    bitfield_errors = List.sort compare (Hashtbl.fold (fun owner reason all -> (owner, reason) :: all) layout_errors []) }


let restore_layouts model =
  Hashtbl.reset layouts;
  Hashtbl.reset layout_errors;
  List.iter (fun (owner, fields) -> Hashtbl.replace layouts owner fields) model.bitfields;
  List.iter (fun (owner, reason) -> Hashtbl.replace layout_errors owner reason) model.bitfield_errors

(* A saved model, after the digests of the sail executable, of the other
   plugins that rewrote it, of the front end of this plugin and of the model
   files it was made from. The type environment holds functions, so the model
   is saved with its closures, which point into the code of sail's own libsail
   and can be read only by the executable that wrote them. A saved model whose
   digests do not match is refused before the model is read, and OCaml itself
   refuses closures into code it does not have. This plugin is identified by
   the digest of the sources of its front end, not by its file or path, so
   that a change to the translation proper leaves a saved model valid. *)
let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path

let executable () = (absolute Sys.executable_name, Digest.file Sys.executable_name)

(* Rewrites are supplied by loaded plugins, not just by the Sail executable. *)
let plugin_paths () =
  let rec collect acc = function
    | ("--plugin" | "-plugin") :: file :: rest -> collect (file :: acc) rest
    | argument :: rest when String.starts_with ~prefix:"--plugin=" argument || String.starts_with ~prefix:"-plugin=" argument ->
        let i = String.index argument '=' in
        let file = String.sub argument (i + 1) (String.length argument - i - 1) in
        collect (file :: acc) rest
    | _ :: rest -> collect acc rest
    | [] -> List.rev acc in
  let automatic =
    match Sys.getenv_opt "SAIL_NO_PLUGINS" with
    | Some _ -> []
    | None ->
        let directories = match Sys.getenv_opt "SAIL_PLUGIN_DIR" with
          | Some path -> String.split_on_char ':' path
          | None -> Libsail_sites.Sites.plugins in
        let extension = if Sys.backend_type = Bytecode then ".cma" else ".cmxs" in
        List.concat_map (fun directory ->
          Array.to_list (Sys.readdir directory)
          |> List.filter (fun name -> Filename.extension name = extension)
          |> List.map (Filename.concat directory)) directories in
  automatic @ collect [] (Array.to_list (Sail_file.sail_argv ()))

(* This plugin is the file named [sail_plugin_graded]; its identity in a saved
   model is [Front_digest.value], and every other plugin is identified by its
   file. *)
let is_graded_plugin path = Filename.remove_extension (Filename.basename path) = "sail_plugin_graded"

let plugin_digests () =
  List.map Digest.file (List.filter (fun path -> not (is_graded_plugin path)) (plugin_paths ()))

(* Resolve a prospective path even when its final component is absent. *)
let resolved_path path =
  let path = absolute path in
  try Unix.realpath path with Unix.Unix_error _ ->
    try Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path)
    with Unix.Unix_error _ -> path

let same_target a b =
  a = b ||
  try
    let x = Unix.stat a and y = Unix.stat b in
    x.Unix.st_dev = y.Unix.st_dev && x.Unix.st_ino = y.Unix.st_ino
  with Unix.Unix_error _ -> false

(* Follow all syntactic include directives, even in inactive branches and
   files containing only directives. Remember absent optional files too, so
   their later appearance cannot silently change a cached model. *)
type source_manifest = {
  files : (string * Digest.t option) list;
  handles : (Sail_file.handle * string) list;
  splices : string list;
  inline_splice : bool;
}

let model_sources sail_directory env options =
  let visited = Hashtbl.create 256 and files = Hashtbl.create 256 in
  let handles = Hashtbl.create 256 in
  let inline_options = Queue.create () in
  let command_splices = ref [] and inline_splice = ref false in
  let rec visit source_path =
    let file = absolute source_path in
    if not (Hashtbl.mem files file) then begin
      if not (Sys.file_exists file) then Hashtbl.add files file None
      else begin
        let handle = Sail_file.open_file (Sail_file.Path.actual source_path) in
        let read_digest = Digest.string (Sail_file.contents handle) in
        if not (Digest.equal read_digest (Digest.file file)) then
          failwith ("source changed after the model was read: " ^ file);
        Hashtbl.add files file (Some read_digest);
        Hashtbl.replace handles handle (Sail_file.Path.to_string (Sail_file.to_path handle));
        (* Relative includes resolve beside the path used to reach a file.
           A symlinked file can therefore have different dependencies in
           different directories, even though its contents are identical. *)
        let location = (Unix.realpath file, Unix.realpath (Filename.dirname file)) in
        if not (Hashtbl.mem visited location) then begin
          Hashtbl.add visited location ();
          let definitions =
            try snd (Initial_check.parse_file (Sail_file.Path.actual source_path))
            with exn -> failwith ("cannot inspect includes in " ^ file ^ ": " ^ Printexc.to_string exn) in
          List.iter (function
            | Parse_ast.DEF_aux (Parse_ast.DEF_pragma ("include", Parse_ast.Pragma_line (argument, _)), _) ->
                let argument = String.trim argument in
                let n = String.length argument in
                if n >= 2 then begin
                  let inner = String.sub argument 1 (n - 2) in
                  if argument.[0] = '"' && argument.[n - 1] = '"' then
                    visit (Filename.concat (Filename.dirname source_path) inner)
                  else if argument.[0] = '<' && argument.[n - 1] = '>' then
                    visit (Filename.concat (Filename.concat sail_directory "lib") inner)
                end
            | Parse_ast.DEF_aux (Parse_ast.DEF_pragma ("option", Parse_ast.Pragma_line (command, _)), _) ->
                Queue.add command inline_options
            | _ -> ()) definitions
        end
      end
    end in
  let record_file path =
    let file = absolute path in
    let digest = if Sys.file_exists file then Some (Digest.file file) else None in
    Hashtbl.replace files file digest in
  (* Other extensions may be consumed by plugin-defined handlers with their
     own dependencies; treating them as Sail text would be unsound. *)
  let visit_source path =
    if not (Filename.check_suffix path ".sail") then
      failwith ("cannot inspect non-Sail source " ^ path);
    visit path in
  (match Type_check.Env.get_modules env with
   | None -> ()
   | Some project -> List.iter (fun (path, _) ->
       if not (Sail_file.Path.is_virtual path) then visit_source (Sail_file.Path.to_string path))
       (Project.all_files project));
  let project_files = ref [] and variables = ref Util.StringMap.empty in
  (* Sail passes the very option specifications it parsed, including target
     and plugin options. Inspect their arities without running their actions. *)
  let specs = Hashtbl.create 256 in
  List.iter (fun (key, spec, _) -> Hashtbl.replace specs key spec) options;
  let rec arity = function
    | Arg.Unit _ | Arg.Set _ | Arg.Clear _ -> Some 0
    | Arg.Bool _ | Arg.String _ | Arg.Set_string _ | Arg.Int _ | Arg.Set_int _
    | Arg.Float _ | Arg.Set_float _ | Arg.Symbol _ -> Some 1
    | Arg.Tuple parts -> List.fold_left (fun count part ->
        match count, arity part with Some n, Some m -> Some (n + m) | _ -> None) (Some 0) parts
    | Arg.Rest _ | Arg.Rest_all _ -> None
    | Arg.Expand _ -> failwith "cannot inspect an expandable Sail option" in
  let rec take n acc rest =
    if n = 0 then (List.rev acc, rest)
    else match rest with
      | value :: rest -> take (n - 1) (value :: acc) rest
      | [] -> failwith "a Sail option is missing its argument" in
  let canonical option =
    let n = String.length option in
    let rec first i = if i < n && option.[i] = '-' then first (i + 1) else i in
    let i = first 0 in
    String.map (function '_' -> '-' | c -> c) (String.sub option i (n - i)) in
  let record_option ~allow_sources key values =
    match canonical key, values with
    | "project", [file] -> record_file file; project_files := file :: !project_files
    | ("config" | "sail-config"), [file] -> record_file file
    | "splice", [file] ->
        if allow_sources then command_splices := absolute file :: !command_splices
        else inline_splice := true;
        visit file
    | "plugin", [file] -> if not (is_graded_plugin file) then record_file file
    | "variable", [assignment] ->
        if not (Project.parse_assignment ~variables assignment) then
          failwith ("cannot inspect project variable " ^ assignment)
    | _ -> () in
  let rec arguments ~allow_sources = function
    | argument :: rest ->
        let key, attached = match String.index_opt argument '=' with
          | Some i when String.starts_with ~prefix:"-" argument ->
              (String.sub argument 0 i, Some (String.sub argument (i + 1) (String.length argument - i - 1)))
          | _ -> (argument, None) in
        (match Hashtbl.find_opt specs key with
         | Some spec ->
             (match arity spec with
              | None -> failwith ("cannot inspect arguments consumed by " ^ key)
              | Some count ->
                  let initial = Option.to_list attached in
                  if List.length initial > count then failwith ("unexpected argument to " ^ key);
                  let values, rest = take (count - List.length initial) [] rest in
                  record_option ~allow_sources key (initial @ values);
                  arguments ~allow_sources rest)
         | None when String.starts_with ~prefix:"-" argument -> failwith ("cannot inspect Sail option " ^ argument)
         | None when not allow_sources -> failwith ("cannot inspect anonymous source in a Sail option directive: " ^ argument)
         | None ->
             if Filename.check_suffix argument ".sail_project" then begin
               record_file argument;
               project_files := argument :: !project_files
             end else visit_source argument;
             arguments ~allow_sources rest)
    | [] -> () in
  (match Array.to_list (Sail_file.sail_argv ()) with [] -> () | _executable :: args -> arguments ~allow_sources:true args);
  let processed_projects = ref 0 in
  let rec finish () =
    while not (Queue.is_empty inline_options) do
      (* Sail's directive parser splits option text on spaces without shell
         quoting; inspect it without executing any of the option actions. *)
      let command = Queue.take inline_options in
      arguments ~allow_sources:false (List.filter (( <> ) "") (String.split_on_char ' ' command))
    done;
    if List.length !project_files > !processed_projects then begin
      processed_projects := List.length !project_files;
      let core = Corelib_project.path in
      let definitions = Project.mk_root (Filename.dirname (Sail_file.Path.to_string core))
        :: Initial_check.parse_project core in
      let definitions = definitions @ List.concat_map (fun file ->
        Project.mk_root (Filename.dirname file) :: Initial_check.parse_project (Sail_file.Path.actual file))
        (List.rev !project_files) in
      let project = Project.initialize_project_structure ~variables definitions in
      List.iter (fun (path, _) ->
        if not (Sail_file.Path.is_virtual path) then visit_source (Sail_file.Path.to_string path))
        (Project.all_files project);
      finish ()
    end in
  finish ();
  let sorted table = Hashtbl.fold (fun key value all -> (key, value) :: all) table [] |> List.sort compare in
  { files = sorted files; handles = sorted handles; splices = List.rev !command_splices; inline_splice = !inline_splice }


(* Version eleven records source file handles for saved AST locations. *)
let magic = "sail_to_graded saved model 11"

let save path model source_manifest =
  let not_saved reason =
    prerr_endline (Printf.sprintf "sail_to_graded: the model was not saved to %s: %s" path reason);
    exit 2 in
  try
    let manifest = source_manifest () in
    let sources = manifest.files in
    let destination = resolved_path path in
    let protected = List.map fst sources @ (fst (executable ()) :: plugin_paths ()) in
    if List.exists (fun file -> resolved_path file = destination) protected then
      failwith "the destination is a model source or executable input";
    List.iter (fun (file, digest) ->
      let current = if Sys.file_exists file then Some (Digest.file file) else None in
      if current <> digest then failwith ("source changed while the model was being saved: " ^ file)) sources;
    let temporary = Filename.temp_file ~temp_dir:(Filename.dirname path) ".graded-model-" ".tmp" in
    Fun.protect ~finally:(fun () -> try Sys.remove temporary with Sys_error _ -> ()) (fun () ->
      let channel = open_out_bin temporary in
      Fun.protect ~finally:(fun () -> close_out channel) (fun () ->
        output_string channel (magic ^ "\n");
        Marshal.to_channel channel (executable (), plugin_digests (), Front_digest.value, manifest) [];
        Marshal.to_channel channel model [Marshal.Closures]);
      Sys.rename temporary path)
  with Invalid_argument reason | Sys_error reason | Failure reason ->
    not_saved reason
   | Unix.Unix_error (error, operation, argument) ->
    not_saved (Printf.sprintf "%s (%s %s)" (Unix.error_message error) operation argument)

let refuse path reason =
  prerr_endline (Printf.sprintf "sail_to_graded: the saved model %s is refused: %s" path reason);
  exit 2

let load path : model * source_manifest =
  try
    let channel = open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
      if (try input_line channel with End_of_file -> "") <> magic then refuse path "it is not a saved model of this format";
      let read part =
        try Marshal.from_channel channel with
        | End_of_file -> refuse path ("the " ^ part ^ " is truncated")
        | Failure reason | Invalid_argument reason -> refuse path ("the " ^ part ^ " cannot be read: " ^ reason) in
      let ((_, digest), plugins, front, manifest) :
          (string * Digest.t) * Digest.t list * string * source_manifest =
        read "manifest" in
      if not (Digest.equal digest (snd (executable ()))) then refuse path "it was made by a different sail executable";
      if plugins <> plugin_digests () then refuse path "it was made with different plugins";
      if front <> Front_digest.value then
        refuse path "it was made by a different front end of the translator (rewrites, capture or layout)";
      List.iter (fun (file, digest) ->
        let current = if Sys.file_exists file then Some (Digest.file file) else None in
        if current <> digest then
          refuse path (Printf.sprintf "the model file %s has changed since it was saved" file)) manifest.files;
      (read "model", manifest))
  with
  | Sys_error reason -> refuse path reason
  | Unix.Unix_error (error, operation, argument) ->
      refuse path (Printf.sprintf "%s (%s %s)" (Unix.error_message error) operation argument)
