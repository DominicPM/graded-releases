open Libsail
open Ast
open Ast_util
open Saved_model

(* The binding that the binding table names for a function of Sail's own
   library that is defined in Sail rather than bound to the backend. *)
let sail_definition = "Sail definition"

(* Sail invents names such as ['ex1862#] while rewriting integer arguments.
   Renumber only those generated identifiers, preserving repeated occurrences
   and distinct variables, so the checked signature is stable across models. *)
let canonical_signature text =
  let names = Hashtbl.create 8 and next = ref 0 and result = Buffer.create (String.length text) in
  let length = String.length text in
  let digit c = c >= '0' && c <= '9' in
  let rec copy i =
    if i < length then begin
      if i + 3 < length && String.sub text i 3 = "'ex" && digit text.[i + 3] then begin
        let j = ref (i + 3) in
        while !j < length && digit text.[!j] do incr j done;
        if !j < length && text.[!j] = '#' then begin
          let name = String.sub text i (!j - i + 1) in
          let number = match Hashtbl.find_opt names name with
            | Some number -> number
            | None -> let number = !next in incr next; Hashtbl.add names name number; number in
          Buffer.add_string result (Printf.sprintf "'ex%d#" number);
          copy (!j + 1)
        end else begin Buffer.add_char result text.[i]; copy (i + 1) end
      end else begin Buffer.add_char result text.[i]; copy (i + 1) end
    end in
  copy 0;
  Buffer.contents result

(* Sail can turn an ordinary Boolean input into a quantified singleton
   Boolean. Its index is erased when the input is translated to Graded. *)
let monomorphic_correspondence quant typ =
  let variables, constraints = quant_split quant in
  let rec indices_erased (Typ_aux (shape, _) as typ) =
    match shape with
    | Typ_app (id, _) when string_of_id id = "atom_bool" -> true
    | Typ_tuple parts -> List.for_all indices_erased parts
    | Typ_fn (inputs, output) -> List.for_all indices_erased inputs && indices_erased output
    | _ -> Ast_compare.KidSet.is_empty (tyvars_of_typ typ) in
  constraints = [] && List.for_all (fun variable -> unaux_kind (kopt_kind variable) = K_bool) variables
  && (variables = [] || indices_erased typ)

let output_directory = ref "graded"
let library_aliases = ref []
let state_shards = ref false

let require_complete = ref true
let register_initializers = ref false

(* No default: the translator must not name a library theory itself. *)
let theory_prefix = ref ""

(* A file to which the rewritten model is saved, and one from which a
   previously saved model is read instead of the input files. The full
   model takes minutes to type check and rewrite, and the translation is
   developed against a saved copy. *)
let save_file = ref ""

let load_file = ref ""

(* An explicitly declared measure source must also be among the checked
   model's tracked inputs, including when loading a saved model. *)
let measure_source = ref ""
let measure_notice = ref ""

(* A declared, explicitly selected splice profile, recorded in generated output. *)
let profile_source = ref ""
let profile_notice = ref ""
let source_root_argument = ref None

let directory_prefix path =
  if String.ends_with ~suffix:Filename.dir_sep path then path else path ^ Filename.dir_sep

(* Select the sequential Lem semantics of the diagnostic primitives. *)
let lem_diagnostics = ref false
let experimental_extensions = ref None

(* Print the rewritten Sail of these functions to standard error. *)
let shown : string list ref = ref []

(* Translate only these functions and what they need. *)
let slice_roots : string list ref = ref []
let keep_registers = ref false
let enum_dispatchers : string list ref = ref []
let finite_width_functions : string list ref = ref []
let external_events : string list ref = ref []
let external_queries : string list ref = ref []
let implementation_integers : string list ref = ref []

(* The subjects that the functions are divided among, each with the
   functions it is reached from, in the order of the theories. *)
let shard_file : string ref = ref ""
let decoder_roots : string list ref = ref []
let decoder_part_size = ref 16

(* Where the planned names of the whole model are written, if anywhere. *)
let plan_file : string ref = ref ""

(* The model's profile ([--graded-model-profile]): the lines of the notice
   that heads every generated theory, the noun phrases that its prose
   names the model and an implementation of it by, and the digests of
   recognised termination-measure files. Without one, a theory has no
   notice and its prose is generic. *)
let notice_lines : string list ref = ref []
let model_subject = ref "the specification"
let recognised_measures : (string * string) list ref = ref []
let translation_tables : (string * Digest.BLAKE256.t) list ref = ref []

let load_translation_table role load path =
  let digest = Digest.BLAKE256.file path in
  load path;
  if not (Digest.BLAKE256.equal digest (Digest.BLAKE256.file path)) then failwith ("translation table changed while loading: " ^ path);
  translation_tables := (role, digest) :: !translation_tables

let load_model_profile path =
  notice_lines := [];
  recognised_measures := [];
  In_channel.with_open_bin path In_channel.input_all
  |> String.split_on_char '\n'
  |> List.iteri (fun index line ->
    if line <> "" && line.[0] <> '#' then
      match String.split_on_char '\t' line with
      | ["notice"; text] -> notice_lines := !notice_lines @ [text]
      | ["subject"; text] -> model_subject := text
      | ["measure"; digest; name] -> recognised_measures := !recognised_measures @ [(digest, name)]
      | _ -> failwith (Printf.sprintf "%s:%d: expected notice, subject or measure" path (index + 1)))

let notice () = String.concat "" (List.map (fun line -> line ^ "\n") !notice_lines)

let names_of text = List.filter (fun name -> name <> "") (List.map String.trim (String.split_on_char ',' text))

let options =
  [ ( Flag.create ~prefix:["graded"] "allow_partial",
      Arg.Clear require_complete,
      "write the theories of a partial translation, leaving out what cannot be translated, for surveying \
       (without it an incomplete translation is refused before any theory is written; coverage reports are retained)" );
    ( Flag.create ~prefix:["graded"] "register_initializers",
      Arg.Set register_initializers,
      "generate a computation for the explicit Sail register initializers" );
    ( Flag.create ~prefix:["graded"] "lem_diagnostics",
      Arg.Unit (fun () -> lem_diagnostics := true),
      "select the sequential Lem no-op contract for checked diagnostic externals" );
    ( Flag.create ~prefix:["graded"] "no_lem_diagnostics",
      Arg.Unit (fun () -> lem_diagnostics := false),
      "disable the sequential Lem diagnostic contract" );
    ( Flag.create ~prefix:["graded"] ~arg:"NAMES" "external_events",
      Arg.String (fun names -> external_events := List.sort_uniq String.compare (!external_events @ names_of names)),
      "report selected impure unit-returning externals as machine events" );
    ( Flag.create ~prefix:["graded"] ~arg:"NAMES" "external_queries",
      Arg.String (fun names -> external_queries := List.sort_uniq String.compare (!external_queries @ names_of names)),
      "ask the platform for the Boolean results of selected externals" );
    ( Flag.create ~prefix:["graded"] ~arg:"NAMES" "implementation_integers",
      Arg.String (fun names ->
        implementation_integers := List.sort_uniq String.compare (!implementation_integers @ names_of names)),
      "name the unspecified integer results of selected functions as implementation choices" );
    ( Flag.create ~prefix:["graded"] ~arg:"source|ocaml-rational" "square_root",
      Arg.Symbol (["source"; "ocaml-rational"], fun value ->
        Terms.ocaml_rational_square_root := value = "ocaml-rational"),
      "select the reviewed OCaml rational square root for nonnegative arguments" );
    ( Flag.create ~prefix:["graded"] ~arg:"source|lem-word" "integer_slices",
      Arg.Symbol (["source"; "lem-word"], fun value ->
        Terms.lem_integer_slices := value = "lem-word"),
      "select the Lem machine-word semantics for integer slices at negative offsets" );
    ( Flag.create ~prefix:["graded"] ~arg:"source|ocaml" "hex_input",
      Arg.Symbol (["source"; "ocaml"], fun value -> Terms.ocaml_hex_input := value = "ocaml"),
      "select the OCaml Sail runtime's unsigned hexadecimal input format" );
    ( Flag.create ~prefix:["graded"] ~arg:"true|false|source" "experimental_extensions",
      Arg.Symbol (["true"; "false"; "source"], fun value ->
        experimental_extensions := if value = "source" then None else Some (value = "true")),
      "fix the reviewed RISC-V platform setting for experimental extensions" );
    ( Flag.create ~prefix:["graded"] "progress",
      Arg.Unit (fun () -> Progress.enabled := true),
      "report frontend and translation phases with elapsed time and OCaml heap size" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "save_ast",
      Arg.String (fun file -> save_file := file),
      "save the rewritten model to this file" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "load_ast",
      Arg.String (fun file -> load_file := file),
      "translate the rewritten model saved in this file instead of the input files" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "measure_source",
      Arg.String (fun file -> measure_source := file),
      "record this tracked Sail input as the declared termination-measure source" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "profile_source",
      Arg.String (fun file -> profile_source := file),
      "record this explicitly selected Sail splice as the model profile" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "plan",
      Arg.String (fun file -> plan_file := file),
      "write the planned Graded name of every type and term of the whole model" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "model_profile",
      Arg.String (load_translation_table "model_profile" load_model_profile),
      "read the model's notice, the names its prose gives it and its recognised measure digests" );
    ( Flag.create ~prefix:["graded"] ~arg:"directory" "source_root",
      Arg.String (fun path ->
        let root = try Unix.realpath path with Unix.Unix_error _ -> raise (Arg.Bad ("invalid source directory: " ^ path)) in
        if not (Sys.is_directory root) then raise (Arg.Bad ("not a source directory: " ^ path));
        source_root_argument := Some (directory_prefix (absolute path));
        Terms.source_root := Some (directory_prefix root)),
      "make Sail __FILE__ literals relative to this source directory" );
    ( Flag.create ~prefix:["graded"] "no_profile_source",
      Arg.Unit (fun () -> profile_source := ""),
      "clear a previously declared splice profile" );
    ( Flag.create ~prefix:["graded"] ~arg:"names" "show",
      Arg.String (fun text -> shown := !shown @ names_of text),
      "print the rewritten Sail of these comma-separated functions" );
    ( Flag.create ~prefix:["graded"] ~arg:"names" "slice",
      Arg.String (fun text -> match names_of text with
        | [] -> raise (Arg.Bad "--graded-slice requires at least one function name")
        | roots -> slice_roots := !slice_roots @ roots),
      "translate only these comma-separated functions and the declarations they depend on" );
    ( Flag.create ~prefix:["graded"] "keep_registers",
      Arg.Set keep_registers,
      "retain the complete register file and its types when selecting a function slice" );
    ( Flag.create ~prefix:["graded"] ~arg:"names" "enum_dispatch",
      Arg.String (fun names -> enum_dispatchers := !enum_dispatchers @ names_of names),
      "split mutually dependent enum dispatchers at calls with known constructors" );
    ( Flag.create ~prefix:["graded"] ~arg:"names" "finite_widths",
      Arg.String (fun names -> finite_width_functions := !finite_width_functions @ names_of names),
      "generate checked instances of functions with explicitly finite width domains" );
    ( Flag.create ~prefix:["graded"] ~arg:"theory=alias,..." "library_aliases",
      Arg.String (fun input ->
        let component name =
          name <> "" && name.[0] >= 'A' && name.[0] <= 'Z'
          && String.for_all (function 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' -> true | _ -> false) name in
        library_aliases := List.fold_left (fun aliases entry ->
          match String.split_on_char '=' entry with
          | [owner; alias] when List.for_all component (String.split_on_char '.' owner)
                                && component alias && not (List.mem_assoc owner aliases)
                                && not (List.exists (fun (_, used) -> used = alias) aliases) ->
              aliases @ [owner, alias]
          | _ -> invalid_arg ("invalid or duplicate library alias " ^ entry)) !library_aliases (names_of input)),
      "give repeated qualified library names shorter import aliases" );
    ( Flag.create ~prefix:["graded"] "state_shards",
      Arg.Set state_shards,
      "emit machine-state records, invariants and lens families as independent theories" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "shards",
      Arg.String (fun file -> shard_file := file),
      "divide functions and constants into theories using a tab-separated table of subjects and Sail roots" );
    ( Flag.create ~prefix:["graded"] ~arg:"names" "decoder_parts",
      Arg.String (fun names -> decoder_roots := !decoder_roots @ names_of names),
      "emit independent parts for the named rewritten Sail decoders in a sharded model" );
    ( Flag.create ~prefix:["graded"] ~arg:"cases" "decoder_part_size",
      Arg.Int (fun size -> if size <= 0 then invalid_arg "decoder part size must be positive"
          else decoder_part_size := size),
      "set the minimum alternatives per independent decoder part (default 16)" );
    ( Flag.create ~prefix:["graded"] ~arg:"directory" "output_dir",
      Arg.String (fun directory -> output_directory := directory),
      "write the Graded theories and the name table to this directory" );
    ( Flag.create ~prefix:["graded"] ~arg:"theory" "theory_prefix",
      Arg.String (fun prefix -> theory_prefix := prefix),
      "the theory path under which the generated theories are placed" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "library",
      Arg.String (load_translation_table "library" Library.load),
      "read the library declarations the translation targets from the tab-separated binding table" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "docs",
      Arg.String (load_translation_table "docs" Documentation.load),
      "read the docstrings of the translated functions from a tab-separated table" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "names",
      Arg.String (load_translation_table "names" Naming.load_table),
      "read curated names from a tab-separated table of Sail and Graded names" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "words",
      Arg.String (load_translation_table "words" Naming.load_words),
      "read the expansions of the abbreviations in Arm's encoding and instruction class names" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "register_groups",
      Arg.String (load_translation_table "register_groups" Machine.load_groups),
      "divide the machine state into one record for each group of registers, from this tab-separated table of groups and rules" );
    ( Flag.create ~prefix:["graded"] ~arg:"file" "features",
      Arg.String (load_translation_table "features" Naming.load_features),
      "read the architecture features' names from the configuration's tab-separated feature table" ) ]

(* The rewrites of the Lem backend, which also wants a total, monadic
   target in a higher-order logic, without its monomorphisation (widths
   that depend on run-time values are split by the translator itself, so
   that the code keeps its names) and without the prover register state
   (registers are lenses over the state the translator generates). *)
let finite_width_notice ~wrap = match !finite_width_functions with
  | [] -> ""
  | names ->
      let first = "// Finite width specialization selects " in
      if not wrap then first ^ String.concat ", " names ^ ".\n"
      else
        let rec punctuate = function
          | [] -> []
          | [last] -> [last ^ "."]
          | next :: rest -> (next ^ ",") :: punctuate rest in
        String.concat "\n" (Graded.fill_words ~first ~margin:"// " (punctuate names)) ^ "\n"

let translation_notice ?(wrap_finite_widths = false) () =
  notice () ^ !measure_notice ^ !profile_notice
  ^ (if !external_events = [] then "" else
       "// External operations reported as events: " ^ String.concat ", " !external_events ^ ".\n")
  ^ (if !external_queries = [] then "" else
       "// External operations that ask the platform for a Boolean: " ^ String.concat ", " !external_queries ^ ".\n")
  ^ (if !implementation_integers = [] then "" else
       "// Named implementation integers: " ^ String.concat ", " !implementation_integers ^ ".\n")
  ^ (if !enum_dispatchers = [] then "" else
       "// Enum dispatch profile selects " ^ String.concat ", " !enum_dispatchers ^ ".\n")
  ^ finite_width_notice ~wrap:wrap_finite_widths
  ^ (if Option.is_some !Terms.source_root then "// File literals are relative to the model source root.\n" else "")
  ^ (if !lem_diagnostics then "// Diagnostic contract: sequential Lem no-op externals; OCaml output is not represented.\n" else "")
  ^ (if !Terms.ocaml_rational_square_root then
       "// Square-root contract: Sail OCaml rational iteration on nonnegative arguments.\n" else "")
  ^ (if !Terms.lem_integer_slices then
       "// Signed integer slice contract: Sail Lem machine-word slices.\n" else "")
  ^ (if !Terms.ocaml_hex_input then
       "// Hexadecimal input contract: the OCaml Sail runtime accepts lowercase 0x followed by hexadecimal digits.\n"
     else "")
  ^ (match !experimental_extensions with
     | None -> ""
     | Some enabled -> Printf.sprintf "// RISC-V platform setting: experimental extensions = %b.\n" enabled)

let theory_text ?wrap_finite_widths ~doc name imports body =
  let imports, body = Library.render_body ~aliases:!library_aliases imports body in
  translation_notice ?wrap_finite_widths () ^ "\n" ^ doc ^ "theory " ^ !theory_prefix ^ "." ^ name ^ " where\n"
  ^ String.concat "" (List.map (fun part -> "\n" ^ part ^ "\n") (List.filter (( <> ) "") [imports; body]))

(* Written beside the destination and renamed over it, so that an
   interrupted translation leaves each theory whole or untouched. *)
let write path text =
  let temporary = Printf.sprintf "%s.%d.tmp" path (Unix.getpid ()) in
  Fun.protect ~finally:(fun () -> try Sys.remove temporary with Sys_error _ -> ()) (fun () ->
    let channel = open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o644 temporary in
    Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text);
    Sys.rename temporary path)

(* Keep the include path as tracked by Sail. Two links to the same file
   can resolve that file's relative includes in different directories. *)
let source_inventory sail_directory manifest =
  let sail_root = directory_prefix (absolute sail_directory) in
  let model_roots = Option.to_list !source_root_argument @ Option.to_list !Terms.source_root in
  let roots = ("sail", sail_root) :: List.map (fun root -> "model", root) model_roots in
  let rows = List.map (fun (original, digest) ->
    let path = original in
    let scope, path =
      match List.find_opt (fun (_, root) -> String.starts_with ~prefix:root path) roots with
      | Some (scope, root) -> scope, String.sub path (String.length root) (String.length path - String.length root)
      | None -> "absolute", path in
    (* Sail records each tracked file by its MD5 digest; the inventory
       names the bytes by BLAKE2b-256, as the rest of Graded does. *)
    let digest = Option.fold ~none:"absent" ~some:(fun _ -> Digest.BLAKE256.to_hex (Digest.BLAKE256.file original)) digest in
    String.concat "\t" [scope; String.escaped path; digest]) manifest.files in
  String.concat "\n" ("# scope\tpath\tblake2b256" :: List.sort String.compare rows) ^ "\n"

let translation_inventory shards =
  let row kind name value = String.concat "\t" [kind; name; String.escaped value] in
  let tables = List.rev !translation_tables @
    List.map (fun (_, digest) -> "shards", digest) (Option.to_list shards) in
  let tables = List.map (fun (kind, digest) -> row "table" kind (Digest.BLAKE256.to_hex digest)) tables in
  let bool = string_of_bool and names = String.concat "," in
  let options = [
    "theory_prefix", !theory_prefix;
    "require_complete", bool !require_complete;
    "register_initializers", bool !register_initializers;
    "keep_registers", bool !keep_registers;
    "slice_roots", names !slice_roots;
    "enum_dispatch", names !enum_dispatchers;
    "finite_widths", names !finite_width_functions;
    "external_events", names !external_events;
    "external_queries", names !external_queries;
    "implementation_integers", names !implementation_integers;
    "lem_diagnostics", bool !lem_diagnostics;
    "square_root", (if !Terms.ocaml_rational_square_root then "ocaml-rational" else "source");
    "integer_slices", (if !Terms.lem_integer_slices then "lem-word" else "source");
    "hex_input", (if !Terms.ocaml_hex_input then "ocaml" else "source");
    "experimental_extensions", Option.fold ~none:"source" ~some:bool !experimental_extensions;
    "relative_file_literals", bool (Option.is_some !Terms.source_root);
  ] in
  let options = if !decoder_roots = [] then options else options @
      ["decoder_parts", names !decoder_roots; "decoder_part_size", string_of_int !decoder_part_size] in
  let options = if !state_shards then options @ ["state_shards", "true"] else options in
  let options = if !library_aliases = [] then options else options @ ["library_aliases",
      names (List.map (fun (owner, alias) -> owner ^ "=" ^ alias) !library_aliases)] in
  let options = List.map (fun (name, value) -> row "option" name value) options in
  let frontend = row "digest" "translator_frontend" Front_digest.value in
  String.concat "\n" (["# kind\tname\tvalue"; frontend] @ tables @ options) ^ "\n"

(* Source declarations actually emitted, with their primary Graded names. *)
let name_table types registers constants functions =
  let entries = ref [] in
  let add kind sail graded = entries := Printf.sprintf "%s\t%s\t%s" sail graded kind :: !entries in
  List.iter (fun sail -> add "type" sail (Naming.type_name sail)) types;
  List.iter (fun (_, id) -> let sail = string_of_id id in add "register" sail (Naming.register sail)) registers;
  List.iter (fun (pattern, result) -> match result, Spec_analysis.bindings_from_pat pattern with
    | Ok _, [id] -> let sail = string_of_id id in add "constant" sail (Naming.definition sail)
    | _ -> ()) constants;
  List.iter (fun (sail, result) -> match result with
    | Ok _ -> add "function" sail (Naming.definition sail)
    | Error _ -> ()) functions;
  match List.sort_uniq compare !entries with [] -> "" | lines -> String.concat "\n" lines ^ "\n"

(* An inventory can contain files from inactive includes.  It establishes
   which bytes were tracked, not which measure Sail ultimately selected. *)
let record_measure_sources sources =
  let digests = List.filter_map (fun (_, digest) -> Option.map Digest.to_hex digest) sources in
  let recognized =
    List.filter_map (fun (digest, name) ->
      if List.mem digest digests then Some (digest, name) else None)
      !recognised_measures in
  let declared =
    if !measure_source = "" then [] else
    match List.find_opt (fun (file, _) -> same_target (resolved_path file) (resolved_path !measure_source)) sources with
    | Some (_, Some digest) -> [Digest.to_hex digest]
    | _ ->
        prerr_endline "sail_to_graded: the declared measure source is not a tracked model input";
        exit 2 in
  let lines =
    List.map (fun (digest, name) ->
      Printf.sprintf "// Tracked source matches %s measure digest: %s.\n" name digest) recognized @
    List.map (fun digest -> Printf.sprintf "// Declared termination-measure source digest: %s.\n" digest) declared in
  measure_notice :=
    if lines = [] then "" else
      String.concat "" lines ^ "// Source tracking does not establish which measure declarations were active.\n"

let record_profile_source { files = sources; splices; inline_splice; handles = _ } =
  let digest file =
    match List.find_opt (fun (source, _) -> same_target (resolved_path source) (resolved_path file)) sources with
    | Some (_, Some value) -> Digest.to_hex value
    | _ ->
        prerr_endline "sail_to_graded: an explicit splice is not a tracked model input";
        exit 2 in
  if !profile_source <> "" then begin
    let requested = resolved_path !profile_source in
    if inline_splice || (match splices with [file] -> not (same_target requested (resolved_path file)) | _ -> true) then begin
      prerr_endline "sail_to_graded: the declared profile requires exactly one explicit matching --splice and no inline splice options";
      exit 2
    end
  end;
  let profile_name file =
    Filename.basename file |> String.map (function
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '.' | '_' | '-' as c -> c
      | _ -> '_') in
  let lines = List.map (fun file ->
      Printf.sprintf "// Explicitly selected Sail splice %s digest: %s.\n"
        (profile_name file) (digest file)) splices in
  let inline = if inline_splice then
      ["// Source contains inline splice options; source tracking does not establish whether they were active.\n"]
    else [] in
  profile_notice := String.concat "" (lines @ inline)

(* The part of a model that some functions depend on, by Sail's call
   graph: their definitions and every type, register, constant and
   function they reach, with the model's interface with its environment,
   which the machine alias names. *)
let bitfield_functions owner fields =
  ("Mk_" ^ owner) :: List.concat_map (fun field ->
    List.map (fun kind -> Printf.sprintf "_%s_%s_%s" kind owner field) ["get"; "set"; "update"])
    ("bits" :: List.map fst fields)

let with_bitfield_dependencies graph bitfields =
  List.fold_left (fun graph (owner, fields) ->
    List.fold_left (fun graph name ->
      Callgraph.G.add_edge (Callgraph.Function (mk_id name)) (Callgraph.Type (mk_id owner)) graph)
      graph (bitfield_functions owner fields)) graph bitfields

(* The generated state takes registers as inputs. Reading an input does not
   evaluate its source initializer. Keep initializer dependencies in the
   source inventory even when selecting or ordering the emitted theories. *)
let omit_register_initializers (ast : Type_check.typed_ast) =
  let defs = List.map (function
    | DEF_aux (DEF_register (DEC_aux (DEC_reg (typ, id, Some _), annotation)), definition) ->
        DEF_aux (DEF_register (DEC_aux (DEC_reg (typ, id, None), annotation)), definition)
    | definition -> definition) ast.defs in
  { ast with defs }

let model_graph (model : Saved_model.model) ast =
  with_bitfield_dependencies (Callgraph.graph_of_ast ast) model.bitfields

(* Visit defined functions at their bodies so their forward specifications
   do not pull them earlier. Only the order of declaration names is needed
   for emission, so reuse the dependency graph instead of sorting a new AST. *)
let ordered_components graph defs =
  let defined = List.fold_left (fun found (DEF_aux (def, _)) ->
    match def with
    | DEF_fundef body -> Ast_compare.IdSet.add (id_of_fundef body) found
    | DEF_internal_mutrec bodies ->
        List.fold_left (fun found body -> Ast_compare.IdSet.add (id_of_fundef body) found) found bodies
    | _ -> found) Ast_compare.IdSet.empty defs in
  let original_order = List.concat_map (fun (DEF_aux (def, _) as whole) ->
    match def with
    | DEF_val spec when Ast_compare.IdSet.mem (id_of_val_spec spec) defined -> []
    | DEF_internal_mutrec bodies -> List.map (fun body -> Callgraph.Function (id_of_fundef body)) bodies
    | _ -> Callgraph.NodeSet.elements (Callgraph.nodes_of_def whole)) defs in
  Callgraph.G.scc ~original_order graph

let slice model interface roots =
  let defs = List.map fst model.definitions in
  let ast = { Ast_defs.defs; comments = [] } in
  (* Sail's rewrites make each bitfield type [T] an abbreviation of its
     word and expand it in every signature. The functions Sail generates
     for it, the constructor [Mk_T], which the model does not define, and
     the field accessors [_get_T_F], [_set_T_F] and [_update_T_F], are
     translated from the layout of [T], but after the expansion a call of
     one of them leads the call graph to [T] by no edge, and a slice would
     leave [T] out. So each is given an edge to its bitfield type. *)
  let declared = Hashtbl.create 4096 in
  List.iter (fun (DEF_aux (definition, _)) -> match definition with
    | DEF_fundef fundef -> Hashtbl.replace declared (string_of_id (id_of_fundef fundef)) ()
    | DEF_internal_mutrec fundefs -> List.iter (fun fundef -> Hashtbl.replace declared (string_of_id (id_of_fundef fundef)) ()) fundefs
    | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> Hashtbl.replace declared (string_of_id id) ()
    | _ -> ()) defs;
  List.iter (fun (owner, fields) ->
    List.iter (fun name -> Hashtbl.replace declared name ()) (bitfield_functions owner fields)) model.bitfields;
  let missing = List.filter (fun name -> not (Hashtbl.mem declared name)) roots |> List.sort_uniq String.compare in
  if missing <> [] then begin
    prerr_endline ("sail_to_graded: unknown slice function" ^ (if List.length missing = 1 then ": " else "s: ") ^ String.concat ", " missing);
    exit 2
  end;
  let graph = model_graph model (if !register_initializers then ast else omit_register_initializers ast) in
  let outcomes =
    List.map (fun name -> Callgraph.Function (mk_id name))
      (Machine.event_names interface @ List.filter_map (fun (DEF_aux (definition, _)) ->
        match definition with
        | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) when List.mem (string_of_id id) ["sail_mem_read"; "sail_mem_write"] ->
            Some (string_of_id id)
        | _ -> None) defs) in
  let exception_type = match interface.Machine.error with Some _ -> [Callgraph.Type (mk_id "exception")] | None -> [] in
  let registers =
    if not !keep_registers then [] else
      List.filter_map (function
        | DEF_aux (DEF_register (DEC_aux (DEC_reg (_, id, _), _)), _) -> Some (Callgraph.Register id)
        | _ -> None) defs in
  let roots =
    Callgraph.NodeSet.of_list
      (List.map (fun name -> Callgraph.Function (mk_id name)) roots @ outcomes @ exception_type @ registers) in
  let kept = (Callgraph.filter_ast Callgraph.NodeSet.empty (Callgraph.G.prune roots Callgraph.NodeSet.empty graph) ast).defs in
  { model with definitions = List.filter (fun (definition, _) ->
      List.memq definition kept || match definition with
      | DEF_aux (DEF_val (VS_aux (VS_val_spec (_, id, _), _)), _) ->
          Callgraph.NodeSet.mem (Callgraph.Function id) roots
      | _ -> false) model.definitions }

(* A word for a type, which tells overloads apart: [word], [integer],
   [boolean], [real], or the Graded name of a named type without a final
   [_type]. *)
let rec type_word (Typ_aux (aux, _)) =
  match aux with
  | Typ_app (id, _) when List.mem (string_of_id id) ["bitvector"; "bits"] -> "word"
  | Typ_app (id, _) when List.mem (string_of_id id) ["atom"; "range"; "implicit"; "int"] -> "integer"
  | Typ_app (id, _) when string_of_id id = "atom_bool" -> "boolean"
  | Typ_id id when List.mem (string_of_id id) ["int"; "nat"] -> "integer"
  | Typ_id id when string_of_id id = "bool" -> "boolean"
  | Typ_id id ->
      let name = try Naming.type_name (string_of_id id) with Naming.Unnamed _ -> String.concat "_" (Naming.words (string_of_id id)) in
      if String.ends_with ~suffix:"_type" name then String.sub name 0 (String.length name - 5) else name
  | Typ_tuple parts -> String.concat "_" (List.map type_word parts)
  | Typ_exist (_, _, body) -> type_word body
  | _ -> "value"

(* The parameter names and types of each function, which tell the
   variants of an overload apart. *)
let signatures defs =
  let specs = Hashtbl.create 4096 in
  List.iter (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_val (VS_aux (VS_val_spec (TypSchm_aux (TypSchm_ts (_, typ), _), id, _), _)) -> Hashtbl.replace specs (string_of_id id) typ
    | _ -> ()) defs;
  List.filter_map (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_fundef (FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (pattern, _), _)), _)]), _)) ->
        let rec name (P_aux (aux, _)) =
          match aux with P_id i -> Some (string_of_id i) | P_typ (_, p) | P_var (p, _) -> name p | _ -> None in
        let rec patterns (P_aux (aux, _) as whole) =
          match aux with
          | P_tuple parts -> parts
          | P_lit (L_aux (L_unit, _)) -> []
          | P_typ (_, inner) -> (match inner with P_aux (P_tuple _, _) -> patterns inner | _ -> [whole])
          | _ -> [whole] in
        (match Hashtbl.find_opt specs (string_of_id id) with
         | Some (Typ_aux (Typ_fn (arguments, result), _)) ->
             let arguments = match arguments with [Typ_aux (Typ_id unit, _)] when string_of_id unit = "unit" -> [] | _ -> arguments in
             let names = List.map name (patterns pattern) in
             if List.length names <> List.length arguments || List.mem None names then None
             else
               Some (string_of_id id,
                 { Naming.parameters = List.map2 (fun n t -> (Option.get n, type_word t)) names arguments;
                   result = type_word result })
         | _ -> None)
    | _ -> None) defs

(* The names of the whole model, planned before it is sliced, so that a
   slice is named as the whole is. *)

(* Whether a name of the binding table is an identifier rather than a
   notation. *)
let is_identifier name =
  name <> ""
  && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_') name
  && not (name.[0] >= '0' && name.[0] <= '9')

let plan_names model interface =
  let defs = List.map fst model.definitions in
  let types = ref [] and terms = ref [] and registers = ref [] and data = ref [] and stemmed = ref [] and records = ref [] in
  List.iter (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_type (TD_aux (aux, _)) ->
        let name = string_of_id (id_of_type_def_aux aux) in
        if not (Library.has ("sail type " ^ name)) then begin
          types := name :: !types;
          match aux with
          | TD_enum (_, members, _) ->
              stemmed := name :: !stemmed;
              data := (name, List.map (fun (id, _) -> string_of_id id) members) :: !data
          | TD_variant (_, _, members, _) ->
              stemmed := name :: !stemmed;
              data := (name, List.map (fun (Tu_aux (Tu_ty_id (_, id), _)) -> string_of_id id) members) :: !data
          | TD_record (_, _, fields, _) -> records := (name, List.map (fun ((id, _), _) -> string_of_id id) fields) :: !records
          | _ -> ()
        end
    | DEF_fundef fundef -> terms := string_of_id (id_of_fundef fundef) :: !terms
    | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> terms := string_of_id id :: !terms
    | DEF_register (DEC_aux (DEC_reg (_, id, _), _)) ->
        terms := string_of_id id :: !terms;
        registers := string_of_id id :: !registers
    | DEF_let (pattern, _) ->
        List.iter (fun id -> terms := string_of_id id :: !terms) (Spec_analysis.bindings_from_pat pattern)
    | _ -> ()) defs;
  let data = if interface.Machine.events = [] then !data else ("event", Machine.event_names interface) :: !data in
  Naming.plan ~types:!types ~terms:!terms ~registers:!registers
    ~layouts:(List.map (fun (owner, fields) -> (owner, List.map fst fields)) model.bitfields) ~signatures:(signatures defs) ~data ~stemmed:!stemmed ~records:!records
    ~reserved_constructors:(List.filter (( <> ) "") (String.split_on_char ',' (Library.name "reserved constructors")))
    ~reserved_names:(List.filter (( <> ) "") (String.split_on_char ',' (Library.name "reserved names")))
    ~reserved_locals:(List.filter (( <> ) "") (String.split_on_char ',' (Library.name "reserved locals")))
    ~library_names:(List.filter is_identifier (Library.names ()));
  (* The planned names of the whole model, which a roots or shard table,
     written in Sail's names, is chosen by. *)
  if !plan_file <> "" then begin
    let registered = List.sort_uniq compare !registers in
    let row kind name sail = match name sail with
      | graded -> Some (Printf.sprintf "%s\t%s\t%s" sail graded kind)
      | exception Naming.Unnamed _ -> None in
    let rows =
      List.filter_map (row "type" Naming.type_name) (List.sort_uniq compare !types)
      @ List.filter_map (fun sail ->
          if List.mem sail registered then row "register" Naming.register sail else row "term" Naming.definition sail)
          (List.sort_uniq compare !terms) in
    Out_channel.with_open_bin !plan_file (fun out ->
      List.iter (fun line -> output_string out (line ^ "\n")) (List.sort compare rows))
  end

let show model =
  List.iter (fun (DEF_aux (definition, _) as whole, _) ->
    match definition with
    | DEF_fundef fundef when List.mem (string_of_id (id_of_fundef fundef)) !shown ->
        let untyped = Type_check.strip_def whole in
        Pretty_print_sail.Document.to_channel ~line_width:100 stderr (Pretty_print_sail.doc_def untyped);
        prerr_newline ()
    | _ -> ()) model.definitions

(* The subjects of a table of shards, each with its roots, in the order of
   their first rows: a row is a subject, as a theory name, a tab and a
   Sail root. *)
let shard_bundles ?(root = "Functions") subjects =
  let module Paths = Map.Make (String) in
  let qualify prefix name = if prefix = "" then name else prefix ^ "." ^ name in
  let add prefix child = Paths.update prefix
      (fun previous -> Some (child :: Option.value ~default:[] previous)) in
  let rec visit prefix bundles = function
    | [name] -> add prefix (qualify prefix name) bundles
    | name :: rest ->
        let directory = qualify prefix name in
        visit directory (add prefix (qualify directory name) bundles) rest
    | [] -> bundles in
  List.fold_left (fun bundles subject -> visit "" bundles (String.split_on_char '.' subject))
    Paths.empty subjects
  |> Paths.bindings
  |> List.map (fun (prefix, children) ->
      let name = match List.rev (String.split_on_char '.' prefix) with
        | name :: _ when prefix <> "" -> qualify prefix name
        | _ -> root in
      name, List.sort_uniq String.compare children)

let shard_file_path subject = String.map (function '.' -> '/' | c -> c) subject ^ ".grd"

let read_shards file =
  let text = In_channel.with_open_bin file In_channel.input_all in
  let lines = String.split_on_char '\n' text in
  let valid_subject subject =
    subject <> "" && subject.[0] >= 'A' && subject.[0] <= 'Z'
    && String.for_all (fun c -> (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) subject in
  let rows = List.filter_map (fun line ->
    let line = String.trim line in
    if line = "" || line.[0] = '#' then None
    else match String.split_on_char '\t' line with
      | [subject; root] when List.for_all valid_subject (String.split_on_char '.' subject)
                             && String.trim root <> "" -> Some (subject, String.trim root)
      | _ ->
          prerr_endline (Printf.sprintf "sail_to_graded: %s: expected a theory name and a Sail root separated by a tab: %s" file line);
          exit 2) lines in
  let subjects = List.fold_left (fun found (subject, _) -> if List.mem subject found then found else found @ [subject]) [] rows in
  List.iter (fun reserved ->
    if List.exists (fun subject -> subject = reserved || String.starts_with ~prefix:(reserved ^ ".") subject) subjects then begin
      prerr_endline (Printf.sprintf "sail_to_graded: %s: the subject %s is reserved" file reserved);
      exit 2
    end) ["Functions"; "Other"];
  if subjects = [] then begin
    prerr_endline (Printf.sprintf "sail_to_graded: %s names no subject" file);
    exit 2
  end;
  let bundles = shard_bundles subjects in
  List.iter (fun subject ->
    if List.exists (String.starts_with ~prefix:(subject ^ ".")) subjects
       || List.mem_assoc subject bundles then
      failwith (Printf.sprintf "%s: %s names both a theory and a subject directory" file subject)) subjects;
  let subjects = List.map (fun subject ->
    subject, List.filter_map (fun (s, root) -> if s = subject then Some root else None) rows) subjects in
  subjects, Digest.BLAKE256.string text

let existing_shard_files ?(description = "/// The functions of ") ?(unmarked_root = true) root =
  let generated path =
    try In_channel.with_open_bin path (fun channel ->
      let rec header () =
        match In_channel.input_line channel with
        | Some line when String.starts_with ~prefix:description line -> true
        | Some line when line = "" || String.starts_with ~prefix:"// " line -> header ()
        | _ -> false in
      header ())
    with Sys_error _ -> false in
  let rec walk directory =
    let path = if directory = "" then root else Filename.concat root directory in
    match (Unix.lstat path).Unix.st_kind with
    | Unix.S_DIR ->
        Array.to_list (Sys.readdir path) |> List.concat_map (fun name ->
          let relative = if directory = "" then name else Filename.concat directory name in
          walk relative)
    | Unix.S_REG | Unix.S_LNK
      when Filename.check_suffix path ".grd"
           && ((unmarked_root && Filename.dirname directory = ".") || generated path) -> [directory]
    | _ -> []
    | exception Unix.Unix_error (Unix.ENOENT, _, _) -> [] in
  walk ""

let shard_output_paths = function
  | None -> []
  | Some (shards, _) ->
      let subjects = List.map fst shards @ ["Other"] in
      let current = List.map shard_file_path (subjects @ List.map fst (shard_bundles subjects)) in
      let existing = existing_shard_files (Filename.concat !output_directory "Functions") in
      List.sort_uniq String.compare (current @ existing)
      |> List.map (Filename.concat "Functions")

let state_section_name =
  let component ~record group =
    match Machine.group_theory_path ~record group with
    | Some path -> path
    | None -> String.split_on_char '_' group |> List.map String.capitalize_ascii |> String.concat "" in
  function
  | Machine.State_core -> "Core"
  | Machine.Register_record name -> "Records." ^ component ~record:true name
  | Machine.Vector_lengths -> "VectorLengths"
  | Machine.Group_lenses -> "GroupLenses"
  | Machine.Register_lenses None -> "Lenses.Direct"
  | Machine.Register_lenses (Some name) -> "Lenses.Groups." ^ component ~record:false name

let state_import section = !theory_prefix ^ ".State." ^ state_section_name section

let state_directory () = Filename.concat !output_directory "State"

let state_output_paths () =
  let existing = existing_shard_files ~description:"/// The state of " ~unmarked_root:false (state_directory ()) in
  let names = Machine.possible_sections () |> List.map state_section_name in
  let possible =
    if !state_shards then (
      let subjects = names @ List.map fst (shard_bundles ~root:"State" names) in
      if List.length (List.sort_uniq String.compare subjects) <> List.length subjects then
        failwith "a register group collides with another state theory name";
      List.map shard_file_path subjects)
    else [] in
  List.sort_uniq String.compare (possible @ existing) |> List.map (Filename.concat "State")

let remove_generated_file path =
  match Unix.unlink path with
  | () | exception Unix.Unix_error (Unix.ENOENT, _, _) -> ()

let write_state_fragments fragments =
  let directory = state_directory () in
  let rec mkdir path =
    match (Unix.lstat path).Unix.st_kind with
    | Unix.S_DIR -> ()
    | _ -> failwith (path ^ " is not an output directory")
    | exception Unix.Unix_error (Unix.ENOENT, _, _) ->
        if path <> directory then mkdir (Filename.dirname path);
        Unix.mkdir path 0o755 in
  let write_part name text =
    let path = Filename.concat directory (shard_file_path name) in
    mkdir (Filename.dirname path);
    write path text in
  let doc description = Documentation.docstring ("The state of " ^ !model_subject ^ " " ^ description ^ ".") in
  let names = List.map (fun (piece : Machine.state_fragment) -> state_section_name piece.section) fragments in
  let bundles = shard_bundles ~root:"State" names in
  let existing = existing_shard_files ~description:"/// The state of " ~unmarked_root:false directory in
  List.iter (fun (piece : Machine.state_fragment) ->
      let name = state_section_name piece.section in
      let types = if piece.model_types = [] then [] else [!theory_prefix ^ ".Types"] in
      let description = match piece.section with
        | Machine.State_core -> "and its computation types"
        | Machine.Register_record group -> "for the register group " ^ group
        | Machine.Vector_lengths -> "with the fixed vector-length invariant"
        | Machine.Group_lenses -> "with the register group lenses"
        | Machine.Register_lenses None -> "with lenses for the direct registers"
        | Machine.Register_lenses (Some group) -> "with lenses for the register group " ^ group in
      let imports = piece.imports @ List.map state_import piece.dependencies @ types in
      write_part name (theory_text ~doc:(doc description) ("State." ^ name) imports piece.text)) fragments;
  List.iter (fun (name, children) ->
      let header = translation_notice () ^ "\n" ^ doc "by register group"
        ^ "theory " ^ !theory_prefix ^ ".State." ^ name ^ " where\n\n" in
      let imports = List.map (fun child -> "import " ^ !theory_prefix ^ ".State." ^ child ^ " public\n") children in
      write_part name (header ^ String.concat "" imports)) bundles;
  let written = List.map shard_file_path (names @ List.map fst bundles) in
  List.iter (fun file ->
      if not (List.mem file written) then remove_generated_file (Filename.concat directory file)) existing;
  remove_generated_file (Filename.concat !output_directory "State.grd")

(* Generated files must not overwrite command-line inputs, the executable,
   or source files of the checked or loaded model. *)
let protect_output_inputs ?(additional = []) model sources umbrella shards =
  let names = ["Types.grd"; "State.grd"; "Functions.grd"; umbrella ^ ".grd"; "names.tsv"; "bounded.tsv"; "selection.tsv";
        "functions.tsv"; "constants.tsv"; "types.tsv"; "registers.tsv"; "dependencies.tsv";
        "measure_provenance.txt"; "profile_provenance.txt"; "external_assumptions.tsv"; "sail_sources.tsv";
        "translation_inputs.tsv"]
       @ (if !register_initializers then ["Initialization.grd"; "initializers.tsv"] else [])
       @ List.sort_uniq String.compare (shard_output_paths shards @ state_output_paths () @ additional) in
  let outputs = List.map (fun name -> resolved_path (Filename.concat !output_directory name)) names in
  let identity path =
    match Unix.stat path with
    | info -> Some (info.Unix.st_dev, info.Unix.st_ino)
    | exception Unix.Unix_error _ -> None in
  (* Index canonical paths and existing file identities once. An existing
     output might also be reachable through an unrelated hard link. *)
  let paths = Hashtbl.create (List.length outputs)
  and files = Hashtbl.create (List.length outputs) in
  let collides path file =
    Hashtbl.mem paths path || Option.fold ~none:false ~some:(Hashtbl.mem files) file in
  List.iter (fun path ->
    let file = identity path in
    if collides path file then begin
      prerr_endline "sail_to_graded: generated output paths overlap";
      exit 2
    end;
    Hashtbl.add paths path ();
    Option.iter (fun key -> Hashtbl.add files key ()) file) outputs;
  let has_existing_output = Hashtbl.length files > 0 in
  let argument_path argument =
    match String.index_opt argument '=' with
    | Some i when String.starts_with ~prefix:"--" argument ->
        String.sub argument (i + 1) (String.length argument - i - 1)
    | _ -> argument in
  let seen = Hashtbl.create 256 in
  let protect input =
    if input <> "" && not (Hashtbl.mem seen input) then begin
      Hashtbl.add seen input ();
      let path = resolved_path input in
      let file = if has_existing_output then identity path else None in
      if collides path file then begin
        prerr_endline (Printf.sprintf "sail_to_graded: generated output would overwrite input %s" input);
        exit 2
      end
    end in
  protect Sys.executable_name;
  List.iter protect (plugin_paths ());
  Array.iter (fun argument -> protect (argument_path argument)) (Sail_file.sail_argv ());
  List.iter (fun (_, file) -> protect file) model.definitions;
  (* Only an existing output can overwrite an existing input. Walk includes
     when reusing an output directory, including directive-only sources that
     leave no definitions in the rewritten model. *)
  if has_existing_output then begin
    let source_files =
      try sources () with
      | Failure reason | Sys_error reason | Invalid_argument reason ->
          prerr_endline ("sail_to_graded: cannot protect output inputs: " ^ reason);
          exit 2
      | Unix.Unix_error (error, operation, argument) ->
          prerr_endline (Printf.sprintf "sail_to_graded: cannot protect output inputs: %s (%s %s)"
            (Unix.error_message error) operation argument);
          exit 2 in
    List.iter (fun (file, _) -> protect file) source_files
  end

let graded_target _ (state : Interactive.State.istate) =
  let state = prepare state in
  Progress.report "after rewrites; entering target";
  let sail_directory = Reporting.get_sail_dir state.default_sail_dir in
  if !theory_prefix = "" && !save_file = "" then begin
    prerr_endline "sail_to_graded: --graded-theory-prefix is required";
    exit 2
  end;
  let umbrella = match List.rev (String.split_on_char '.' !theory_prefix) with last :: _ -> last | [] -> "" in
  if !theory_prefix <> "" && List.mem "" (String.split_on_char '.' !theory_prefix) then begin
    prerr_endline "sail_to_graded: the theory prefix has an empty component";
    exit 2
  end;
  if !theory_prefix <> "" &&
     (List.mem umbrella ["Functions"; "State"; "Types"] || (!register_initializers && umbrella = "Initialization"))
  then begin
    prerr_endline (Printf.sprintf "sail_to_graded: theory prefix %s would overwrite the generated %s theory" !theory_prefix umbrella);
    exit 2
  end;
  if !theory_prefix <> "" && not (Library.loaded ()) then begin
    prerr_endline "sail_to_graded: --graded-library is required";
    exit 2
  end;
  Progress.report "before model capture or snapshot load";
  let model, loaded_sources =
    if !load_file = "" then (model_of_state state, None) else
      let model, sources = load !load_file in
      (* Captured layouts come from field getters. An empty entry in a saved
         model is backend metadata from an earlier initializer translation. *)
      let bitfields = List.filter (fun (_, fields) -> fields <> []) model.bitfields in
      ({ model with bitfields }, Some sources) in
  Progress.report "after model capture or snapshot load";
  (match Type_check.Env.get_default_order_opt model.environment with
   | Some order when !theory_prefix <> "" && is_order_inc order ->
       prerr_endline "sail_to_graded: increasing vector order is not represented";
       exit 2
   | _ -> ());
  let sources = lazy (match loaded_sources with
    | Some sources -> sources
    | None -> model_sources (Reporting.get_sail_dir state.default_sail_dir) state.env state.options) in
  if !theory_prefix <> "" then begin
    let manifest = Lazy.force sources in
    record_measure_sources manifest.files;
    record_profile_source manifest;
    Terms.source_files (Option.map (fun sources -> sources.handles) loaded_sources)
  end;
  Progress.report "before output input protection";
  let shards = if !theory_prefix = "" || !shard_file = "" then None else Some (read_shards !shard_file) in
  if !decoder_roots <> [] && shards = None then failwith "independent decoder parts require a sharded theory";
  if !theory_prefix <> "" then protect_output_inputs model (fun () -> (Lazy.force sources).files) umbrella shards;
  Progress.report "after output input protection";
  if !save_file <> "" then begin
    Progress.report "before snapshot save";
    save !save_file model (fun () -> Lazy.force sources);
    Progress.report "after snapshot save"
  end;
  (* Recover fieldless layouts for the initializer translation. Sail retains
     the bitfield attribute on the rewritten word alias. Keep this choice out
     of the saved model so replays can select their own representations. *)
  let model =
    if not !register_initializers then model else
    let fieldless = List.filter_map (function
      | DEF_aux (DEF_type (TD_aux (TD_abbrev (id, _, _), _)), annotation), _
        when Option.is_some (get_def_attribute "bitfield" annotation) ->
          let name = string_of_id id in
          if List.mem_assoc name model.bitfields || List.mem_assoc name model.bitfield_errors then None
          else Some (name, [])
      | _ -> None) model.definitions in
    { model with bitfields = List.sort compare (fieldless @ model.bitfields) } in
  (* The interface is read from the whole model, since a slice keeps the
     outcomes' specifications but not their instantiations. *)
  Progress.report "before interface and selection";
  Numeric_proof.reset ();
  let model = List.fold_left Enum_recursion.specialize model !enum_dispatchers in
  let model, finite_instances = Finite_widths.specialize model !finite_width_functions in
  let roots = List.concat_map (fun name ->
    Option.value ~default:[name] (List.assoc_opt name finite_instances)) !slice_roots in
  (* Classification of model-defined functions and externals must use the
     entire checked model: slicing may omit a value specification even when
     a retained call uses its name. *)
  let source_defs = List.map fst model.definitions in
  let source_graph = lazy (model_graph model { Ast_defs.defs = source_defs; comments = [] }) in
  Types.reset_model ();
  let model_owns_request = List.exists (fun (DEF_aux (definition, _)) ->
    match definition with
    | DEF_type (TD_aux (aux, _)) -> string_of_id (id_of_type_def_aux aux) = "Mem_request"
    | _ -> false) source_defs in
  Types.configure_memory_request_v2 ~model_owned:model_owns_request model.environment;
  let interface = Machine.interface model.environment source_defs
    |> Machine.with_external_operations model.environment source_defs ~events:!external_events ~queries:!external_queries
    |> Machine.with_integer_choices model.environment source_defs !implementation_integers in
  if !theory_prefix <> "" then begin
    Terms.reset_model ();
    Functions.reset_model ();
    Functions.configure_decoder_parts ~minimum:!decoder_part_size !decoder_roots;
    Naming.reset_model ();
    Naming.name_width_instances finite_instances;
    Progress.report "before planning names";
    plan_names model interface;
    Progress.report "after planning names";
    (* Every register of the model, not only of a slice, is in a group. *)
    Machine.divide (List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_register (DEC_aux (DEC_reg (_, id, _), _)) -> Some (string_of_id id)
      | _ -> None) source_defs)
  end;
  let model = if roots = [] then model else slice model interface roots in
  Progress.report "after interface and selection";
  if !shown <> [] then show model;
  if !theory_prefix <> "" then begin
    restore_layouts model;
    let defs = List.map fst model.definitions in
    let full_ast = { Ast_defs.defs; comments = [] } in
    let ast = omit_register_initializers full_ast in
    let graph = Callgraph.graph_of_ast ast in
    let control_graph =
      if not !register_initializers then graph
      else if roots = [] then Lazy.force source_graph
      else Callgraph.graph_of_ast full_ast in
    let reverse = lazy (Callgraph.G.reverse control_graph) in
    let affected roots =
      if roots = [] then Callgraph.NodeSet.empty
      else Callgraph.G.reachable (Callgraph.NodeSet.of_list roots) Callgraph.NodeSet.empty (Lazy.force reverse) in
    let unbounded = List.filter (function
      | Callgraph.Function id -> List.mem (string_of_id id) ["while#"; "until#"]
      | _ -> false) (Callgraph.G.nodes control_graph) in
    let partial = affected unbounded in
    Hashtbl.reset Terms.partial_functions;
    Callgraph.NodeSet.iter (function
      | Callgraph.Function id -> Hashtbl.replace Terms.partial_functions (string_of_id id) ()
      | _ -> ()) partial;
    let defs, effects =
      let queries = List.map (fun name -> Callgraph.Function (mk_id name)) interface.Machine.boolean_queries in
      let calls = Callgraph.NodeSet.union partial (affected queries) in
      if Callgraph.NodeSet.is_empty calls then defs, model.effects
      else
        (* Both a platform query and a silent unbounded loop can have a
           pure Sail annotation. Translate their callers as computations. *)
        let effects = Callgraph.NodeSet.fold (fun node effects ->
          match node with
          | Callgraph.Function id -> Effects.add_monadic_built_in id effects
          | _ -> effects) calls model.effects in
        let updated = Effects.rewrite_attach_effects effects { Ast_defs.defs; comments = [] } in
        updated.defs, effects in
    Progress.report "before ordering definitions";
    let components = ordered_components graph defs in
    Progress.report "after ordering definitions";
    let recursive_functions = Hashtbl.create 16 in
    let mutual_functions = Hashtbl.create 16 in
    let mark = function
      | Callgraph.Function id -> Hashtbl.replace recursive_functions (string_of_id id) ()
      | _ -> () in
    List.iter mark (Callgraph.G.self_loops graph);
    List.iter (fun component -> if List.length component > 1 then List.iter (fun node ->
      mark node;
      match node with Callgraph.Function id -> Hashtbl.replace mutual_functions (string_of_id id) () | _ -> ()) component)
      components;
    if not (Sys.file_exists !output_directory) then Sys.mkdir !output_directory 0o755;
    write (Filename.concat !output_directory "sail_sources.tsv") (source_inventory sail_directory (Lazy.force sources));
    write (Filename.concat !output_directory "translation_inputs.tsv") (translation_inventory shards);
    let env = model.environment in
    Types.reset_imports ();
    Types.reset_refused_types ();
    Hashtbl.reset Terms.memory_outcomes;
    List.iter (fun name -> Hashtbl.replace Terms.memory_outcomes name ()) interface.Machine.memory_outcomes;
    Terms.memory_v2 := interface.Machine.memory_v2;
    Hashtbl.reset Terms.unsupported_memory_outcomes;
    List.iter (fun name -> Hashtbl.replace Terms.unsupported_memory_outcomes name ()) interface.Machine.unsupported_memory_outcomes;
    (* Layout reconstruction relies on Sail's built-in slices, concatenation,
       updates and singleton arithmetic in the slice bounds.
       A model-owned declaration with any of these names has not been admitted as that
       primitive here, so do not publish any reconstructed layout from it. *)
    let layout_primitive_override = List.find_map (fun (DEF_aux (definition, _)) ->
      let ids = match definition with
        | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) -> [id]
        | DEF_fundef fundef -> [id_of_fundef fundef]
        | DEF_internal_mutrec fundefs -> List.map id_of_fundef fundefs
        | _ -> [] in
      List.find_map (fun id ->
        let name = string_of_id id in
        if List.mem name ["subrange_bits"; "bitvector_concat"; "update_subrange_bits";
                          "sub_atom"; "add_atom"; "mult_atom"] then Some name else None) ids) source_defs in
    let checked_layout_error id =
      match layout_error id, layout id, layout_primitive_override with
      | Some reason, _, _ -> Some reason
      | None, Some _, Some name -> Some ("bitfield reconstruction depends on model-owned " ^ name)
      | _ -> None in
    let type_names = ref [] in
    let types = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_type (TD_aux (aux, _)) ->
          Option.map (fun text ->
            type_names := string_of_id (id_of_type_def_aux aux) :: !type_names;
            text) (Types.type_def ~env ~layout ~layout_error:checked_layout_error aux)
      | _ -> None) defs in
    let interface = Machine.check_events ~declared:(fun name -> List.mem name !type_names) interface in
    Hashtbl.reset Terms.events;
    List.iter (fun (name, payload) -> Hashtbl.replace Terms.events name payload) interface.Machine.events;
    Terms.boolean_queries := interface.Machine.boolean_queries;
    Hashtbl.reset Terms.unsupported_events;
    List.iter (fun (name, reason) ->
      Hashtbl.replace Terms.unsupported_events name reason;
      prerr_endline (Printf.sprintf "sail_to_graded: outcome %s refused: %s" name reason))
      interface.Machine.unsupported_events;
    let types = types @ Option.to_list (Machine.events ~external_events:(!external_events <> []) interface) in
    let types_text = theory_text ~doc:(Documentation.docstring ("The types of " ^ !model_subject ^ ".")) "Types"
      (Types.imports ()) (String.concat "\n\n" types) in
    let registers = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_register (DEC_aux (DEC_reg (typ, id, _), _)) ->
          Some (typ, id)
      | _ -> None) defs in
    let register_results = Machine.translatable registers in
    let registers = List.filter_map (fun (register, result) ->
      match result with Ok () -> Some register | Error _ -> None) register_results in
    Types.state_core := if !state_shards then Some (state_import Machine.State_core) else None;
    let lens_owner = if !state_shards then Some (fun group -> state_import (Machine.Register_lenses group)) else None in
    Machine.declare ?lens_owner registers;
    Types.reset_imports ();
    let partial = not (Callgraph.NodeSet.is_empty partial) in
    let write_state =
      if !state_shards then
        let fragments = Machine.fragments ~partial env interface registers in
        fun () -> write_state_fragments fragments
      else
        let state = Machine.text ~partial env interface registers in
        let state_text = theory_text ~doc:(Documentation.docstring ("The machine state of " ^ !model_subject ^ ".")) "State"
          (Machine.imports () @ Types.imports () @ [!theory_prefix ^ ".Types"]) state in
        fun () ->
          write (Filename.concat !output_directory "State.grd") state_text;
          List.iter (fun file -> remove_generated_file (Filename.concat (state_directory ()) file))
            (existing_shard_files ~description:"/// The state of " ~unmarked_root:false (state_directory ())) in
    let fundefs = List.concat_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_fundef fundef -> [fundef]
      | DEF_internal_mutrec fundefs -> fundefs
      | _ -> []) defs in
    Hashtbl.reset Terms.defined;
    List.iter (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_fundef fundef -> Hashtbl.replace Terms.defined (string_of_id (id_of_fundef fundef)) ()
      | DEF_internal_mutrec fundefs ->
          List.iter (fun fundef -> Hashtbl.replace Terms.defined (string_of_id (id_of_fundef fundef)) ()) fundefs
      | _ -> ()) source_defs;
    Hashtbl.reset Terms.retained_library_functions;
    List.iter (fun (DEF_aux (definition, _), file) ->
      match definition with
      | DEF_fundef fundef when String.starts_with ~prefix:(Filename.concat sail_directory "lib") file ->
          Hashtbl.replace Terms.retained_library_functions (string_of_id (id_of_fundef fundef)) ()
      | _ -> ()) model.definitions;
    Hashtbl.reset Terms.unimplemented_externals;
    Hashtbl.reset Terms.approved_externals;
    Hashtbl.reset Terms.word_choice_externals;
    let external_backend = function "parse_hex_bits" | "valid_hex_bits" -> "ocaml" | _ -> "lem" in
    let print_signature quant typ = canonical_signature (string_of_typquant quant ^ ". " ^ string_of_typ typ) in
    let external_signature ~expand id =
      let quant, typ = Type_check.Env.get_val_spec id env in
      let typ = if expand then Type_check.Env.expand_synonyms env typ else typ in
      print_signature quant typ in
    (* A function of Sail's own library ({!Terms.library_primitives}) that
       is defined in Sail rather than bound to the backend is reviewed by
       its definition: its table entry names [Sail definition] for the
       binding. A model's own declaration never is. *)
    let binding ~library id backend =
      if Type_check.Env.is_extern id env backend then Some (Type_check.Env.get_extern id env backend)
      else if library then Some sail_definition
      else None in
    let review_external ?(library = false) id =
      let name = string_of_id id in
      let pure = Effects.function_is_pure id model.effects in
      let backend = external_backend name in
      let role = (if pure then "sail external " else "sail word choice external ") ^ name in
      let signature_role = "sail external signature " ^ name in
      if Library.has role && Library.has signature_role
         && (match binding ~library id backend with
             | Some bound -> List.mem bound (String.split_on_char ',' (Library.name role))
             | None -> false) then begin
        let quant, typ = Type_check.Env.get_val_spec id env in
        let correspondence = Library.has ("sail pure correspondence " ^ name) in
        let typ = if correspondence then Type_check.Env.expand_synonyms env typ else typ in
        let signature = print_signature quant typ in
        let valid_correspondence =
          not correspondence || (pure && Type_check.Env.is_pure_extern id env && monomorphic_correspondence quant typ) in
        if valid_correspondence &&
           List.mem signature (String.split_on_char ';' (Library.name signature_role)) then begin
          Hashtbl.replace Terms.approved_externals name ();
          if not pure then Hashtbl.replace Terms.word_choice_externals name ()
        end
      end in
    List.iter (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) ->
          let name = string_of_id id in
          if not (Hashtbl.mem Terms.defined name) then begin
            Hashtbl.replace Terms.unimplemented_externals name ();
            review_external id
          end
      | _ -> ()) source_defs;
    (* The checked environment also contains runtime primitives from the
       installed libraries whose signatures are outside the model. *)
    List.iter (fun name ->
      let id = mk_id name in
      if not (Hashtbl.mem Terms.defined name) && Type_check.Env.has_val_spec id env then
        review_external ~library:true id) Terms.library_primitives;
    let sqrt = mk_id "sqrt" in
    if !Terms.ocaml_rational_square_root && not (Hashtbl.mem Terms.defined "sqrt")
       && Type_check.Env.has_val_spec sqrt env then
      review_external sqrt;
    if !Terms.ocaml_hex_input then
      List.iter (fun name ->
        let id = mk_id name in
        if not (Hashtbl.mem Terms.defined name) && Type_check.Env.has_val_spec id env then
          review_external id) ["parse_hex_bits"; "valid_hex_bits"];
    Hashtbl.reset Terms.lem_diagnostic_externals;
    Terms.experimental_extensions := None;
    Option.iter (fun enabled ->
      let name = "sys_enable_experimental_extensions" in
      let id = mk_id name in
      let approved =
        not (Hashtbl.mem Terms.defined name)
        && Effects.function_is_pure id model.effects
        && Type_check.Env.has_val_spec id env
        && Type_check.Env.is_extern id env "lem"
        && Type_check.Env.get_extern id env "lem" = name
        && (let quant, typ = Type_check.Env.get_val_spec id env in
            canonical_signature (string_of_typquant quant ^ ". " ^ string_of_typ typ) = ". unit -> bool") in
      if not approved then
        failwith "--graded-experimental-extensions requires the reviewed pure RISC-V platform external";
      Hashtbl.replace Terms.approved_externals name ();
      Terms.experimental_extensions := Some enabled) !experimental_extensions;
    if !lem_diagnostics then
      List.iter (fun (name, binding, signatures) ->
        let id = mk_id name in
        if not (Hashtbl.mem Terms.defined name) && Type_check.Env.has_val_spec id env then begin
          let quant, typ = Type_check.Env.get_val_spec id env in
          if Effects.function_is_pure id model.effects
             && Type_check.Env.is_extern id env "lem"
             && Type_check.Env.get_extern id env "lem" = binding
             && List.mem (canonical_signature (string_of_typquant quant ^ ". " ^ string_of_typ typ)) signatures
          then Hashtbl.replace Terms.lem_diagnostic_externals name ()
        end)
        ["print_endline", "print_endline", [". string -> unit"];
         "print", "print", [". string -> unit"];
         "print_int", "print_int", ["forall ('ex0# : Int). (string, int('ex0#)) -> unit"];
         "prerr_int", "prerr_int", ["forall ('ex0# : Int). (string, int('ex0#)) -> unit"];
         "putchar", "putchar", ["forall ('ex0# : Int). int('ex0#) -> unit"];
         "prerr_bits", "prerr_bits", ["forall ('n : Int). (string, bitvector('n)) -> unit"];
         (* These bindings return unit in sail-riscv's riscv_extras_sequential.lem. *)
         "print_log", "print_dbg", [". string -> unit"];
         "print_string", "print_string", [". (string, string) -> unit"];
         "print_bits", "print_bits", ["forall ('n : Int). (string, bitvector('n)) -> unit";
                                     "forall ('n : Int), 'n >= 0. (string, bitvector('n)) -> unit"]];
    Terms.sail_pure := (fun id -> Effects.function_is_pure id effects);
    Terms.infer_purity (List.filter_map (fun fundef ->
      let id = id_of_fundef fundef in
      match fundef with
      | FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (_, Pat_aux (Pat_exp (_, body), _)), _)]), _)
        when not (Effects.function_is_pure id effects) -> Some (string_of_id id, Terms.complete_tests body)
      | _ -> None) fundefs);
    List.iter (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_val (VS_aux (VS_val_spec (_, id, _), _)) when not (Hashtbl.mem Terms.defined (string_of_id id)) ->
          Functions.declare_external env ~pure:(Effects.function_is_pure id effects) id
      | _ -> ()) defs;
    Hashtbl.reset Terms.inline_bodies;
    List.iter (fun fundef ->
        let id = id_of_fundef fundef in
        if Effects.function_is_pure id effects && not (Hashtbl.mem recursive_functions (string_of_id id))
           && not (Terms.partial_function (string_of_id id)) then
          Functions.declare_inline fundef) fundefs;
    List.iter (fun fundef ->
      let name = string_of_id (id_of_fundef fundef) in
      Functions.declare ~recursive:(Hashtbl.mem recursive_functions name
        && not (Hashtbl.mem mutual_functions name)) env fundef) fundefs;
    Library_terms.reset_imports ();
    Types.reset_imports ();
    Terms.reset_constants ();
    let initializer_dependencies id =
      let root = Callgraph.NodeSet.singleton (Callgraph.Letbind id) in
      let reachable = Callgraph.G.reachable root Callgraph.NodeSet.empty graph in
      Callgraph.NodeSet.fold (fun node bindings ->
        match node with
        | Callgraph.Letbind dependency -> Ast_compare.IdSet.add dependency bindings
        | _ -> bindings) reachable Ast_compare.IdSet.empty in
    let library_ones =
      let source file = match loaded_sources with
        | Some sources -> List.find_map (fun (handle, path) ->
            if Sail_file.handle_equal handle file then Some path else None) sources.handles
        | None -> Some (Sail_file.Path.to_string (Sail_file.to_path file)) in
      let file = Option.bind (Type_check.Env.get_global_binding_loc env (mk_id "sail_ones"))
        (fun (_, location) -> Option.bind (Reporting.loc_file location) source) in
      file = Some (Filename.concat sail_directory "lib/vector.sail") in
    let static_initializer =
      Static_initializers.prepare env ~pure:!Terms.sail_pure ~dependencies:initializer_dependencies
        ~bitfields:model.bitfields ~library_ones fundefs in
    let constant_definitions = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_let (pattern, body) ->
          let body = Option.value ~default:body
            (static_initializer ~reduce:(Terms.effectful body) pattern body) in
          Some (pattern, body)
      | _ -> None) defs in
    let initializers = if not !register_initializers then [] else
      List.filter_map (function
        | DEF_aux (DEF_register (DEC_aux (DEC_reg (typ, id, Some exp), _)), _) -> Some (id, typ, exp)
        | _ -> None) defs in
    (* Functions and constants can depend on one another. Retry both after
       removing refused callees so that a constant cannot retain a reference
       to a function omitted in a later round. *)
    let restore_terms = Library_terms.save_imports () and restore_types = Types.save_imports () in
    (* A call with words of a width bounded at run time asks how the callee
       is called at that width ({!Functions.instance}), which is found
       after each round: the functions are translated again until no call
       asks anything new and no answer changes. A later round translates
       again only the functions whose translation consulted a name whose
       standing changed: a function left out, an answer about an instance,
       or a constant refused. The dependency order lets later callers see
       refusals immediately, while earlier callers are revisited next round. *)
    let previous = Hashtbl.create 4096 and changed_names = Hashtbl.create 64 in
    let refused_names = Hashtbl.create 64 in
    let fundef_named = Hashtbl.create 4096 in
    List.iter (fun fundef ->
      let name = string_of_id (id_of_fundef fundef) in
      if not (Hashtbl.mem fundef_named name) then Hashtbl.add fundef_named name fundef) fundefs;
    let round = ref 0 in
    let rec translate_functions () =
      incr round;
      Progress.report (Printf.sprintf "translation round %d, %d functions are called" !round (Hashtbl.length Terms.callees));
      Numeric_proof.report ();
      restore_terms ();
      restore_types ();
      let first = !round = 1 in
      let changes = Hashtbl.copy changed_names in
      Hashtbl.reset changed_names;
      let change name = Hashtbl.replace changed_names name () in
      let equalities name =
        Option.value ~default:[] (Hashtbl.find_opt Terms.equality_requirements name) in
      let record_equalities name definition =
        let previous = equalities name in
        let required = List.sort_uniq Ast_compare.Kid.compare (previous @ definition.Functions.equality) in
        if required <> previous then begin
          Hashtbl.replace Terms.equality_requirements name required;
          Hashtbl.replace changes name ();
          change name
        end in
      let constant_results = List.map (fun (pattern, body) ->
        let result = Progress.measure "constant" (fun () -> Functions.constant ~environment:env pattern body) in
        (match result with
         | Ok _ -> ()
         | Error reason -> List.iter (fun id ->
             let name = string_of_id id in
             Terms.refuse_constant name reason;
             if not (Hashtbl.mem refused_names name) then (Hashtbl.replace refused_names name (); change name))
             (Spec_analysis.bindings_from_pat pattern));
        (pattern, result)) constant_definitions in
      (* A refusal of a constant in this round is seen by the functions
         translated after it in this round too. *)
      Hashtbl.iter (fun name () -> Hashtbl.replace changes name ()) changed_names;
      let asked = Hashtbl.length Terms.instance_requests in
      let results = List.map (fun fundef ->
        let name = string_of_id (id_of_fundef fundef) in
        let result =
          if Hashtbl.mem mutual_functions name then
            let reason = "recursive functions are not translated" in
            (* Sail rewrites a function with a termination measure to one
               that takes a recursion limit, which each call decreases. *)
            let reason =
              if String.starts_with ~prefix:"#rec#" name then
                reason ^ " (a function recursive through its termination measure takes a recursion limit that each call decreases; "
                ^ "a recursive call at a different width needs a definition at each width)"
              else reason in
            Error { Functions.reason; run_time_widths = false }
          else match Hashtbl.find_opt previous name with
            | Some (Error _ as result, _)
              when Hashtbl.mem recursive_functions name && not (Hashtbl.mem Terms.callees name) ->
                (* Once a recursive definition is removed, retrying it can
                   only hide its original refusal behind its own missing call. *)
                result
            | Some (result, consulted) when not first && not (List.exists (Hashtbl.mem changes) consulted)
                && (match result with Ok definition -> definition.Functions.equality = equalities name | Error _ -> true) ->
                (match result with
                 | Ok definition -> List.iter Library_terms.require definition.Functions.imports
                 | Error _ -> ());
                result
            | _ ->
                Terms.reset_consulted ();
                let result = Progress.measure ("function " ^ name) (fun () ->
                  Functions.definition ~recursive:(Hashtbl.mem recursive_functions name)
                    ~named_choice:(List.mem name interface.Machine.integer_choices) env fundef) in
                Hashtbl.replace previous name (result, Terms.consulted_names ());
                result in
        (match result with
         | Ok definition -> record_equalities name definition
         | Error _ when Hashtbl.mem Terms.callees name ->
             Hashtbl.remove Terms.callees name;
             Hashtbl.replace changes name ();
             change name
         | _ -> ());
        name, result) fundefs in
      let initialization =
        if initializers = [] then None else Some (Functions.initialization initializers) in
      let requests = List.sort compare (Hashtbl.fold (fun key () all -> key :: all) Terms.instance_requests []) in
      let instances = List.map (fun ((sail, kind, widths) as key) ->
        match Hashtbl.find_opt fundef_named sail with
        | Some _ when kind = Terms.Runtime_bitvector && Hashtbl.mem recursive_functions sail ->
            (key, Terms.Refused "which is recursive", None)
        | Some fundef when Hashtbl.mem Terms.callees sail ->
            let kids = List.map (fun name -> mk_kid (String.sub name 1 (String.length name - 1))) widths in
            let outcome, definition = Progress.measure ("instance " ^ Terms.instance_key key) (fun () ->
              Functions.instance kind env fundef kids) in
            Option.iter (record_equalities sail) definition;
            (key, outcome, definition)
        | _ -> (key, Terms.Refused "which is not translated", None)) requests in
      let answered = List.filter (fun (key, outcome, _) -> Hashtbl.find_opt Terms.instances key <> Some outcome) instances in
      List.iter (fun (((sail, _, _) as key), _, _) -> change sail; change (Terms.instance_key key)) answered;
      List.iter (fun (key, outcome, _) -> Hashtbl.replace Terms.instances key outcome) instances;
      if Hashtbl.length changed_names > 0 || Hashtbl.length Terms.instance_requests > asked then translate_functions ()
      else (constant_results, results, instances, initialization) in
    let constant_results, results, instances, initialization = translate_functions () in
    let initialization_refusals = match initialization with
      | Some (Error failures) -> failures
      | _ -> [] in
    List.iter (fun (id, reason) ->
      Printf.eprintf "sail_to_graded: initializer of %s left out: %s\n" (string_of_id id) reason)
      initialization_refusals;
    Numeric_proof.report ();
    let results_by_name = Hashtbl.create (List.length results) in
    List.iter (fun (name, result) ->
      if not (Hashtbl.mem results_by_name name) then Hashtbl.add results_by_name name result) results;
    (* An explicitly selected finite-width family covers its source
       definition only when every rechecked instance will be emitted. *)
    let complete_families = List.filter_map (fun (name, instances) ->
      match Hashtbl.find_opt results_by_name name with
      | Some (Error _) when instances <> []
          && List.for_all (fun instance ->
               Option.fold ~none:false ~some:Result.is_ok (Hashtbl.find_opt results_by_name instance))
               instances ->
          Some (name, String.concat ", " (List.map Naming.definition instances))
      | _ -> None) finite_instances in
    (* Inventory the whole rewritten model, even when only a slice was
       requested. Absence from the slice is not a translation refusal. *)
    let clean text = String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c) text in
    (* Record enabled contracts for the checked model, including those a
       particular slice might not call. The backend column identifies the
       symbol that admission checked. *)
    let assumption name kind backend binding signature target =
      String.concat "\t" (List.map clean [name; kind; backend; binding; signature; target]) in
    let external_row name kind backend target ~expand =
      let id = mk_id name in
      let backend, bound = match binding ~library:(List.mem name Terms.library_primitives) id backend with
        | Some bound when bound = sail_definition -> "sail", bound
        | Some bound -> backend, bound
        | None -> backend, Type_check.Env.get_extern id env backend in
      assumption name kind backend bound (external_signature ~expand id) target in
    let approved = Hashtbl.fold (fun name () rows ->
      if not (Terms.implements_external name) then rows else
      let role = "sail pure correspondence " ^ name in
      let correspondence = Library.has role in
      let kind, target =
        if correspondence then "library_correspondence", Library.name role
        else if Hashtbl.mem Terms.word_choice_externals name then "word_choice", Library.name "unknown"
        else match name, !Terms.experimental_extensions with
          | "sys_enable_experimental_extensions", Some enabled -> "platform_setting", string_of_bool enabled
          | "sqrt", _ -> "ocaml_rational_square_root", Library.name "rational square root"
          | ("parse_hex_bits" | "valid_hex_bits"), _ -> "ocaml_hex_input", "compiler"
          | _ -> "intrinsic", "compiler" in
      external_row name kind (external_backend name) target ~expand:correspondence :: rows)
      Terms.approved_externals [] in
    let diagnostics = Hashtbl.fold (fun name () rows ->
      external_row name "sequential_diagnostic" "lem" "()" ~expand:false :: rows)
      Terms.lem_diagnostic_externals [] in
    let events = List.filter_map (fun (name, _) ->
      if List.mem name !external_events then
        Some (external_row name "platform_event" "lem" (Naming.constructor_of name) ~expand:false)
      else None) interface.Machine.events in
    let queries = List.filter_map (fun name ->
      if List.mem_assoc name interface.Machine.events then
        Some (external_row name "platform_boolean_query" "lem" (Naming.constructor_of name) ~expand:false)
      else None)
      interface.Machine.boolean_queries in
    let choices = List.filter_map (fun name ->
      if List.mem_assoc name interface.Machine.events then
        Some (assumption name "implementation_integer" "" "" "" (Naming.constructor_of name))
      else None)
      interface.Machine.integer_choices in
    let slices = if !Terms.lem_integer_slices then
        [assumption "integer_slices" "signed_slice_profile" "lem" "" "" "compiler"] else [] in
    let assumption_rows = List.sort_uniq String.compare (approved @ diagnostics @ events @ queries @ choices @ slices) in
    write (Filename.concat !output_directory "external_assumptions.tsv")
      (String.concat "\n" ("# sail\tkind\tchecked_backend\tchecked_symbol\tchecked_signature\tgraded" :: assumption_rows) ^ "\n");
    let dependency_graph = Lazy.force source_graph in
    if !register_initializers then begin
      let rows = List.map (fun (id, _, _) ->
        let status, detail =
          match List.find_opt (fun (other, _) -> Ast_compare.Id.compare id other = 0) initialization_refusals with
          | Some (_, reason) -> "refused", reason
          | None when initialization_refusals <> [] -> "blocked", "another register initializer was refused"
          | None -> "translated", "initialize_registers" in
        String.concat "\t" [clean (string_of_id id); status; clean detail]) initializers in
      write (Filename.concat !output_directory "initializers.tsv")
        ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n")
    end;
    let kind = function
      | Callgraph.Register _ -> "register"
      | Callgraph.Function _ -> "function"
      | Callgraph.Mapping _ -> "mapping"
      | Callgraph.Letbind _ -> "constant"
      | Callgraph.Type _ -> "type"
      | Callgraph.Overload _ -> "overload"
      | Callgraph.Constructor _ -> "constructor"
      | Callgraph.FunctionMeasure _ -> "function_measure"
      | Callgraph.LoopMeasures _ -> "loop_measures"
      | Callgraph.Outcome _ -> "outcome" in
    let columns node = [kind node; clean (string_of_id (Callgraph.node_id node))] in
    let edges = List.concat_map (fun node ->
      let source = columns node in
      List.map (fun dependency -> String.concat "\t" (source @ columns dependency))
        (Callgraph.G.children dependency_graph node)) (Callgraph.G.nodes dependency_graph)
      |> List.sort_uniq String.compare in
    write (Filename.concat !output_directory "dependencies.tsv")
      ("# kind\tsail\tdependency_kind\tdependency\n" ^ String.concat "\n" edges ^ "\n");
    let register_outcomes = List.map (fun ((_, id), result) -> string_of_id id, result) register_results in
    let rows = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_register (DEC_aux (DEC_reg (_, id, _), _)) ->
          let name = string_of_id id in
          let status, detail = match List.assoc_opt name register_outcomes with
            | Some (Ok ()) -> "translated", Naming.register name
            | Some (Error reason) -> "refused", reason
            | None -> "not_selected", "not attempted in this translation" in
          Some (String.concat "\t" [clean name; status; clean detail])
      | _ -> None) source_defs |> List.sort_uniq String.compare in
    write (Filename.concat !output_directory "registers.tsv")
      ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n");
    let selected_types = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_type (TD_aux (aux, _)) -> Some (string_of_id (id_of_type_def_aux aux))
      | _ -> None) defs in
    let rows = List.filter_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_type (TD_aux (aux, _)) ->
          let name = string_of_id (id_of_type_def_aux aux) in
          let status, detail =
            if not (List.mem name selected_types) then "not_selected", "not attempted in this translation"
            else match Types.refusal_reason name with
              | Some reason -> "refused", reason
              | None when List.mem name !type_names -> "translated", Naming.type_name name
              | None -> "inline", "represented without a separate type declaration" in
          Some (String.concat "\t" [clean name; status; clean detail])
      | _ -> None) source_defs |> List.sort_uniq String.compare in
    write (Filename.concat !output_directory "types.tsv")
      ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n");
    let function_row fundef =
      let name = string_of_id (id_of_fundef fundef) in
      let status, detail = match Hashtbl.find_opt results_by_name name with
        | Some (Ok _) -> "translated", Naming.definition name
        | Some (Error { Functions.reason; _ }) ->
            (match List.assoc_opt name complete_families with
             | Some copies -> "specialized", copies
             | None -> "refused", reason)
        | None -> "not_selected", "not attempted in this translation" in
      String.concat "\t" [clean name; status; clean detail] in
    let rows = List.concat_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_fundef fundef -> [function_row fundef]
      | DEF_internal_mutrec fundefs -> List.map function_row fundefs
      | _ -> []) source_defs |> List.sort_uniq String.compare in
    write (Filename.concat !output_directory "functions.tsv")
      ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n");
    let constant_outcomes = List.concat_map (fun (pattern, result) ->
      List.map (fun id -> string_of_id id, result)
        (Spec_analysis.bindings_from_pat pattern)) constant_results in
    let rows = List.concat_map (fun (DEF_aux (definition, _)) ->
      match definition with
      | DEF_let (pattern, _) ->
          List.map (fun id ->
            let name = string_of_id id in
            let status, detail = match List.assoc_opt name constant_outcomes with
              | Some (Ok _) -> "translated", Naming.definition name
              | Some (Error reason) -> "refused", reason
              | None -> "not_selected", "not attempted in this translation" in
            String.concat "\t" [clean name; status; clean detail])
            (Spec_analysis.bindings_from_pat pattern)
      | _ -> []) source_defs |> List.sort_uniq String.compare in
    write (Filename.concat !output_directory "constants.tsv")
      ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n");
    (* Record failed specialization attempts even when strict mode refuses
       the slice. An attempt can fail while its callers lower successfully
       through a checked fallback. *)
    let bounded_lines =
      List.filter_map (fun (name, result) ->
        match result with
        | Ok { Functions.bounded = Some description; _ } -> Some (name ^ "\tbounded\t" ^ description)
        | Error { Functions.reason; run_time_widths = true } -> Some (name ^ "\trefused\t" ^ reason)
        | _ -> None) results
      @ List.map (fun ((sail, kind, widths), outcome, _) ->
          sail ^ "\t" ^ String.concat "," widths ^ "\t"
          ^ (match kind with Terms.Holding -> "" | Terms.Runtime_bitvector -> "bitvector ")
          ^ match outcome with
            | Terms.Invariant -> "invariant"
            | Terms.Instance graded -> "translated as " ^ graded
            | Terms.Refused reason -> "refused: " ^ reason) instances in
    let bounded_path = Filename.concat !output_directory "bounded.tsv" in
    if bounded_lines <> [] then write bounded_path (String.concat "\n" bounded_lines ^ "\n")
    else (try Unix.unlink bounded_path with Unix.Unix_error (Unix.ENOENT, _, _) -> ());
    if !require_complete then begin
      let rejected_roots = List.filter (fun name ->
        match Hashtbl.find_opt results_by_name name with
        | Some (Ok _) -> false
        | Some (Error _) -> true
        | None ->
            not (Terms.implements_external name ||
              List.exists (fun (owner, fields) -> List.mem owner !type_names &&
                List.mem name (bitfield_functions owner fields)) model.bitfields)) roots in
      let rejected_types = List.filter (fun name -> Option.is_some (Types.refusal_reason name)) selected_types in
      let rejected = List.length rejected_types + List.length rejected_roots
        + List.length initialization_refusals
        + List.length (List.filter (fun (_, result) -> Result.is_error result) register_results)
        + List.length (List.filter (fun (_, result) -> Result.is_error result) constant_results)
        + List.length (List.filter (fun (name, result) ->
            Result.is_error result && not (List.mem_assoc name complete_families)) results)
        + List.length interface.Machine.unsupported_events
        + List.length interface.Machine.unsupported_memory_outcomes in
      if rejected > 0 then begin
        prerr_endline "sail_to_graded: incomplete translation; no theories written (see coverage reports and diagnostics)";
        exit 2
      end
    end;
    List.iter (fun name ->
      match Hashtbl.find_opt results_by_name name with
      | Some (Ok definition) when definition.Functions.decoder_parts <> [] -> ()
      | _ -> failwith ("cannot split the selected decoder " ^ name ^ " into independent pieces")) !decoder_roots;
    write (Filename.concat !output_directory "Types.grd") types_text;
    write_state ();
    let constants = List.filter_map (fun (pattern, result) ->
      match result with
      | Ok text -> Some text
      | Error reason ->
          prerr_endline (Printf.sprintf "sail_to_graded: %s left out: %s" (string_of_pat pattern) reason);
          None) constant_results in
    let translated = List.concat_map (fun (name, result) ->
      match result with
      | Ok definition ->
          (* A function's translations for widths bounded at run time
             follow its own. *)
          (name, definition) :: List.filter_map (fun ((sail, _, _), _, instance) ->
            if sail = name then Option.map (fun definition -> (name, definition)) instance else None) instances
      | Error { Functions.reason; _ } ->
          if not (List.mem_assoc name complete_families) then
            prerr_endline (Printf.sprintf "sail_to_graded: %s left out: %s" name reason);
          []) results in
    (* The definitions that test the implementation's features take them as
       the parameter of the implementation's locale, after the others, none
       of which uses one of them. *)
    (* The Sail dependency order places a successful function before any
       constant or function that refers to it. Keep its bounded instances
       immediately after the original and emit each declaration once. *)
    let constant_text = Hashtbl.create 64 and function_text = Hashtbl.create 256 in
    List.iter (fun (pattern, result) ->
      match result, Spec_analysis.bindings_from_pat pattern with
      | Ok text, [id] -> Hashtbl.replace constant_text (string_of_id id) text
      | Ok _, _ -> failwith ("a translated constant does not bind exactly one name: " ^ string_of_pat pattern)
      | Error _, _ -> ()) constant_results;
    List.iter (fun (name, definition) ->
      let earlier = Option.value ~default:[] (Hashtbl.find_opt function_text name) in
      Hashtbl.replace function_text name (definition :: earlier)) translated;
    (* Each declaration with the node of Sail's call graph that it is, the
       text of its definition and the theories that the text uses. *)
    let outside = ref [] in
    let decoder_groups = ref [] in
    let providers = Hashtbl.create (if !decoder_roots = [] then 0 else 4096) in
    let provide name node =
      if !decoder_roots <> [] then
        match Hashtbl.find_opt providers name with
        | Some before when Callgraph.Node.compare before node <> 0 ->
            failwith ("ambiguous provider for generated decoder name " ^ name)
        | _ -> Hashtbl.replace providers name node in
    let emit_function id =
      let name = string_of_id id in
      match Hashtbl.find_opt function_text name with
      | None -> ()
      | Some definitions ->
          Hashtbl.remove function_text name;
          List.iter (fun d ->
            let root = Callgraph.Function id in
            provide d.Functions.graded_name root;
            (match d.Functions.decoder_parts with
             | [] -> ()
             | parts ->
                 let parts = List.map (fun part ->
                   let node = Callgraph.Function (mk_id ("#graded_decoder_part#" ^ part.Functions.part_name)) in
                   provide part.Functions.part_name node;
                   outside := (node, part.Functions.part_text, d.Functions.imports) :: !outside;
                   node, part.Functions.references) parts in
                 decoder_groups := (root, parts) :: !decoder_groups);
            outside := (root, d.Functions.text, d.Functions.imports) :: !outside) (List.rev definitions) in
    let emit = function
      | Callgraph.Function id -> emit_function id
      | Callgraph.Letbind id ->
          let name = string_of_id id in
          (match Hashtbl.find_opt constant_text name with
           | None -> ()
           | Some text ->
               Hashtbl.remove constant_text name;
               let node = Callgraph.Letbind id in
               provide (Naming.definition name) node;
               outside := (node, text, Option.value ~default:[] (Hashtbl.find_opt Functions.constant_imports name)) :: !outside)
      | _ -> () in
    List.iter (fun component ->
      List.sort (fun first second -> Callgraph.Node.compare second first) component
      |> List.iter emit) components;
    if Hashtbl.length constant_text <> 0 || Hashtbl.length function_text <> 0 then
      failwith "the dependency order omitted a translated declaration";
    let outside = List.rev !outside in
    let texts items = List.map (fun (_, text, _) -> text) items in
    let umbrella_text ?wrap_finite_widths ~doc name theories =
      translation_notice ?wrap_finite_widths () ^ "\n" ^ doc
      ^ "theory " ^ !theory_prefix ^ "." ^ name ^ " where\n\n"
      ^ String.concat "" (List.map (fun theory -> "import " ^ !theory_prefix ^ "." ^ theory ^ " public\n") theories) in
    let state_theory = if !state_shards then "State.State" else "State" in
    let top_theories =
      if Option.is_none shards then ["Functions"; state_theory; "Types"] else ["Functions.Functions"; state_theory; "Types"] in
    let legacy_state = if !state_shards then [] else [!theory_prefix ^ ".State"] in
    let initialization_theory imports =
      match initialization with
      | Some (Ok (body, used)) ->
          write (Filename.concat !output_directory "Initialization.grd")
            (theory_text ~doc:(Documentation.docstring ("The source register initialization of " ^ !model_subject ^ "."))
               "Initialization" (used @ imports @ legacy_state @ [!theory_prefix ^ ".Types"]) body)
      | _ when !register_initializers ->
          let path = Filename.concat !output_directory "Initialization.grd" in
          (try Unix.unlink path with Unix.Unix_error (Unix.ENOENT, _, _) -> ())
      | _ -> () in
    (match shards with
    | None ->
      let functions = texts outside in
      let imports =
        (if !state_shards then List.concat_map (fun (_, _, imports) -> imports) outside
         else Library_terms.imports () @ Types.imports ())
        @ legacy_state @ [!theory_prefix ^ ".Types"] in
      write (Filename.concat !output_directory "Functions.grd")
        (theory_text ~doc:(Documentation.docstring ("The functions of " ^ !model_subject ^ ".")) "Functions" imports
           (String.concat "\n\n" functions));
      initialization_theory [!theory_prefix ^ ".Functions"]
    | Some (subjects, _) ->
      (* The declarations divided among the subjects: each in the first
         subject whose roots reach it by Sail's call graph, so that a
         subject depends only on those before it, and those that no root
         reaches in [Other]. *)
      let functions = Hashtbl.create 4096 in
      let constants = Hashtbl.create 256 in
      List.iter (fun (DEF_aux (definition, _)) -> match definition with
        | DEF_fundef fundef -> Hashtbl.replace functions (string_of_id (id_of_fundef fundef)) ()
        | DEF_internal_mutrec fundefs -> List.iter (fun fundef -> Hashtbl.replace functions (string_of_id (id_of_fundef fundef)) ()) fundefs
        | DEF_let (pattern, _) ->
            List.iter (fun id -> Hashtbl.replace constants (string_of_id id) ())
              (Spec_analysis.bindings_from_pat pattern)
        | _ -> ()) defs;
      let selected_roots selector =
        if String.ends_with ~suffix:"*" selector then
          let prefix = String.sub selector 0 (String.length selector - 1) in
          let matches = Hashtbl.to_seq_keys functions
            |> Seq.filter (String.starts_with ~prefix) |> List.of_seq |> List.sort String.compare in
          if matches = [] then
            failwith (Printf.sprintf "%s: no selected functions match %s" !shard_file selector);
          matches
        else Option.value ~default:[selector] (List.assoc_opt selector finite_instances) in
      let ownership = Progress.measure "assign function shards" (fun () ->
        (* The first subject reaching a node also reaches all of its descendants.
           Later subjects can stop there, even at nodes that emit no declaration. *)
        let rec assign subject owners node =
          if Callgraph.NodeMap.mem node owners then owners
          else
            List.fold_left (assign subject) (Callgraph.NodeMap.add node subject owners)
              (Callgraph.G.children graph node) in
        List.fold_left (fun owners (subject, selectors) ->
          List.fold_left (fun owners root ->
            let id = mk_id root in
            let node =
              if Hashtbl.mem functions root then Callgraph.Function id
              else if Hashtbl.mem constants root then Callgraph.Letbind id
              else begin
                prerr_endline (Printf.sprintf "sail_to_graded: %s: unknown function or constant %s" !shard_file root);
                exit 2
              end in
            assign subject owners node)
            owners (List.concat_map selected_roots selectors))
          Callgraph.NodeMap.empty subjects) in
      let item_shard = Hashtbl.create 4096 in
      (* A declaration by its kind and name, since the locations in the
         identifiers of the nodes differ. *)
      let key = function
        | Callgraph.Function id -> "function " ^ string_of_id id
        | Callgraph.Letbind id -> "constant " ^ string_of_id id
        | node -> "other " ^ string_of_id (Callgraph.node_id node) in
      let shard_of node = Hashtbl.find_opt item_shard (key node) in
      let place shard (node, _, _) = Hashtbl.replace item_shard (key node) shard in
      List.iter (fun ((node, _, _) as item) ->
        place (Option.value ~default:"Other" (Callgraph.NodeMap.find_opt node ownership)) item) outside;
      (* The declarations that a declaration's text uses, through the
         nodes that are not declarations of its own: an overload, or an
         inlined function. *)
      let uses dependencies node =
        let seen = Hashtbl.create 16 in
        let rec visit found node =
          List.fold_left (fun found child ->
            if Hashtbl.mem item_shard (key child) then child :: found
            else if Hashtbl.mem seen (key child) then found
            else begin
              Hashtbl.replace seen (key child) ();
              match child with
              | Callgraph.Overload _ | Callgraph.Mapping _ | Callgraph.Function _ | Callgraph.Letbind _
              | Callgraph.FunctionMeasure _ | Callgraph.LoopMeasures _ -> visit found child
              | _ -> found
            end) found (Callgraph.G.children dependencies node) in
        visit [] node in
      let order = List.map fst subjects @ ["Other"] in
      let fragment_dependencies = Hashtbl.create 16 in
      let dispatch_dependencies = Hashtbl.create 8 in
      let separated = Hashtbl.create (List.length !decoder_groups) in
      let order =
        if !decoder_groups = [] then order else
        let reverse = Callgraph.G.reverse graph in
        List.iter (fun (root, parts) ->
          let owner = match shard_of root with
            | Some owner when owner <> "Other" -> owner
            | _ -> failwith ("the selected decoder has no explicit subject: " ^ string_of_id (Callgraph.node_id root)) in
          if Hashtbl.mem separated owner then failwith ("multiple selected decoders share subject " ^ owner);
          (* An umbrella repeats the last component of its subject. Its
             ordinary children must use different names. *)
          let umbrella = List.hd (List.rev (String.split_on_char '.' owner)) in
          let basic = owner ^ (if umbrella = "Basic" then ".Support" else ".Basic") in
          let dispatch = owner ^ (if umbrella = "Dispatch" then ".Coordinator" else ".Dispatch") in
          let callers = Callgraph.G.reachable (Callgraph.NodeSet.singleton root) Callgraph.NodeSet.empty reverse in
          List.iter (fun ((node, _, _) as item) ->
            if shard_of node = Some owner then
              let shard = if Callgraph.Node.compare node root = 0 || Callgraph.NodeSet.mem node callers
                then dispatch else basic in
              place shard item) outside;
          let fragment_owners = List.mapi (fun index (node, references) ->
            let shard = Printf.sprintf "%s.Parts.Part%02d" owner (index + 1) in
            Hashtbl.replace item_shard (key node) shard;
            let dependencies = List.filter_map (Hashtbl.find_opt providers) references in
            Hashtbl.replace fragment_dependencies (key node) dependencies;
            shard) parts in
          Hashtbl.add dispatch_dependencies (key root) (List.map fst parts);
          Hashtbl.add separated owner (basic :: fragment_owners @ [dispatch])) !decoder_groups;
        List.concat_map (fun owner -> Option.value ~default:[owner] (Hashtbl.find_opt separated owner)) order in
      let uses dependencies node =
        match Hashtbl.find_opt fragment_dependencies (key node) with
        | Some references -> references
        | None -> uses dependencies node
            @ Option.value ~default:[] (Hashtbl.find_opt dispatch_dependencies (key node)) in
      if !decoder_groups <> [] then begin
        let planned = order @ List.map fst (shard_bundles order) in
        let additional = List.map (fun name -> Filename.concat "Functions" (shard_file_path name)) planned in
        if List.length additional <> List.length (List.sort_uniq String.compare additional) then
          failwith "decoder shards overlap their umbrella paths";
        protect_output_inputs ~additional model (fun () -> (Lazy.force sources).files) umbrella shards
      end;
      let rank shard = let rec find i = function [] -> i | s :: rest -> if s = shard then i else find (i + 1) rest in find 0 order in
      let functions_directory = Filename.concat !output_directory "Functions" in
      let rec make_directory path =
        match (Unix.lstat path).Unix.st_kind with
        | Unix.S_DIR -> ()
        | _ -> failwith (path ^ " is not an output directory")
        | exception Unix.Unix_error (Unix.ENOENT, _, _) ->
            if path <> functions_directory then make_directory (Filename.dirname path);
            Unix.mkdir path 0o755 in
      let write_shard shard text =
        let path = Filename.concat functions_directory (shard_file_path shard) in
        make_directory (Filename.dirname path);
        write path text in
      let existing = existing_shard_files functions_directory in
      (try Unix.unlink (Filename.concat !output_directory "Functions.grd") with Unix.Unix_error (Unix.ENOENT, _, _) -> ());
      let written = List.filter_map (fun shard ->
        let own = List.filter (fun (node, _, _) -> shard_of node = Some shard) outside in
        if own = [] then None
        else begin
          let earlier = List.concat_map (fun (node, _, _) ->
            List.filter_map (fun used ->
              let there = Option.get (shard_of used) in
              if there = shard then None
              else if rank there > rank shard then
                failwith (Printf.sprintf "%s in %s depends on %s in the later %s"
                            (string_of_id (Callgraph.node_id node)) shard (string_of_id (Callgraph.node_id used)) there)
              else Some (!theory_prefix ^ ".Functions." ^ there)) (uses graph node)) own in
          let imports = List.concat_map (fun (_, _, imports) -> imports) own @ earlier
                        @ legacy_state @ [!theory_prefix ^ ".Types"] in
          let body = texts own in
          write_shard shard
            (theory_text ~wrap_finite_widths:true
               ~doc:(Documentation.docstring (Printf.sprintf "The functions of %s: %s." !model_subject shard))
               ("Functions." ^ shard) imports (String.concat "\n\n" body));
          Some shard
        end) order in
      let bundles = if written = [] then ["Functions", []] else shard_bundles written in
      let written_files = List.map shard_file_path (written @ List.map fst bundles) in
      List.iter (fun file ->
        if not (List.mem file written_files) then
          Unix.unlink (Filename.concat functions_directory file)) existing;
      List.iter (fun (name, children) ->
        let description =
          if name = "Functions" then "The functions of " ^ !model_subject ^ ", by subject."
          else "The functions of " ^ !model_subject ^ " in " ^ Filename.dirname (shard_file_path name) ^ "." in
        write_shard name (umbrella_text ~wrap_finite_widths:true
          ~doc:(Documentation.docstring description) ("Functions." ^ name)
          (List.map (fun child -> "Functions." ^ child) children))) bundles;
      let imports = List.concat_map (fun (id, _, _) ->
        uses dependency_graph (Callgraph.Register id)
        |> List.filter_map (fun node -> Option.map (fun shard -> !theory_prefix ^ ".Functions." ^ shard) (shard_of node)))
          initializers in
      initialization_theory imports
    );
    let top_theories = match initialization with
      | Some (Ok _) -> List.sort compare ("Initialization" :: top_theories)
      | _ -> top_theories in
    (* The umbrella of the theories' directory, named after it. *)
    write (Filename.concat !output_directory (umbrella ^ ".grd"))
      (umbrella_text
        ~doc:(Documentation.docstring (String.capitalize_ascii !model_subject ^ ", translated from its Sail model: its types, machine state and functions."))
        umbrella top_theories);
    write (Filename.concat !output_directory "names.tsv") (name_table !type_names registers constant_results results);
    let measure_path = Filename.concat !output_directory "measure_provenance.txt" in
    if !measure_notice <> "" then write measure_path !measure_notice
    else if Sys.file_exists measure_path then Sys.remove measure_path;
    let profile_path = Filename.concat !output_directory "profile_provenance.txt" in
    if !profile_notice <> "" then write profile_path !profile_notice
    else if Sys.file_exists profile_path then Sys.remove profile_path;
    (* A slice can be partial: the requested root may be present in Sail but
       refused by translation. Preserve that outcome separately from names.tsv,
       which deliberately lists only emitted declarations. *)
    let selection_path = Filename.concat !output_directory "selection.tsv" in
    if roots = [] then (try Unix.unlink selection_path with Unix.Unix_error (Unix.ENOENT, _, _) -> ())
    else begin
      let clean text = String.map (function '\t' | '\n' | '\r' -> ' ' | char -> char) text in
      let bitfield_owner name = List.find_map (fun (owner, fields) ->
          if List.mem name (bitfield_functions owner fields) then Some owner else None) model.bitfields in
      let row name =
        let status, detail = match Hashtbl.find_opt results_by_name name with
          | Some (Ok _) -> "translated", Naming.definition name
          | Some (Error { Functions.reason; _ }) -> "refused", reason
          | None -> (match bitfield_owner name with
              | Some owner when List.mem owner !type_names -> "inline", "represented by translated bitfield " ^ owner
              | Some owner -> "refused", "bitfield type " ^ owner ^ " was not translated"
              | None when Terms.implements_external name -> "external", "uses the selected external library correspondence"
              | None -> "refused", "no translated source definition") in
        String.concat "\t" [name; status; clean detail] in
      let rows = List.sort_uniq String.compare roots |> List.map row in
      write selection_path ("# sail\tstatus\tdetail\n" ^ String.concat "\n" rows ^ "\n")
    end;
    Progress.report "after translation and output";
    let count f = List.length (List.filter (fun (DEF_aux (definition, _)) -> f definition) defs) in
    prerr_endline (Printf.sprintf
      "sail_to_graded: translated %d of %d types, %d of %d registers, %d of %d constants and %d of %d functions"
      (List.length types) (count (function DEF_type _ -> true | _ -> false))
      (List.length registers) (count (function DEF_register _ -> true | _ -> false))
      (List.length constants) (count (function DEF_let _ -> true | _ -> false))
      (List.length (List.filter (fun (_, result) -> Result.is_ok result) results)) (List.length fundefs))
  end

let () =
  ignore
    (Target.register ~name:"graded" ~description:"translate to Graded theories" ~options
       ~pre_rewrites_hook:remember_layouts
       ~asserts_termination:true graded_target)
