(** Structure declaration scaling.

    - [structures.exe N...] declares, for each [N], a structure of [N]
      natural-number fields, once through the package and once from source
      text in a theory over the foundation.
    - [structures.exe quantifiers N...] generalises an equation in [N]
      variables over all of them and specialises the result again.
    - [structures.exe library IMPORT... -- FILE...] opens the named library
      theories, loaded from the library's sources, then executes each file's
      declarations, separated by blank lines, timing each file.
    - [structures.exe theories THEORY... [-- FILE...]] loads the named
      library theories with their imports, and the theories whose sources are
      the files, each named by its header, over the library; it reports, for
      each, the elapsed and processor time from the start to the end of its own
      check.
    - [structures.exe terms THEORY REPEAT] reads the right-hand sides of the
      library theory's definitions and its lemmas' statements [REPEAT] times
      with its notation, timing the reading, after a digest of the readings. *)
open Graded

let measure label f =
  Gc.full_major ();
  let start = Unix.gettimeofday () and cpu = Sys.time () in
  let result = f () in
  Printf.printf "%s: %.3fs CPU, %.3fs elapsed\n%!" label (Sys.time () -. cpu) (Unix.gettimeofday () -. start);
  result

let source n =
  let fields = List.init n (fun index -> Printf.sprintf "  field_%d : nat" index) in
  "structure wide =\n" ^ String.concat ",\n" fields

let package n =
  let bootstrap = Bootstrap.create () in
  let module Package = (val bootstrap.structure) in
  let environment = Environment.create bootstrap.state in
  let fields = List.init n (fun index ->
      { Structure_spec.name = Ident.of_string (Printf.sprintf "Bench.field_%d" index); ty = Syntax.nat_type }) in
  Package.define_structure environment { Structure_spec.name = Ident.of_string "Bench.wide"; parameters = []; fields }

(* The quantifier rules over one equation in [n] variables: generalising
   it over all of them and specialising the result again. *)
let quantifiers n =
  let open Kernel in
  let variables = List.init n (fun index -> make_variable (Printf.sprintf "x%d" index, Syntax.nat_type)) in
  let f = make_variable ("f", List.fold_right (fun _ ty -> Syntax.make_function_type (Syntax.nat_type, ty)) variables Syntax.nat_type) in
  let open_law = Conversion.reflexive (Syntax.make_applications (f, variables)) in
  let closed = measure (Printf.sprintf "%d generalisations" n) (fun () -> Logic.generalise_list variables open_law) in
  ignore (measure (Printf.sprintf "%d specialisations" n) (fun () -> Logic.specialise_all closed))

(* The build directory of the executable, [_build/default/bench], locates
   the sources of the library. *)
let library_root =
  List.fold_left Filename.concat (Filename.dirname (Unix.realpath Sys.executable_name))
    [ Filename.parent_dir_name; Filename.parent_dir_name; Filename.parent_dir_name; "src"; "mathematics" ]

(* The declarations of a file: its paragraphs, a line at the margin after a
   blank line starting the next. *)
let declarations text =
  let lines = String.split_on_char '\n' text in
  let finish current acc = match String.trim (String.concat "\n" (List.rev current)) with "" -> acc | text -> text :: acc in
  let rec split previous_blank current acc = function
    | [] -> List.rev (finish current acc)
    | line :: rest when String.trim line = "" -> split true (line :: current) acc rest
    | line :: rest when previous_blank && line.[0] <> ' ' -> split false [ line ] (finish current acc) rest
    | line :: rest -> split false (line :: current) acc rest in
  split false [] [] lines

let library imports files =
  let workspace = Graded_editor.Workspace.create library_root in
  let root = Theory_name.of_string "Bench" in
  let text = "theory Bench where\n\n" ^ String.concat "\n" (List.map (fun name -> "open import " ^ name) imports) ^ "\n" in
  let source = Source.make ~uri:"memory:///Bench.grd" ~version:0 text in
  let read name = if name = root then Ok source else Graded_editor.Workspace.read workspace name in
  let foundation = Foundation.create (Bootstrap.create ()) in
  let entry = measure "imports" (fun () ->
      match Theory_loader.load ~jobs:4 (Theory_loader.create foundation) ~read root with
      | Ok (_, entry) -> entry
      | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)) in
  ignore (List.fold_left (fun theory file ->
      measure file (fun () ->
          List.fold_left (fun theory declaration -> fst (Theory.execute theory declaration))
            theory (declarations (In_channel.with_open_text file In_channel.input_all))))
      entry.Theory_loader.theory files)

(* Load a library theory, then load it again with its source replaced by
   the text of [file], as an edit is rechecked: the theory's unchanged
   leading commands are reused and its imports are not checked again. *)
let edit name file =
  let workspace = Graded_editor.Workspace.create library_root in
  let name = Theory_name.of_string name in
  let original = match Graded_editor.Workspace.read workspace name with
    | Ok source -> source
    | Error message -> failwith message in
  let edited = Source.make ~uri:(Source.uri original) ~version:(Source.version original + 1)
      (In_channel.with_open_text file In_channel.input_all) in
  let cpu () = let times = Unix.times () in times.tms_utime +. times.tms_stime in
  let foundation = Foundation.create (Bootstrap.create ()) in
  let load loader source =
    let reused = ref None and span = ref (0., 0.) and started = ref (0., 0.) in
    let on_progress { Theory_document.checked; _ } = if Option.is_none !reused then reused := Some checked in
    let on_activity = function
      | Theory_loader.Checking checking when checking = name -> started := (Unix.gettimeofday (), cpu ())
      | Theory_loader.Finished finished when finished = name ->
          let wall, processor = !started in
          span := (Unix.gettimeofday () -. wall, cpu () -. processor)
      | _ -> () in
    let read requested = if requested = name then Ok source else Graded_editor.Workspace.read workspace requested in
    let loader = measure "load" (fun () ->
        match Theory_loader.load ~jobs:4 ~on_activity ~on_progress loader ~read name with
        | Ok (loader, _) -> loader
        | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)) in
    Printf.printf "%s: %.3fs checking, %.3fs CPU, %d commands reused\n" (Theory_name.to_string name) (fst !span) (snd !span)
      (Option.value ~default:0 !reused);
    loader in
  let loader = load (Theory_loader.create foundation) original in
  ignore (load loader edited)

(* Read the right-hand sides of a library theory's definitions and the
   one-line statements of its lemmas as terms, [repeat] times, with the
   theory's own notation: the reading alone, without elaboration. A digest
   of what each reads, and of what the first half of each reads, comes
   first, so that two builds of the reader can be compared. *)
let terms name repeat =
  let workspace = Graded_editor.Workspace.create library_root in
  let name = Theory_name.of_string name in
  let source = match Graded_editor.Workspace.read workspace name with Ok source -> source | Error message -> failwith message in
  let foundation = Foundation.create (Bootstrap.create ()) in
  let entry = measure "load" (fun () ->
      match Theory_loader.load ~jobs:4 (Theory_loader.create foundation) ~read:(Graded_editor.Workspace.read workspace) name with
      | Ok (_, entry) -> entry
      | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)) in
  let theory = entry.Theory_loader.theory in
  let notation = Notation.in_scope (Theory.scope theory) (Theory.syntax theory).notation in
  (* The text after the [=] of a one-clause definition's equation. *)
  let right_side declaration =
    let index text pattern from =
      let length = String.length pattern in
      let rec go i = if i + length > String.length text then None
        else if String.sub text i length = pattern then Some i else go (i + 1) in
      go from in
    match index declaration "where\n" 0 with
    | Some where -> (match index declaration " =" where with
        | Some equals -> Some (String.sub declaration (equals + 2) (String.length declaration - equals - 2))
        | None -> None)
    | None -> None in
  (* A declaration without its documentation and attributes. *)
  let bare text =
    String.split_on_char '\n' text
    |> List.filter (fun line -> not (String.starts_with ~prefix:"///" line || String.starts_with ~prefix:"#[" line))
    |> String.concat "\n" in
  (* The text after the keyword of each [shows], [assumes] or [and] line
     of a lemma. *)
  let statements declaration =
    if not (String.starts_with ~prefix:"lemma " declaration || String.starts_with ~prefix:"theorem " declaration) then []
    else String.split_on_char '\n' declaration |> List.filter_map (fun line ->
        let line = String.trim line in
        List.find_map (fun keyword ->
            if String.starts_with ~prefix:keyword line
            then Some (String.sub line (String.length keyword) (String.length line - String.length keyword))
            else None) ["shows "; "assumes "; "and "]) in
  let declarations = List.map bare (declarations (Source.text source)) in
  let sides = List.concat_map statements declarations
              @ List.filter_map right_side (List.filter (String.starts_with ~prefix:"def ") declarations)
              |> List.map (fun text -> Source.whole (Source.make ~uri:"memory:///Term.grd" ~version:0 text)) in
  (* A rendering of a reading, or of why there is none, that does not
     depend on the numbering of choices, so two parsers can be compared by
     what they read. *)
  let render result =
    let buffer = Buffer.create 256 in
    let add = Buffer.add_string buffer in
    let range (range : Source.range) = add (Printf.sprintf "@%d-%d" range.start range.stop) in
    let choices = Hashtbl.create 8 in
    let rec typ (ty : Math_syntax.typ) = range ty.range; match ty.type_node with
      | Type_variable name -> add ("'" ^ name)
      | Type_sorted (name, classes) -> add ("'" ^ name ^ ":"); List.iter (fun (ident, at) -> add (Ident.to_string ident); range at) classes
      | Type_name (ident, arguments) -> add ("(N " ^ Ident.to_string ident); List.iter typ arguments; add ")"
      | Type_constructor (name, arguments) -> add ("(C " ^ name); List.iter typ arguments; add ")"
      | Type_notated (name, ranges, inner) -> add ("(T " ^ name); List.iter range ranges; typ inner; add ")" in
    let binder (b : Math_syntax.binder) =
      add (Printf.sprintf "[%s%b" b.name b.shared); range b.range; Option.iter typ b.annotation; add "]" in
    let rec term (tm : Math_syntax.term) = range tm.range; match tm.node with
      | Name ident -> add ("n:" ^ Ident.to_string ident)
      | Abbreviation name -> add ("?" ^ name)
      | Constant name -> add ("c:" ^ name)
      | Raw_constant ident -> add ("@" ^ Ident.to_string ident)
      | Captured _ -> add "captured"
      | Variable (name, ty) -> add ("(v " ^ name); typ ty; add ")"
      | Typed_constant (name, ty) -> add ("(tc " ^ name); typ ty; add ")"
      | Application (f, x) -> add "(A "; term f; term x; add ")"
      | Abstraction (binders, body) -> add "(L "; List.iter binder binders; term body; add ")"
      | Explicit_abstraction (v, body) -> add "(E "; term v; term body; add ")"
      | Ascription (body, ty) -> add "(: "; term body; typ ty; add ")"
      | Bound name -> add ("b:" ^ name)
      | Pattern_or (p, q) -> add "(| "; term p; term q; add ")"
      | Pattern_as (p, b) -> add "(as "; term p; binder b; add ")"
      | Pattern_when (p, q) -> add "(when "; term p; term q; add ")"
      | Case (scrutinee, arms) -> add "(case "; term scrutinee; List.iter (fun (p, b) -> term p; term b) arms; add ")"
      | Notated (name, ranges, inner) -> add ("(# " ^ name); List.iter range ranges; term inner; add ")"
      | Choice {identity; readings} ->
          let number = match Hashtbl.find_opt choices identity with
            | Some number -> number
            | None -> let number = Hashtbl.length choices in Hashtbl.add choices identity number; number in
          add (Printf.sprintf "(? %d" number); List.iter term readings; add ")" in
    (match result with
     | Ok tm -> term tm
     | Error (diagnostic : Diagnostic.t) -> add (Diagnostic.to_string diagnostic));
    Buffer.contents buffer in
  (* Each side, and its first half, which mostly fails to read. *)
  let halves = List.map (fun (side : Source.range) ->
      let text = Source.slice side in
      let rec boundary index = if index > 0 && Char.code text.[index] land 0xC0 = 0x80 then boundary (index - 1) else index in
      Source.whole (Source.make ~uri:"memory:///Term.grd" ~version:0 (String.sub text 0 (boundary (String.length text / 2))))) sides in
  let digest = Digest.to_hex (Digest.string (String.concat "\n"
      (List.map (fun side -> render (Result.map fst (Math_syntax.parse_term notation side))) (sides @ halves)))) in
  Printf.printf "readings digest %s\n" digest;
  let failures = ref 0 in
  let minor, promoted, _ = Gc.counters () in
  ignore (measure (Printf.sprintf "%d readings, %d times" (List.length sides) repeat) (fun () ->
      for _ = 1 to repeat do
        List.iter (fun side -> match Math_syntax.parse_term notation side with
            | Ok _ -> ()
            | Error _ -> incr failures) sides
      done));
  let minor', promoted', _ = Gc.counters () in
  let per_reading words = words /. float_of_int (max 1 (repeat * List.length sides)) in
  Printf.printf "%d readings failed; %.0f words allocated and %.0f promoted per reading\n" (!failures / max 1 repeat)
    (per_reading (minor' -. minor)) (per_reading (promoted' -. promoted))

let theories names files =
  let workspace = Graded_editor.Workspace.create library_root in
  (* A file's theory is named by its header, [theory NAME where]. *)
  let given = List.map (fun file ->
      let text = In_channel.with_open_text file In_channel.input_all in
      let header = List.find (String.starts_with ~prefix:"theory ") (String.split_on_char '\n' text) in
      let name = List.nth (String.split_on_char ' ' header) 1 in
      Theory_name.of_string name, Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text) files in
  let names = names @ List.map (fun (name, _) -> Theory_name.to_string name) given in
  let roots = List.map Theory_name.of_string names in
  let root = Theory_name.of_string "Bench" in
  let text = "theory Bench where\n\n" ^ String.concat "\n" (List.map (fun name -> "import " ^ name) names) ^ "\n" in
  let source = Source.make ~uri:"memory:///Bench.grd" ~version:0 text in
  let read name =
    if name = root then Ok source
    else match List.assoc_opt name given with Some source -> Ok source | None -> Graded_editor.Workspace.read workspace name in
  let lock = Mutex.create () in
  (* The processor time of the whole process, which while a root is checked
     after its imports is mostly that check's. *)
  let cpu () = let times = Unix.times () in times.tms_utime +. times.tms_stime in
  let started = Hashtbl.create 8 and spans = ref [] in
  let on_activity = function
    | Theory_loader.Checking name when List.mem name roots ->
        Mutex.protect lock (fun () -> Hashtbl.replace started name (Unix.gettimeofday (), cpu ()))
    | Theory_loader.Finished name when List.mem name roots ->
        Mutex.protect lock (fun () ->
            let wall, processor = Hashtbl.find started name in
            spans := (name, Unix.gettimeofday () -. wall, cpu () -. processor) :: !spans)
    | _ -> () in
  let foundation = Foundation.create (Bootstrap.create ()) in
  ignore (measure "load" (fun () ->
      match Theory_loader.load ~jobs:4 ~on_activity (Theory_loader.create foundation) ~read root with
      | Ok _ -> ()
      | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)));
  let stat = Gc.quick_stat () in
  Printf.printf "top heap: %d MB\n" (stat.top_heap_words * (Sys.word_size / 8) / 1048576);
  List.iter (fun (name, wall, processor) ->
      Printf.printf "%s: %.3fs checking, %.3fs CPU\n" (Theory_name.to_string name) wall processor)
    (List.rev !spans)

let () =
  (* The tools' minor heap, so the bench measures what they run with; see
     Runtime_options.tune_runtime. *)
  Gc.set {(Gc.get ()) with minor_heap_size = 8 * 1024 * 1024};
  let arguments = List.tl (Array.to_list Sys.argv) in
  match arguments with
  | "quantifiers" :: sizes -> List.iter (fun n -> quantifiers (int_of_string n)) sizes
  | [ "edit"; name; file ] -> edit name file
  | [ "terms"; name; repeat ] -> terms name (int_of_string repeat)
  | "theories" :: rest ->
      let rec split names = function
        | "--" :: files -> List.rev names, files
        | name :: rest -> split (name :: names) rest
        | [] -> List.rev names, [] in
      let names, files = split [] rest in
      theories names files
  | "library" :: rest ->
      let rec split imports = function
        | "--" :: files -> List.rev imports, files
        | name :: rest -> split (name :: imports) rest
        | [] -> List.rev imports, [] in
      let imports, files = split [] rest in
      library imports files
  | _ ->
  let sizes = List.map int_of_string arguments in
  List.iter (fun n ->
      ignore (measure (Printf.sprintf "%d fields through the package" n) (fun () -> package n));
      let bootstrap = Bootstrap.create () in
      let foundation = Foundation.create bootstrap in
      let theory = Theory.import ~name:(Theory_name.of_string "Bench") foundation [] in
      ignore (measure (Printf.sprintf "%d fields from source" n) (fun () -> Theory.execute theory (source n))))
    sizes
