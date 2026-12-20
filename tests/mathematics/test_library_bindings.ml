(** Audit source-library bindings without replaying the mathematical library. *)
open Check

let root = "../src/mathematics"

(** The qualified name of every [.grd] file below [root], from its path. *)
let theory_names () =
  List.map (fun path ->
      let relative = String.sub path (String.length root + 1) (String.length path - String.length root - 1) in
      Filename.chop_suffix relative ".grd" |> String.split_on_char '/' |> String.concat ".")
    (Library_fixture.source_files root)

module Names = Set.Make (String)

(** The theory that owns a qualified name: the longest theory name that is
    the name or a prefix of it, if any. *)
let owner theories name =
  let rec shorter candidate =
    if Names.mem candidate theories then Some candidate
    else Option.bind (String.rindex_opt candidate '.') (fun dot -> shorter (String.sub candidate 0 dot)) in
  shorter name

(** The theories an export profile reaches: those it loads, the owners of
    its roots and of the mappings and implementations it selects, and
    everything they import, read from the library's headers. *)
let reach theories (profile : Graded_codegen.Profile.t) =
  (* A root is written [Theory.name], [Theory.*] or [Theory.name : type]. *)
  let name text = match String.index_opt text ' ' with
    | Some space -> String.sub text 0 space
    | None -> text in
  let named = profile.roots @ List.concat_map (fun (implementation : Graded_codegen.Profile.implementation) ->
      implementation.constant :: implementation.equations) profile.implementations
    @ List.concat_map (fun (target : Graded_codegen.Profile.target) ->
        List.map (fun (selection : Graded_codegen.Profile.mapping_selection) -> selection.package) target.mappings)
      profile.targets in
  let seeds = profile.theories @ List.filter_map (fun text -> owner theories (name text)) named in
  let imports theory =
    let path = Filename.concat root (String.concat "/" (String.split_on_char '.' theory) ^ ".grd") in
    let text = In_channel.with_open_bin path In_channel.input_all in
    List.map (fun (name, _) -> Graded.Theory_name.to_string name)
      (Graded_editor.Import_failure.imports (Graded.Source.make ~uri:path ~version:0 text)) in
  let rec visit reached theory =
    if Names.mem theory reached || not (Names.mem theory theories) then reached
    else List.fold_left visit (Names.add theory reached) (imports theory) in
  List.fold_left visit Names.empty seeds

(** For a source the exporter generated, the theories its export reaches.
    It is recognised by the exporter's own header, for the world its
    profile states, and by an export profile in the [profiles] directory
    beside it whose target names its file. A source that only looks
    generated, or that no profile names, is the prover's own. *)
let generated theories path text =
  let directory = Filename.dirname path in
  let stem = Filename.remove_extension (Filename.basename path) in
  let profiles = Filename.concat directory "profiles" in
  let candidates =
    if Sys.file_exists profiles && Sys.is_directory profiles then
      Sys.readdir profiles |> Array.to_list |> List.sort String.compare
      |> List.filter (fun entry -> Filename.check_suffix entry ".toml")
      |> List.map (Filename.concat profiles)
    else [] in
  List.find_map (fun profile_path ->
      match In_channel.with_open_bin profile_path (Graded_codegen.Profile.read ~uri:profile_path) with
      | Error _ -> None
      | Ok profile ->
          let names (target : Graded_codegen.Profile.target) = match target.file with
            | Some file -> Filename.remove_extension file = stem
            | None -> false in
          let header = Graded_codegen.Native_assumptions.header ~world:profile.world ~digest:None in
          let opens = "(* " ^ List.hd header in
          let closes = List.nth header (List.length header - 1) ^ " *)" in
          if List.exists names profile.targets && String.starts_with ~prefix:opens text && contains text closes
          then Some (reach theories profile) else None) candidates

let () =
  run "the prover names no library theory outside its explicit model bindings" (fun () ->
      (* The library outside the prelude can be reorganised without editing
         the prover only while its checker does not name it. The separately
         linked exporter deliberately binds the checked extraction models and
         their datatypes; keep that exception confined to those models and to
         the exporter. A source the exporter generated from a profile names
         the checked definitions it implements, which regenerating it after
         a reorganisation renames; it may name only what its profile
         reaches. Generated vendor bundles are assets, not OCaml source. *)
      let roots = List.sort_uniq String.compare (List.filter_map (fun name ->
          match String.split_on_char '.' name with
          | "Prelude" :: _ | [] -> None
          | root :: _ -> Some root) (theory_names ())) in
      check "the library has top-level theories besides the prelude" (List.mem "Standard" roots);
      let identifier c = match c with 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' | '\'' -> true | _ -> false in
      let names_library literal =
        (* Names and namespace prefixes bind the source library; prose such
           as a CLI help example merely describes it. *)
        String.for_all (fun c -> identifier c || c = '.') literal
        && List.exists (fun root -> literal = root
            || String.starts_with ~prefix:(root ^ ".") literal) roots in
      check "qualified source names are audited" (names_library "Data.List.Basic.map");
      check "help examples are not model bindings"
        (not (names_library "For example, Data.List.Basic.map"));
      let model_binding path literal =
        String.starts_with ~prefix:"../src/codegen/" path
        && List.exists (fun model -> literal = model
            || String.starts_with ~prefix:(model ^ ".") literal)
          ["Data.Boolean.Basic"; "Data.List.Basic"; "Data.Maybe.Basic"; "Language.Extraction"] in
      check "model bindings are confined to the exporter"
        (not (model_binding "../src/language/checker.ml" "Language.Extraction.Boolean.evaluate"));
      check "the exporter cannot bind arbitrary library subjects"
        (not (model_binding "../src/codegen/example.ml" "Geometry.Example.value"));
      (* A generated export names the checked definitions it implements;
         those its profile does not reach are no binding of it. *)
      let theories = Names.of_list (theory_names ()) in
      let reaches = Hashtbl.create 16 in
      let export_binding path text literal =
        let reached = match Hashtbl.find_opt reaches path with
          | Some reached -> reached
          | None -> let reached = generated theories path text in Hashtbl.add reaches path reached; reached in
        match reached, owner theories literal with
        | Some reached, Some theory -> Names.mem theory reached
        | Some _, None | None, _ -> false in
      let solver name = Filename.concat "../src/automation/solvers" name in
      let engine = In_channel.with_open_bin (solver "smt_engine.ml") In_channel.input_all in
      check "a generated export binds what its profile reaches"
        (export_binding (solver "smt_engine.ml") engine "Logic.SMT.Terms.Table.Table");
      check "a generated export binds nothing its profile does not reach"
        (not (export_binding (solver "smt_engine.ml") engine "Geometry.Example.value"));
      check "a profile reaches only what its roots import"
        (not (export_binding (solver "optimisation.ml")
                (In_channel.with_open_bin (solver "optimisation.ml") In_channel.input_all)
                "Logic.SMT.Terms.Table.Table"));
      check "a hand-written source beside the exports binds nothing"
        (not (export_binding (solver "handwritten.ml") "let name = \"Logic.SMT.Terms.Table.Table\"\n"
                "Logic.SMT.Terms.Table.Table"));
      check "a generated header without a profile naming the file binds nothing"
        (not (export_binding (solver "unprofiled.ml") engine "Logic.SMT.Terms.Table.Table"));
      (* The string literals of an OCaml source, with their lines: quoted
         strings too, and those inside comments, which OCaml lexes as well. *)
      let literals text =
        let n = String.length text and found = ref [] and line = ref 1 in
        let i = ref 0 in
        let advance () = if text.[!i] = '\n' then incr line; incr i in
        let string () =
          let start = !line and buffer = Buffer.create 16 in
          advance ();
          while !i < n && text.[!i] <> '"' do
            if text.[!i] = '\\' && !i + 1 < n then (Buffer.add_char buffer text.[!i + 1]; advance ());
            Buffer.add_char buffer text.[!i]; advance ()
          done;
          advance ();
          found := (start, Buffer.contents buffer) :: !found in
        let quoted () =
          let j = ref (!i + 1) in
          while !j < n && (match text.[!j] with 'a'..'z' | '_' -> true | _ -> false) do incr j done;
          if !j < n && text.[!j] = '|' then begin
            let id = String.sub text (!i + 1) (!j - !i - 1) in
            let close = "|" ^ id ^ "}" in
            let start = !line in
            while !i <= !j do advance () done;
            let first = !i in
            while !i < n && not (!i + String.length close <= n && String.sub text !i (String.length close) = close) do advance () done;
            found := (start, String.sub text first (!i - first)) :: !found;
            for _ = 1 to String.length close do if !i < n then advance () done
          end else advance () in
        let character () =
          if !i + 1 < n && text.[!i + 1] = '\\' then begin
            advance (); advance ();
            while !i < n && text.[!i] <> '\'' do advance () done;
            advance ()
          end else if !i + 2 < n && text.[!i + 2] = '\'' then (advance (); advance (); advance ())
          else advance () in
        let depth = ref 0 in
        while !i < n do
          if !i + 1 < n && text.[!i] = '(' && text.[!i + 1] = '*' then (incr depth; advance (); advance ())
          else if !depth > 0 && !i + 1 < n && text.[!i] = '*' && text.[!i + 1] = ')' then (decr depth; advance (); advance ())
          else match text.[!i] with
            | '"' -> string ()
            | '{' -> quoted ()
            | '\'' when !depth = 0 -> character ()
            | _ -> advance ()
        done;
        List.rev !found in
      (* Build directories, which .gitignore leaves out, hold copies of the
         sources of tools built apart, such as the Sail translator. *)
      let rec sources directory =
        Sys.readdir directory |> Array.to_list |> List.sort String.compare |> List.concat_map (fun entry ->
            let path = Filename.concat directory entry in
            if Sys.is_directory path then (if path = root || entry = "_build" then [] else sources path)
            else if path = "../src/presentation/site_assets.ml" then []
            else if Filename.check_suffix entry ".ml" || Filename.check_suffix entry ".mli" then [path]
            else []) in
      let files = sources "../src" @ sources "../bin" in
      check "the prover's sources are found" (List.length files > 100);
      check "build directories are not sources"
        (not (List.exists (fun path -> List.mem "_build" (String.split_on_char '/' path)) files));
      List.iter (fun path ->
          let text = In_channel.with_open_bin path In_channel.input_all in
          List.iter (fun (line, literal) ->
              if names_library literal && not (model_binding path literal || export_binding path text literal) then
                check (Printf.sprintf "%s:%d names a library theory outside the prelude: %S" path line literal) false)
            (literals text)) files);
  finish ()
