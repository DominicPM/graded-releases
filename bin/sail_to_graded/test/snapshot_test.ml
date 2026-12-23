let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)
let read path = In_channel.with_open_bin path In_channel.input_all

(* The serialized manifest uses Sail file handles, which are integer IDs. *)
type source_manifest = {
  files : (string * Digest.t option) list;
  handles : (int * string) list;
  _splices : string list;
  _inline_splice : bool;
}

let rec remove path =
  if (Unix.lstat path).st_kind = Unix.S_DIR then begin
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Sys.rmdir path
  end else Sys.remove path

let contains text fragment =
  let n = String.length fragment in
  let rec search i =
    i + n <= String.length text
    && (String.sub text i n = fragment || search (i + 1)) in
  search 0

let () =
  if Array.length Sys.argv <> 3 then failwith "expected the Sail plugin and dummy plugin paths";
  let cwd = Sys.getcwd () in
  let plugin = if Filename.is_relative Sys.argv.(1) then Filename.concat cwd Sys.argv.(1) else Sys.argv.(1) in
  let dummy = if Filename.is_relative Sys.argv.(2) then Filename.concat cwd Sys.argv.(2) else Sys.argv.(2) in
  let dir = Filename.temp_dir "graded-snapshot" "" in
  Sys.chdir dir;
  Fun.protect ~finally:(fun () -> Sys.chdir cwd; remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source = file "main.sail" and inner = file "inner.sail" in
    let nested = file "nested.sail" and optional = file "optional.sail" in
    let first = file "first.sail" and second = file "second.save" and log = file "sail.log" in
    let main = "$include \"inner.sail\"\n$ifdef NEVER_DEFINED\n$include \"optional.sail\"\n$endif\nval Test : unit -> bool\nfunction Test () = true\n" in
    let nested_original = "$define SNAPSHOT_TEST\n" in
    write source main;
    write inner "$include \"nested.sail\"\n";
    write nested nested_original;
    let run_with_plugin ?(flag = "--plugin") ?directory selected_plugin args =
      let command, prefix = match directory with
        | None -> ("sail", [])
        | Some path -> ("env", ["-u"; "SAIL_NO_PLUGINS"; "SAIL_PLUGIN_DIR=" ^ path;
                                "GRADED_TEST_PLUGIN_MARKER=" ^ file "plugin-marker"; "sail"]) in
      let command = Filename.quote_command command ~stdout:log ~stderr:log
        (prefix @ [flag; selected_plugin; "--graded"; "--graded-allow-partial"] @ args) in
      let status = Sys.command command in
      (status, read log) in
    let run args = run_with_plugin plugin args in
    let older = file "older.save" in
    write older "sail_to_graded saved model 7\n";
    (match run ["--graded-load-ast"; older; "--graded-save-ast"; file "refused.save"] with
     | 0, _ -> failwith "an older snapshot format was accepted"
     | _, diagnostic when contains diagnostic "not a saved model of this format" -> ()
     | _, diagnostic -> failwith ("unexpected old-format refusal: " ^ diagnostic));
    let succeeds args =
      match run args with
      | 0, _ -> ()
      | _, diagnostic -> failwith ("unexpected Sail failure: " ^ diagnostic) in
    let refuses args =
      match run args with
      | 0, _ -> failwith "a changed include was accepted"
      | _, diagnostic when contains diagnostic "has changed since it was saved" -> ()
      | _, diagnostic -> failwith ("unexpected refusal: " ^ diagnostic) in
    (match run ["--graded-save-ast"; file "missing/model.save"; "main.sail"] with
     | 0, _ -> failwith "a failed snapshot save reported success"
     | _, diagnostic when contains diagnostic "the model was not saved" -> ()
     | _, diagnostic -> failwith ("unexpected save failure: " ^ diagnostic));
    (match run ["--graded-save-ast"; source; "main.sail"] with
     | 0, _ -> failwith "saving over a model source succeeded"
     | _, diagnostic when contains diagnostic "destination is a model source or executable input" -> ()
     | _, diagnostic -> failwith ("unexpected overwrite failure: " ^ diagnostic));
    if read source <> main then failwith "saving over a model source changed it";
    let source_link = file "source-link" in
    Unix.symlink "main.sail" source_link;
    (match run ["--graded-save-ast"; source_link; "main.sail"] with
     | 0, _ -> failwith "saving through a source alias succeeded"
     | _, diagnostic when contains diagnostic "destination is a model source or executable input" -> ()
     | _, diagnostic -> failwith ("unexpected alias failure: " ^ diagnostic));
    if (Unix.lstat source_link).st_kind <> Unix.S_LNK then failwith "saving replaced the source alias";
    (match run ["--graded-save-ast"; optional; "main.sail"] with
     | 0, _ -> failwith "saving over an absent include succeeded"
     | _, diagnostic when contains diagnostic "destination is a model source or executable input" -> ()
     | _, diagnostic -> failwith ("unexpected overwrite failure: " ^ diagnostic));
    if Sys.file_exists optional then failwith "saving created an absent include";
    succeeds ["--graded-save-ast"; first; "main.sail"];
    let saved = read first in
    let manifest_start = String.index saved '\n' + 1 in
    let manifest_end = manifest_start + Marshal.total_size (Bytes.of_string saved) manifest_start in
    let broken = file "broken.save" in
    let refuses_broken expected =
      match run ["--graded-load-ast"; broken; "--graded-save-ast"; file "refused.save"] with
      | 0, _ -> failwith "a damaged snapshot was accepted"
      | _, diagnostic when contains diagnostic "is refused" && contains diagnostic expected -> ()
      | _, diagnostic -> failwith ("unexpected damaged-snapshot failure: " ^ diagnostic) in
    write broken (String.sub saved 0 manifest_start);
    refuses_broken "manifest is truncated";
    write broken (String.sub saved 0 manifest_end);
    refuses_broken "model is truncated";
    write broken (String.sub saved 0 manifest_start ^ "not a marshaled manifest");
    refuses_broken "manifest cannot be read";
    let names = file "names.sail" in
    write names "Test\tchosen_test\n";
    succeeds ["--graded-names"; names; "--graded-save-ast"; file "with-names.save"; "main.sail"];
    succeeds ["--graded-names=" ^ names; "--graded-save-ast"; file "with-names-inline.save"; "main.sail"];
    (* A valued option belonging to another Sail target is still not a
       source, even when its argument ends in .sail. *)
    let other_option = file "c-header.sail" and other_save = file "other-option.save" in
    succeeds ["--c-include"; other_option; "--graded-save-ast"; other_save; "main.sail"];
    write other_option "not Sail source\n";
    succeeds ["--graded-load-ast"; other_save; "--graded-save-ast"; file "other-option-copy.save"];
    let changed_plugin = file "changed.cmxs" in
    write changed_plugin (read plugin ^ "x");
    let original_plugin = Digest.file changed_plugin in
    (match run_with_plugin changed_plugin ["--graded-save-ast"; changed_plugin; "main.sail"] with
     | 0, _ -> failwith "saving over a plugin succeeded"
     | _, diagnostic when contains diagnostic "destination is a model source or executable input" -> ()
     | _, diagnostic -> failwith ("unexpected plugin overwrite failure: " ^ diagnostic));
    if Digest.file changed_plugin <> original_plugin then failwith "saving changed the plugin";
    (match run_with_plugin changed_plugin ["--graded-load-ast"; first; "--graded-save-ast"; file "refused.save"] with
     | 0, _ -> failwith "a changed plugin was accepted"
     | _, diagnostic when contains diagnostic "different plugins" -> ()
     | _, diagnostic -> failwith ("unexpected plugin refusal: " ^ diagnostic));
    (* The saved model is keyed on the front end of the plugin, not on its file:
       a rebuilt plugin of the same name is accepted, and a model made by a
       different front end is refused. *)
    let rebuilt_directory = file "rebuilt" in
    Unix.mkdir rebuilt_directory 0o700;
    let rebuilt = Filename.concat rebuilt_directory "sail_plugin_graded.cmxs" in
    write rebuilt (read plugin ^ "x");
    (match run_with_plugin rebuilt ["--graded-load-ast"; first; "--graded-save-ast"; file "rebuilt.save"] with
     | 0, _ -> ()
     | _, diagnostic -> failwith ("a rebuilt plugin with the same front end was refused: " ^ diagnostic));
    let (executable, plugins, front, manifest) =
      (Marshal.from_string saved manifest_start :
         (string * Digest.t) * Digest.t list * string * source_manifest) in
    write broken
      (String.sub saved 0 manifest_start
       ^ Marshal.to_string (executable, plugins, front ^ "x", manifest) []
       ^ String.sub saved manifest_end (String.length saved - manifest_end));
    (match run ["--graded-load-ast"; broken; "--graded-save-ast"; file "refused.save"] with
     | 0, _ -> failwith "a model made by a different front end was accepted"
     | _, diagnostic when contains diagnostic "different front end" -> ()
     | _, diagnostic -> failwith ("unexpected front-end refusal: " ^ diagnostic));
    let alias_save = file "plugin-alias.save" in
    (match run_with_plugin ~flag:"-plugin" plugin ["--graded-save-ast"; alias_save; "main.sail"] with
     | 0, _ -> () | _, diagnostic -> failwith ("cannot save with plugin alias: " ^ diagnostic));
    (match run_with_plugin ~flag:"-plugin" changed_plugin ["--graded-load-ast"; alias_save; "--graded-save-ast"; file "refused.save"] with
     | 0, _ -> failwith "a changed plugin loaded through an alias was accepted"
     | _, diagnostic when contains diagnostic "different plugins" -> ()
     | _, diagnostic -> failwith ("unexpected alias plugin refusal: " ^ diagnostic));
    let plugin_dir = file "plugins" in
    Unix.mkdir plugin_dir 0o700;
    let automatic = Filename.concat plugin_dir "dummy.cmxs" and automatic_save = file "automatic.save" in
    write automatic (read dummy);
    (match run_with_plugin ~directory:plugin_dir plugin ["--graded-save-ast"; automatic_save; "main.sail"] with
     | 0, _ -> () | _, diagnostic -> failwith ("cannot save with automatic plugin: " ^ diagnostic));
    if read (file "plugin-marker") <> "loaded" then failwith "the automatic plugin did not load";
    write automatic (read dummy ^ "x");
    (match run_with_plugin ~directory:plugin_dir plugin ["--graded-load-ast"; automatic_save; "--graded-save-ast"; file "refused.save"] with
     | 0, _ -> failwith "a changed automatic plugin was accepted"
     | _, diagnostic when contains diagnostic "different plugins" -> ()
     | _, diagnostic -> failwith ("unexpected automatic plugin refusal: " ^ diagnostic));
    let custom = file "model.custom" and custom_save = file "custom.save" in
    write custom "val Custom : unit -> bool\nfunction Custom () = true\n";
    (match run_with_plugin ~directory:plugin_dir plugin ["--graded-save-ast"; custom_save; custom] with
     | 0, _ -> failwith "accepted a source handled by a plugin"
     | _, diagnostic when contains diagnostic "cannot inspect non-Sail source" -> ()
     | _, diagnostic -> failwith ("unexpected custom-source refusal: " ^ diagnostic));
    if Sys.file_exists custom_save then failwith "saved an untracked custom source";
    let custom_project = file "custom.project" in
    write custom_project "Custom {\n  files model.custom\n}\n";
    (match run_with_plugin ~directory:plugin_dir plugin
        ["--project"; custom_project; "--all-modules"; "--graded-save-ast"; custom_save] with
     | 0, _ -> failwith "accepted a project source handled by a plugin"
     | _, diagnostic when contains diagnostic "cannot inspect non-Sail source" -> ()
     | _, diagnostic -> failwith ("unexpected custom-project refusal: " ^ diagnostic));
    if Sys.file_exists custom_save then failwith "saved an untracked custom project source";
    succeeds ["--graded-load-ast"; first; "--graded-save-ast"; second];
    write nested "$define CHANGED\n";
    refuses ["--graded-load-ast"; first; "--graded-save-ast"; file "refused.save"];
    refuses ["--graded-load-ast"; second; "--graded-save-ast"; file "refused.save"];
    write nested nested_original;
    write optional "/* previously absent conditional include */\n";
    refuses ["--graded-load-ast"; first; "--graded-save-ast"; file "refused.save"];
    Sys.remove optional;
    succeeds ["--graded-load-ast"; first; "--graded-save-ast"; file "restored.save"];
    let inline_source = file "inline.sail" and config = file "model.json" and inline_save = file "inline.save" in
    write (file "inline-option.sail") "$option --config model.json\n";
    write inline_source "$include \"inline-option.sail\"\ntype xlen : Int = config arch.xlen\nval Configured : unit -> int\nfunction Configured () = sizeof(xlen)\n";
    write config "{\"arch\":{\"xlen\":3}}\n";
    succeeds ["--graded-save-ast"; inline_save; "inline.sail"];
    write config "{\"arch\":{\"xlen\":4}}\n";
    refuses ["--graded-load-ast"; inline_save; "--graded-save-ast"; file "refused.save"];
    let inline_splice = file "inline-splice.txt" and inline_splice_save = file "inline-splice.save" in
    write inline_splice "function Test () = false\n";
    write (file "inline-splice.sail") "$option --splice inline-splice.txt\nval Test : unit -> bool\nfunction Test () = true\n";
    succeeds ["--graded-save-ast"; inline_splice_save; "inline-splice.sail"];
    write inline_splice "function Test () = true\n";
    refuses ["--graded-load-ast"; inline_splice_save; "--graded-save-ast"; file "refused.save"];
    let inline_plugin = file "inline-plugin.cmxs" and inline_plugin_save = file "inline-plugin.save" in
    write inline_plugin (read dummy);
    write (file "inline-plugin.sail") "$option --plugin inline-plugin.cmxs\nval Test : unit -> bool\nfunction Test () = true\n";
    succeeds ["--graded-save-ast"; inline_plugin_save; "inline-plugin.sail"];
    write inline_plugin (read dummy ^ "x");
    refuses ["--graded-load-ast"; inline_plugin_save; "--graded-save-ast"; file "refused.save"];
    let a = file "a" and b = file "b" and shared = file "shared.sail" in
    Unix.mkdir a 0o700;
    Unix.mkdir b 0o700;
    write shared "$include \"nested.sail\"\n$ifdef NEVER_DEFINED\n$include \"../a/base.sail\"\n$endif\n";
    Unix.symlink "../shared.sail" (Filename.concat a "base.sail");
    Unix.symlink "../shared.sail" (Filename.concat b "base.sail");
    write (Filename.concat a "nested.sail") "$define FIRST\n";
    write (Filename.concat b "nested.sail") "$define SECOND\n";
    write (file "aliases.sail")
      "$ifdef NEVER_DEFINED\n$include \"a/base.sail\"\n$endif\n$include \"b/base.sail\"\nval AliasTest : unit -> bool\n$ifdef SECOND\nfunction AliasTest () = true\n$else\nfunction AliasTest () = false\n$endif\n";
    let alias_save = file "aliases.save" in
    succeeds ["--graded-save-ast"; alias_save; "aliases.sail"];
    write (Filename.concat b "nested.sail") "$define CHANGED\n";
    refuses ["--graded-load-ast"; alias_save; "--graded-save-ast"; file "refused.save"];
    let splice = file "override.txt" and splice_save = file "splice.save" in
    write splice "function Test () = false\n";
    succeeds ["--splice"; splice; "--graded-save-ast"; splice_save; "main.sail"];
    write splice "function Test () = true\n";
    refuses ["--graded-load-ast"; splice_save; "--graded-save-ast"; file "refused.save"];
    let project = file "model.project" and project_save = file "project.save" in
    let project_text = "Test {\n  files main.sail\n}\n" in
    write project project_text;
    succeeds ["--project=" ^ project; "--all-modules"; "--graded-save-ast"; project_save];
    let legacy_project_save = file "legacy-project.save" in
    succeeds ["-project"; project; "--all-modules"; "--graded-save-ast"; legacy_project_save];
    let positional_project = file "positional.sail_project" and positional_save = file "positional.save" in
    write positional_project project_text;
    succeeds ["--all-modules"; "--graded-save-ast"; positional_save; positional_project];
    write nested "$define PROJECT_CHANGED\n";
    refuses ["--graded-load-ast"; project_save; "--graded-save-ast"; file "refused.save"];
    write nested nested_original;
    write project (project_text ^ "/* changed project */\n");
    refuses ["--graded-load-ast"; project_save; "--graded-save-ast"; file "refused.save"];
    refuses ["--graded-load-ast"; legacy_project_save; "--graded-save-ast"; file "refused.save"];
    write positional_project (project_text ^ "/* changed project */\n");
    refuses ["--graded-load-ast"; positional_save; "--graded-save-ast"; file "refused.save"];
    (* Unsupported fields must stay refused after loading a saved model. *)
    let split = file "split.sail" and split_save = file "split.save" in
    let prelude = Filename.concat cwd "prelude.sail" in
    let library = Filename.concat cwd "../library.tsv" in
    write split "bitfield SplitType : bits(64) = { ordinary : 0, split : (15 .. 10 @ 26 .. 25) }\n";
    succeeds ["--graded-save-ast"; split_save; prelude; split];
    let split_output = file "split-output" in
    (match run ["--graded-load-ast"; split_save; "--graded-output-dir"; split_output;
                "--graded-theory-prefix"; "Test.Saved"; "--graded-library"; library] with
     | 0, diagnostic when not (contains diagnostic "SplitType left out") -> ()
     | _, diagnostic -> failwith ("saved split layout was not translated: " ^ diagnostic));
    if not (contains (read (Filename.concat split_output "Types.grd")) "def split_split") then
      failwith "saved split layout did not retain its field";
    (* A second target in one Sail process must not inherit the first model's
       one-bit field classifications, function metadata or generated names. *)
    let model_a = file "cache-a.sail" and model_b = file "cache-b.sail" in
    let save_a = file "cache-a.save" and save_b = file "cache-b.save" in
    write model_a "bitfield CustomType : bits(8) = { piece : 0 }\nval ReadCustom : CustomType -> bits(1)\nfunction ReadCustom(x) = x[piece]\n";
    write model_b "bitfield CustomType : bits(8) = { piece : 3 .. 2 }\nval ReadCustom : CustomType -> bits(2)\nfunction ReadCustom(x) = x[piece]\n";
    succeeds ["--graded-save-ast"; save_a; prelude; model_a];
    succeeds ["--graded-save-ast"; save_b; prelude; model_b];
    let baseline = file "cache-fresh" and switched = file "cache-switched" in
    let generate output = ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Cache"; "--graded-library"; library] in
    (* A fieldless bitfield used by a register initializer is a backend
       representation choice and follows the replay's options. *)
    let reset = file "reset.sail" in
    write reset "bitfield ResetWord : bits(8) = {}\nregister ResetRegister : ResetWord = Mk_ResetWord(0xCA)\n";
    let plain = file "reset-plain" and initialized = file "reset-initialized" in
    let plain_save = file "reset-plain.save" and initialized_save = file "reset-initialized.save" in
    let replay_plain = file "reset-replay-plain" and replay_initialized = file "reset-replay-initialized" in
    let init = "--graded-register-initializers" in
    succeeds (generate plain @ ["--graded-save-ast"; plain_save; prelude; reset]);
    succeeds (generate initialized @ [init; "--graded-save-ast"; initialized_save; prelude; reset]);
    succeeds (generate replay_plain @ ["--graded-load-ast"; initialized_save]);
    succeeds (generate replay_initialized @ [init; "--graded-load-ast"; plain_save]);
    let compare_outputs direct replay =
      let files dir = Array.to_list (Sys.readdir dir) |> List.sort String.compare in
      if files direct <> files replay then failwith "replaying a register-initializer model changed the output files";
      List.iter (fun name ->
        if read (Filename.concat direct name) <> read (Filename.concat replay name) then
          failwith ("replaying a register-initializer model changed " ^ name)) (files direct) in
    compare_outputs plain replay_plain;
    compare_outputs initialized replay_initialized;
    succeeds (["--graded-load-ast"; save_b] @ generate baseline);
    let script = file "cache-switch.script" in
    write script (":option --graded-load-ast " ^ save_b ^ "\n:target graded, test\n");
    succeeds (["--graded-load-ast"; save_a; "--is"; script] @ generate switched);
    List.iter (fun name ->
      if read (Filename.concat baseline name) <> read (Filename.concat switched name) then
        failwith ("a prior model changed generated " ^ name))
      ["Types.grd"; "State.grd"; "Functions.grd"; "names.tsv"];
    (* Diagnostic selection is an invocation property, not saved AST
       provenance, and can be disabled for a later target in one process. *)
    let diag_source = file "diagnostic.sail" and diag_save = file "diagnostic.save" in
    let diag_cold = file "diagnostic-cold" in
    write diag_source "val Print : unit -> unit\nfunction Print () = print_endline(\"x\")\n";
    succeeds (["--graded-lem-diagnostics"; "--graded-save-ast"; diag_save; prelude; diag_source] @ generate diag_cold);
    let diag_plain = file "diagnostic-plain" and diag_selected = file "diagnostic-selected" in
    succeeds (["--graded-load-ast"; diag_save] @ generate diag_plain);
    succeeds (["--graded-load-ast"; diag_save; "--graded-lem-diagnostics"] @ generate diag_selected);
    let functions output = read (Filename.concat output "Functions.grd") in
    (* A scattered clause retains the location of its own file after Sail
       consolidates the definition. That file need not own any definition. *)
    let paths = file "paths.sail" and paths_save = file "paths.save" in
    write paths
      "$ifdef UNUSED_PATH\n$include \"optional-path.sail\"\n$endif\nval MacroPath : bool -> string\nscattered function MacroPath\nfunction clause MacroPath(false) = \"authored\"\n$include \"path-clause.sail\"\nend MacroPath\n";
    write (file "path-clause.sail") "function clause MacroPath(true) = __FILE__\n";
    let paths_direct = file "paths-direct" and paths_replay = file "paths-replay" in
    let from_root output = generate output @ ["--graded-source-root"; dir] in
    succeeds (from_root paths_direct @ ["--graded-save-ast"; paths_save; prelude; paths]);
    succeeds (from_root paths_replay @ ["--graded-load-ast"; paths_save]);
    let paths_snapshot = read paths_save in
    let (_, _, _, path_manifest) =
      (Marshal.from_string paths_snapshot (String.index paths_snapshot '\n' + 1) :
         (string * Digest.t) * Digest.t list * string * source_manifest) in
    if not (List.exists (fun (_, path) -> path = file "path-clause.sail") path_manifest.handles) then
      failwith "the saved source table omitted the scattered clause's file";
    let direct = functions paths_direct in
    if not (contains direct "\"path-clause.sail\"") then
      failwith "the scattered clause's source file was not translated relative to the root";
    if functions paths_replay <> direct then
      failwith "a saved scattered clause changed the source-file literal";
    let sources output = read (Filename.concat output "sail_sources.tsv") in
    let clause_digest = Digest.BLAKE256.to_hex (Digest.BLAKE256.file (file "path-clause.sail")) in
    if not (contains (sources paths_direct) ("model\tpath-clause.sail\t" ^ clause_digest ^ "\n")) then
      failwith "the source inventory omitted the scattered clause or its digest";
    if not (contains (sources paths_direct) "model\toptional-path.sail\tabsent\n") then
      failwith "the source inventory omitted an absent conditional include";
    if sources paths_direct <> sources paths_replay then
      failwith "loading the same model changed its source inventory";
    if contains (functions diag_plain) "def print :" ||
       contains (functions diag_plain) "Diagnostic contract:" then
      failwith "loading a saved model inherited the diagnostic contract";
    if not (contains (functions diag_selected) "def print :") ||
       not (contains (functions diag_selected) "Diagnostic contract:") then
      failwith "the selected diagnostic contract was not used";
    let assumptions output = read (Filename.concat output "external_assumptions.tsv") in
    if not (contains (assumptions diag_selected) "print_endline\tsequential_diagnostic\tlem\tprint_endline\t") ||
       contains (assumptions diag_plain) "print_endline\t" then
      failwith "the assumptions did not reflect the selected diagnostic contract";
    if assumptions diag_cold <> assumptions diag_selected then
      failwith "loading the same model changed its external assumptions";
    let translation_inputs output = read (Filename.concat output "translation_inputs.tsv") in
    let library_digest = Digest.BLAKE256.to_hex (Digest.BLAKE256.file library) in
    if not (contains (translation_inputs diag_selected) ("table\tlibrary\t" ^ library_digest ^ "\n")) then
      failwith "the translation inventory omitted the library table digest";
    if translation_inputs diag_cold <> translation_inputs diag_selected then
      failwith "loading the same model changed its translation inputs";
    if not (contains (translation_inputs diag_selected) "option\tlem_diagnostics\ttrue\n") ||
       not (contains (translation_inputs diag_plain) "option\tlem_diagnostics\tfalse\n") then
      failwith "the translation inventory did not report the active diagnostic setting";
    let diag_switched = file "diagnostic-switched" and script = file "diagnostic-switch.script" in
    write script (":option --graded-no-lem-diagnostics\n:target graded, test\n");
    succeeds (["--graded-load-ast"; diag_save; "--graded-lem-diagnostics"; "--is"; script] @ generate diag_switched);
    if functions diag_plain <> functions diag_switched || assumptions diag_plain <> assumptions diag_switched then
      failwith "a later target retained a disabled diagnostic contract";
    (* A referenced source-defined library function remains available across
       a snapshot; the symbolic external-only model remains refused. *)
    let library_body = file "library-body.sail" and library_save = file "library-body.save" in
    write library_body "$include <concurrency_interface.sail>\nregister Target : bits(64)\nval Announce : unit -> unit\nfunction Announce () = sail_branch_announce(64, Target)\n";
    succeeds ["--graded-save-ast"; library_save; prelude; library_body];
    let channel = open_in_bin library_save in
    let _ = input_line channel in
    let (_, _, _, library_manifest) =
      (Marshal.from_channel channel :
         (string * Digest.t) * Digest.t list * string * source_manifest) in
    close_in channel;
    if not (List.exists (fun (path, digest) ->
        String.ends_with ~suffix:"concurrency_interface/common.sail" path && Option.is_some digest) library_manifest.files) then
      failwith "the retained Sail library source was not fingerprinted";
    let direct_library = file "library-direct" and saved_library = file "library-saved" in
    succeeds (generate direct_library @ [prelude; library_body]);
    succeeds (["--graded-load-ast"; library_save] @ generate saved_library);
    if functions direct_library <> functions saved_library ||
       not (contains (functions saved_library) "def sail_branch_announce :") ||
       not (contains (functions saved_library) "def announce :") then
      failwith "a saved source-defined Sail library function was lost";
    let symbolic_library = file "library-symbolic" in
    succeeds (["-D"; "SYMBOLIC"] @ generate symbolic_library @ [prelude; library_body]);
    if contains (functions symbolic_library) "def announce :" then
      failwith "a symbolic external-only library function was admitted";
    write source (main ^ "/* changed top-level source */\n");
    refuses ["--graded-load-ast"; first; "--graded-save-ast"; file "refused.save"])
