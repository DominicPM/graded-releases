let theory_prefix = "Test.Sail"

let read_file path = In_channel.with_open_bin path In_channel.input_all

let rec remove path =
  if Sys.is_directory path then begin
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Sys.rmdir path
  end
  else Sys.remove path

(* The words that [sail] allocated, from the statistics that the OCaml
   runtime prints at exit under [OCAMLRUNPARAM=v=0x400]. *)
let allocated_words diagnostics =
  let marker = "allocated_words: " in
  List.find_map (fun line ->
    if String.starts_with ~prefix:marker line then
      int_of_string_opt (String.trim (String.sub line (String.length marker) (String.length line - String.length marker)))
    else None) (String.split_on_char '\n' diagnostics)

let run ?budget ?shards ?decoder_parts ?groups ?(state_wiring = false) ?(lem_diagnostics = false) ?(print_effects = false) ?(bare = false)
    ?(vendor_uint = false) ?(symbolic = false) ?(ocaml_rational_square_root = false)
    ?(relative_file_literals = false) ?(lem_integer_slices = false) ?(ocaml_hex_input = false)
    ?enum_dispatch ?external_events ?external_queries ?finite_widths ?(require_complete = false)
    ?(register_initializers = false) ?(assumptions = false)
    ~left_out ~slice plugin fragment =
  let output = Filename.temp_dir "sail_to_graded" "" in
  let log = Filename.concat output "sail.log" in
  let library = if vendor_uint then begin
      let path = Filename.concat output "vendor-library.tsv" in
      let rows = String.split_on_char '\n' (read_file "../library.tsv") in
      let rows = List.map (fun row ->
        if row = "sail external UInt0\tuint" then "sail external UInt0\tvendor_uint" else row) rows in
      Out_channel.with_open_bin path (fun out -> output_string out (String.concat "\n" rows));
      path
    end else "../library.tsv" in
  (* Added to any parameters the run already has, such as the [R] of a
     determinism check. *)
  let statistics = if budget = None then "" else
      let parameters = Option.to_list (Sys.getenv_opt "OCAMLRUNPARAM") @ ["v=0x400"] in
      "OCAMLRUNPARAM=" ^ Filename.quote (String.concat "," parameters) ^ " " in
  let source = fragment ^ ".sail" in
  let source_arguments =
    if relative_file_literals then ["--graded-source-root"; Sys.getcwd (); Filename.concat (Sys.getcwd ()) source]
    else [source] in
  let command =
    statistics
    ^ Filename.quote_command "sail" ~stdout:log ~stderr:log
      ([ "--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-output-dir"; output;
        "--graded-theory-prefix"; theory_prefix; "--graded-library"; library; "--graded-names"; "../arm/names.tsv";
        "--graded-words"; "../arm/words.tsv";
        "--graded-docs"; "docs.tsv"; "--graded-features"; "features.tsv" ]
      @ (if lem_diagnostics then [ "--graded-lem-diagnostics" ] else [])
      @ (if ocaml_rational_square_root then [ "--graded-square-root"; "ocaml-rational" ] else [])
      @ (if lem_integer_slices then [ "--graded-integer-slices"; "lem-word" ] else [])
      @ (if ocaml_hex_input then [ "--graded-hex-input"; "ocaml" ] else [])
      @ (match enum_dispatch with Some name -> [ "--graded-enum-dispatch"; name ] | None -> [])
      @ (match external_events with Some names -> [ "--graded-external-events"; names ] | None -> [])
      @ (match external_queries with Some names -> [ "--graded-external-queries"; names ] | None -> [])
      @ (match finite_widths with Some names -> [ "--graded-finite-widths"; names ] | None -> [])
      @ (if require_complete then [ "--graded-require-complete" ] else [])
      @ (if register_initializers then [ "--graded-register-initializers" ] else [])
      @ (if print_effects then [ "-D"; "PRINT_EFFECTS" ] else [])
      @ (if symbolic then [ "-D"; "SYMBOLIC" ] else [])
      @ (match slice with Some roots -> [ "--graded-slice"; roots ] | None -> [])
      @ (match shards with Some table -> [ "--graded-shards"; table ] | None -> [])
      @ (match decoder_parts with Some (names, size) ->
           [ "--graded-decoder-parts"; names; "--graded-decoder-part-size"; size ]
         | None -> [])
      @ (match groups with Some table -> [ "--graded-register-groups"; table ] | None -> [])
      @ (if state_wiring then [ "--graded-state-shards" ] else [])
      @ (if bare then [] else [ "prelude.sail" ])
      @ source_arguments)
  in
  let status = Sys.command command in
  let diagnostics = read_file log in
  Sys.remove log;
  if vendor_uint then Sys.remove library;
  if status <> 0 then begin
    prerr_string diagnostics;
    remove output;
    exit status
  end;
  (* The files of the output directory, with those of its subdirectories. *)
  let rec listing directory =
    let names = Sys.readdir (Filename.concat output directory) in
    Array.sort compare names;
    List.concat_map (fun name ->
      let relative = if directory = "" then name else Filename.concat directory name in
      if Sys.is_directory (Filename.concat output relative) then listing relative else [relative]) (Array.to_list names) in
  (* Coverage reports have dedicated graph/selection regressions. Keep the
     source goldens focused on generated theories and their existing metadata,
     rather than repeating the whole-model survey in every source fixture. *)
  let reports = ["functions.tsv"; "constants.tsv"; "types.tsv"; "registers.tsv"; "dependencies.tsv";
                 "sail_sources.tsv"; "translation_inputs.tsv"] in
  let reports = if assumptions then reports else "external_assumptions.tsv" :: reports in
  let files = Array.of_list (List.filter (fun name -> not (List.mem name reports)) (listing "")) in
  (match budget with
   | None when state_wiring ->
       let state_prefix = theory_prefix ^ ".State." in
       Array.iter (fun name ->
         if Filename.check_suffix name ".grd" then
           let wiring = read_file (Filename.concat output name) |> String.split_on_char '\n'
             |> List.filter (fun line ->
               List.exists (fun start -> String.starts_with ~prefix:(start ^ state_prefix ^ "Records.Banks.") line
                   || String.starts_with ~prefix:(start ^ state_prefix ^ "Lenses.Groups.Banks.") line)
                 [ "theory "; "import "; "open import " ]) in
           (* An excerpt, not a whole file: its header says so, and the
              library's golden checks do not read it as source. *)
           if wiring <> [] then Printf.printf "=== %s: wiring\n%s\n" name (String.concat "\n" wiring)) files
   | None -> Array.iter (fun name -> Printf.printf "=== %s\n%s" name (read_file (Filename.concat output name))) files
   | Some words ->
       (* A fragment translated against a budget is too long to compare
          whole: its files are shown by their numbers of lines. *)
       (match allocated_words diagnostics with
        | Some allocated when allocated <= words -> ()
        | Some allocated ->
            Printf.eprintf "sail allocated %d words, over the budget of %d\n" allocated words;
            remove output;
            exit 1
        | None ->
            prerr_endline "sail printed no allocation statistics";
            remove output;
            exit 1);
       Array.iter (fun name ->
         let lines = List.length (String.split_on_char '\n' (read_file (Filename.concat output name))) - 1 in
         Printf.printf "=== %s: %d lines\n" name lines;
         (* The compact budget snapshot still checks which declarations the
            name table exposes, not only how many it contains. *)
         if name = "names.tsv" then print_string (read_file (Filename.concat output name))) files;
       print_endline "=== within the allocation budget");
  (* A fragment that tests a refusal shows what was left out, and why. *)
  if left_out then begin
    let marker = "sail_to_graded: " in
    let reason line =
      let line = String.concat "" (List.map (String.make 1) (List.filter (( <> ) '\000') (List.of_seq (String.to_seq line)))) in
      let n = String.length marker in
      let rec find i =
        if i + n > String.length line then None
        else if String.sub line i n = marker then Some (String.sub line (i + n) (String.length line - i - n))
        else find (i + 1) in
      Option.bind (find 0) (fun text ->
        let words = String.split_on_char ' ' text in
        if List.length words > 2 && List.nth words 1 = "left" && List.nth words 2 = "out:" then Some text else None) in
    print_string "=== left out\n";
    List.iter print_endline (List.filter_map reason (String.split_on_char '\n' diagnostics))
  end;
  remove output

let () =
  match Sys.argv with
  | [| _; plugin; fragment |] -> run ~left_out:false ~slice:None plugin fragment
  | [| _; "--vendor-uint"; plugin; fragment |] -> run ~vendor_uint:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--symbolic"; plugin; fragment |] -> run ~symbolic:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--left-out"; plugin; fragment |] -> run ~left_out:true ~slice:None plugin fragment
  | [| _; "--assumptions"; plugin; fragment |] -> run ~assumptions:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--ocaml-rational-square-root"; plugin; fragment |] ->
      run ~ocaml_rational_square_root:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--relative-file-literals"; plugin; fragment |] ->
      run ~relative_file_literals:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--lem-integer-slices"; plugin; fragment |] ->
      run ~lem_integer_slices:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--ocaml-hex-input"; plugin; fragment |] ->
      run ~ocaml_hex_input:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--enum-dispatch"; name; plugin; fragment |] ->
      run ~enum_dispatch:name ~left_out:true ~slice:None plugin fragment
  | [| _; "--external-events"; events; "--external-queries"; queries; plugin; fragment |] ->
      run ~external_events:events ~external_queries:queries ~assumptions:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--finite-widths"; names; "--slice"; roots; plugin; fragment |] ->
      run ~finite_widths:names ~left_out:true ~slice:(Some roots) plugin fragment
  | [| _; "--finite-widths"; names; plugin; fragment |] ->
      run ~finite_widths:names ~require_complete:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--lem-diagnostics"; plugin; fragment |] -> run ~lem_diagnostics:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--bare-lem-diagnostics"; plugin; fragment |] -> run ~lem_diagnostics:true ~bare:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--lem-diagnostics-effects"; plugin; fragment |] -> run ~lem_diagnostics:true ~print_effects:true ~left_out:true ~slice:None plugin fragment
  | [| _; "--shards"; table; plugin; fragment |] -> run ~shards:table ~left_out:false ~slice:None plugin fragment
  | [| _; "--decoder-parts"; names; size; "--shards"; table; plugin; fragment |] ->
      run ~shards:table ~decoder_parts:(names, size) ~left_out:false ~slice:None plugin fragment
  | [| _; "--register-groups"; table; plugin; fragment |] -> run ~groups:table ~left_out:false ~slice:None plugin fragment
  | [| _; "--state-wiring"; table; plugin; fragment |] ->
      run ~groups:table ~state_wiring:true ~left_out:false ~slice:None plugin fragment
  | [| _; "--register-initializers"; plugin; fragment |] ->
      run ~register_initializers:true ~require_complete:true ~left_out:false ~slice:None plugin fragment
  | [| _; "--slice"; roots; plugin; fragment |] -> run ~left_out:false ~slice:(Some roots) plugin fragment
  | [| _; "--allocation-budget"; words; plugin; fragment |] ->
      run ~budget:(int_of_string words) ~left_out:false ~slice:None plugin fragment
  | _ ->
      prerr_endline "usage: run_fragment [--left-out | --slice ROOTS | --shards TABLE | --register-groups TABLE | --state-wiring TABLE | --allocation-budget WORDS] PLUGIN FRAGMENT";
      exit 2
