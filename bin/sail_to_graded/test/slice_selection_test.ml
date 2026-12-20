(* A selected root must exist and its translation status must be explicit. *)
let read path = In_channel.with_open_bin path In_channel.input_all

let contains text part =
  let length = String.length part in
  let rec search index = index + length <= String.length text &&
    (String.sub text index length = part || search (index + 1)) in
  search 0

let () =
  let plugin = Sys.argv.(1) in
  let directory = Filename.temp_dir "sail-selection" "" in
  let log = Filename.concat directory "sail.log" in
  let output name = Filename.concat directory name in
  let run ?(names = "../arm/names.tsv") ?(complete = false) ?(square_root = "source")
      ?(keep_registers = false) ?implementation_integers name roots fragment =
    let arguments = ["--no-memo-z3"; "--plugin"; plugin; "--graded";
      "--graded-output-dir"; output name; "--graded-theory-prefix"; "Test.Sail";
      "--graded-library"; "../library.tsv"; "--graded-names"; names;
      "--graded-words"; "../arm/words.tsv"; "--graded-docs"; "docs.tsv";
      "--graded-features"; "features.tsv"; "--graded-square-root"; square_root] @
      (if complete then ["--graded-require-complete"] else []) @
      (if keep_registers then ["--graded-keep-registers"] else []) @
      (match implementation_integers with None -> [] | Some names -> ["--graded-implementation-integers"; names]) @
      (match roots with None -> [] | Some roots -> ["--graded-slice"; roots]) @
      ["prelude.sail"; fragment ^ ".sail"] in
    let status = Sys.command (Filename.quote_command "sail" ~stdout:log ~stderr:log arguments) in
    status, read log in
  let status, diagnostic = run "unknown" (Some "ExceptionClass,NoSuchInstruction") "sliced_layouts" in
  assert (status <> 0 && contains diagnostic "unknown slice function: NoSuchInstruction");
  assert (not (Sys.file_exists (output "unknown")));
  let status, _ = run "empty" (Some " , ") "sliced_layouts" in
  assert (status <> 0 && not (Sys.file_exists (output "empty")));
  let status, diagnostic = run "known" (Some " ExceptionClass , SpecificSyndrome ") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  let selection = read (Filename.concat (output "known") "selection.tsv") in
  assert (selection = "# sail\tstatus\tdetail\nExceptionClass\ttranslated\texception_class\nSpecificSyndrome\ttranslated\tspecific_syndrome\n");
  let inventory = read (Filename.concat (output "known") "types.tsv") in
  assert (contains inventory "ESRType\ttranslated\t");
  let dependencies = read (Filename.concat (output "known") "dependencies.tsv") in
  assert (contains dependencies "function\t_get_ESRType_EC\ttype\tESRType\n");
  let reports = ["functions.tsv"; "constants.tsv"; "types.tsv"; "registers.tsv"; "dependencies.tsv"] in
  let before = List.map (fun file -> read (Filename.concat (output "known") file)) reports in
  let status, diagnostic = run "known" (Some "SpecificSyndrome,ExceptionClass") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  assert (List.map (fun file -> read (Filename.concat (output "known") file)) reports = before);
  let status, diagnostic = run "refused" (Some "CallReadExternal") "unimplemented_external" in
  if status <> 0 then failwith diagnostic;
  let selection = read (Filename.concat (output "refused") "selection.tsv") in
  assert (contains selection "CallReadExternal\trefused\t");
  assert (contains selection "ReadExternal");
  let inventory = read (Filename.concat (output "refused") "functions.tsv") in
  assert (contains inventory "CallReadExternal\trefused\t");
  let status, diagnostic = run "inline" (Some "_get_ESRType_EC") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  let selection = read (Filename.concat (output "inline") "selection.tsv") in
  assert (contains selection "_get_ESRType_EC\tinline\trepresented by translated bitfield ESRType");
  let inventory = read (Filename.concat (output "inline") "functions.tsv") in
  assert (contains inventory "ExceptionClass\tnot_selected\t");
  let status, diagnostic = run "external" (Some "eq_any") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  let selection = read (Filename.concat (output "external") "selection.tsv") in
  assert (contains selection "eq_any\texternal\tuses the selected external library correspondence");
  let inventory = read (Filename.concat (output "external") "types.tsv") in
  assert (contains inventory "ESRType\tnot_selected\t");
  let status, diagnostic = run "known" None "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  assert (not (Sys.file_exists (Filename.concat (output "known") "selection.tsv")));
  let inventory = read (Filename.concat (output "known") "functions.tsv") in
  assert (contains inventory "ExceptionClass\ttranslated\texception_class");
  assert (not (contains inventory "\tnot_selected\t"));
  let status, diagnostic = run "constants" None "missing_constants" in
  if status <> 0 then failwith diagnostic;
  let inventory = read (Filename.concat (output "constants") "constants.tsv") in
  assert (contains inventory "Good\ttranslated\tgood");
  assert (contains inventory "RootTwo\trefused\t");
  let dependencies = read (Filename.concat (output "constants") "dependencies.tsv") in
  assert (contains dependencies "function\tReadRoot\tconstant\tRootTwo\n");
  assert (contains dependencies "constant\tTwiceRoot\tconstant\tRootTwo\n");
  assert (contains inventory "OnePart\trefused\t");
  let status, diagnostic = run "constants" (Some "ReadGood") "missing_constants" in
  if status <> 0 then failwith diagnostic;
  let inventory = read (Filename.concat (output "constants") "constants.tsv") in
  assert (contains inventory "Good\ttranslated\tgood");
  assert (contains inventory "RootTwo\tnot_selected\t");
  assert (read (Filename.concat (output "constants") "dependencies.tsv") = dependencies);
  let status, diagnostic = run ~complete:true "initializers" (Some "ReadGate") "recursive_calls" in
  if status <> 0 then failwith diagnostic;
  let read_report file = read (Filename.concat (output "initializers") file) in
  assert (contains (read_report "registers.tsv") "Gate\ttranslated\t");
  assert (contains (read_report "functions.tsv") "InitializeGate\tnot_selected\t");
  let status, diagnostic = run ~complete:true ~implementation_integers:"BreakpointCount"
      "parameter" (Some "ReadCount") "implementation_integers" in
  if status <> 0 then failwith diagnostic;
  let emitted file = read (Filename.concat (output "parameter") file) in
  assert (contains (emitted "Functions.grd") "breakpoint_count = query_choice BreakpointCount");
  assert (contains (emitted "Types.grd") "  BreakpointCount");
  let status, diagnostic = run ~implementation_integers:"FixedCount"
      "fixed-choice" (Some "FixedCount") "implementation_integers" in
  assert (status <> 0 && contains diagnostic "must be a distinct nullary function that only returns an unspecified integer");
  assert (contains (read_report "dependencies.tsv") "register\tGate\tfunction\tInitializeGate\n");
  let status, diagnostic =
    run ~keep_registers:true "whole-state" (Some "PropagateSecond") "recursive_calls" in
  if status <> 0 then failwith diagnostic;
  let read_report file = read (Filename.concat (output "whole-state") file) in
  assert (contains (read_report "registers.tsv") "Gate\ttranslated\t");
  assert (contains (read_report "functions.tsv") "InitializeGate\tnot_selected\t");
  let status, diagnostic = run "registers" None "missing_registers" in
  if status <> 0 then failwith diagnostic;
  let inventory = read (Filename.concat (output "registers") "registers.tsv") in
  assert (contains inventory "Supported\ttranslated\t");
  assert (contains inventory "Empty\trefused\t");
  assert (contains inventory "MissingRecord\trefused\t");
  let types = read (Filename.concat (output "registers") "types.tsv") in
  assert (contains types "UnsupportedRecord\trefused\t");
  let status, diagnostic = run ~complete:true "strict" (Some "CallReadExternal") "unimplemented_external" in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  assert (Sys.file_exists (Filename.concat (output "strict") "functions.tsv"));
  assert (not (Sys.file_exists (Filename.concat (output "strict") "Types.grd")));
  let status, diagnostic = run ~complete:true "strict_good" (Some "ReadGood") "missing_constants" in
  if status <> 0 then failwith diagnostic;
  let state_before = read (Filename.concat (output "strict_good") "State.grd") in
  let status, diagnostic = run ~complete:true "strict_good" None "missing_registers" in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  assert (read (Filename.concat (output "strict_good") "State.grd") = state_before);
  let status, diagnostic = run ~complete:true "strict_inline" (Some "_get_ESRType_EC") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  let status, diagnostic = run ~complete:true "strict_external" (Some "eq_any") "sliced_layouts" in
  if status <> 0 then failwith diagnostic;
  let status, diagnostic = run ~complete:true "sqrt_source" (Some "sqrt") "missing_constants" in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  let status, diagnostic =
    run ~complete:true ~square_root:"ocaml-rational" "sqrt_ocaml" (Some "sqrt") "missing_constants" in
  if status <> 0 then failwith diagnostic;
  let selection = read (Filename.concat (output "sqrt_ocaml") "selection.tsv") in
  assert (contains selection "sqrt\texternal\tuses the selected external library correspondence");
  let names = Filename.concat directory "names.tsv" in
  let original = read "../arm/names.tsv" in
  Out_channel.with_open_bin names (fun channel -> output_string channel original);
  Unix.mkdir (output "collision") 0o700;
  Unix.symlink names (Filename.concat (output "collision") "selection.tsv");
  let status, _ = run ~names "collision" (Some "ExceptionClass") "sliced_layouts" in
  assert (status <> 0 && read names = original);
  assert (not (Sys.file_exists (Filename.concat (output "collision") "Types.grd")))
