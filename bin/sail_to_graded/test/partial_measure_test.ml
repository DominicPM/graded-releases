(* Mixed measure groups must survive the frontend without fabricated helpers,
   remain refused, and never pass the complete-translation publication gate. *)
let read path = In_channel.with_open_bin path In_channel.input_all

let contains text part =
  let n = String.length part in
  let rec search i = i + n <= String.length text &&
    (String.sub text i n = part || search (i + 1)) in
  search 0

let () =
  let directory = Filename.temp_dir "sail-partial-measure" "" in
  let log = Filename.concat directory "sail.log" in
  let output name = Filename.concat directory name in
  let run ?(fragment = "partial_measure") complete =
    let destination = output (fragment ^ if complete then "-strict" else "-survey") in
    let args = ["--no-memo-z3"; "--plugin"; Sys.argv.(1); "--graded";
      "--graded-output-dir"; destination; "--graded-theory-prefix"; "Test.Sail";
      "--graded-library"; "../library.tsv"] @
      (if complete then ["--graded-require-complete"] else []) @
      ["prelude.sail"; fragment ^ ".sail"] in
    let status = Sys.command (Filename.quote_command "sail" ~stdout:log ~stderr:log args) in
    status, read log, destination in
  let status, diagnostic, destination = run false in
  if status <> 0 then failwith diagnostic;
  let inventory = read (Filename.concat destination "functions.tsv") in
  List.iter (fun name ->
    assert (contains inventory (name ^ "\trefused\t"))) ["Measured"; "Helper"; "Caller"];
  assert (contains inventory "Independent\ttranslated\t");
  assert (not (contains inventory "#rec#"));
  let dependencies = read (Filename.concat destination "dependencies.tsv") in
  assert (contains dependencies "function\tMeasured\tfunction\tHelper\n");
  assert (contains dependencies "function\tHelper\tfunction\tMeasured\n");
  let status, diagnostic, destination = run true in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  assert (not (Sys.file_exists (Filename.concat destination "Types.grd")));
  assert (Sys.file_exists (Filename.concat destination "functions.tsv"));
  let status, diagnostic, destination = run ~fragment:"scattered_measure" true in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  let inventory = read (Filename.concat destination "functions.tsv") in
  List.iter (fun name -> assert (contains inventory (name ^ "\trefused\t")))
    ["ScatteredA"; "ScatteredB"; "#rec#ScatteredA"; "#rec#ScatteredB"];
  assert (not (Sys.file_exists (Filename.concat destination "Functions.grd")));
  let status, diagnostic, destination = run ~fragment:"recursive_measure" true in
  if status <> 0 then failwith diagnostic;
  let inventory = read (Filename.concat destination "functions.tsv") in
  List.iter (fun name -> assert (contains inventory (name ^ "\ttranslated\t")))
    ["Count"; "#rec#Count"; "Accumulate"; "#rec#Accumulate"; "MeasuredTick"; "#rec#MeasuredTick"];
  assert (not (contains inventory "\trefused\t"));
  assert (Sys.file_exists (Filename.concat destination "Functions.grd"));
  let status, diagnostic, destination = run ~fragment:"recursive_calls" true in
  assert (status <> 0 && contains diagnostic "incomplete translation");
  assert (not (Sys.file_exists (Filename.concat destination "Functions.grd")))
