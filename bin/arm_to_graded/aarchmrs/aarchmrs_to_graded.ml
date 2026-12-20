let usage = "aarchmrs_to_graded --features-json FILE --feature-table FILE --output-directory DIR --theory-prefix PATH"

let write directory name text =
  let path = Filename.concat directory name in
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let () =
  let features_json = ref "" and feature_table = ref "" and output = ref "" and prefix = ref "" in
  Arg.parse
    [ ("--features-json", Arg.Set_string features_json, "FILE Arm's Features.json");
      ("--feature-table", Arg.Set_string feature_table, "FILE the feature table");
      ("--output-directory", Arg.Set_string output, "DIR where the theories are written");
      ("--theory-prefix", Arg.Set_string prefix, "PATH the theory path, such as Language.AArch64.Configuration") ]
    (fun extra -> raise (Arg.Bad ("unexpected argument " ^ extra)))
    usage;
  if !features_json = "" || !feature_table = "" || !output = "" || !prefix = "" then (
    prerr_endline usage;
    exit 2);
  try
    let rows = Feature_table.load !feature_table in
    let known name = List.exists (fun (row : Feature_table.row) -> row.arm = name) rows in
    let file = Feature_constraints.load ~known !features_json in
    List.iter (fun (p : Feature_constraints.parameter) -> ignore (known p.name || failwith (Printf.sprintf "the feature %s is not in the feature table" p.name))) file.parameters;
    let prefix = !prefix in
    write !output "Features.grd" (Configuration_theories.features_theory ~prefix ~release:file.release rows);
    write !output "Constraints.grd" (Configuration_theories.constraints_theory ~prefix rows file);
    write !output (Configuration_theories.last_component prefix ^ ".grd") (Configuration_theories.umbrella_theory ~prefix);
    let features, implementation = Configuration_theories.counts file in
    Printf.printf "%d features; %d feature constraints; %d implementation constraints left\n" (List.length rows) features implementation
  with Failure message | Sys_error message ->
    prerr_endline ("aarchmrs_to_graded: " ^ message);
    exit 1
