let read path = In_channel.with_open_bin path In_channel.input_all
let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)

let contains text fragment =
  let n = String.length fragment in
  let rec seek i = i + n <= String.length text && (String.sub text i n = fragment || seek (i + 1)) in
  seek 0

let rec remove path =
  if Sys.is_directory path then begin
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Sys.rmdir path
  end else Sys.remove path

let () =
  if Array.length Sys.argv <> 3 then failwith "expected the plugin and library table";
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let plugin = absolute Sys.argv.(1) and library = absolute Sys.argv.(2) in
  let dir = Filename.temp_dir "graded-output-prefix" "" in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source = file "model.sail" and output = file "output" and log = file "sail.log" in
    write source "val Test : unit -> bool\nfunction Test () = true\n";
    Sys.mkdir output 0o700;
    let names = ["Functions"; "State"; "Types"] in
    List.iter (fun name -> write (Filename.concat output (name ^ ".grd")) "sentinel") names;
    let bounded = Filename.concat output "bounded.tsv" in
    write bounded "stale report";
    let run ?(extra = []) prefix =
      let command = Filename.quote_command "sail" ~stdout:log ~stderr:log
        (["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-library"; library; "--graded-output-dir"; output;
          "--graded-theory-prefix"; prefix] @ extra @ [source]) in
      Sys.command command in
    let rejected prefix =
      if run prefix = 0 then failwith ("accepted invalid theory prefix " ^ prefix);
      List.iter (fun name ->
        if read (Filename.concat output (name ^ ".grd")) <> "sentinel" then
          failwith ("replaced existing output " ^ name)) names;
      if read bounded <> "stale report" then failwith "invalid prefix changed the bounded report" in
    List.iter (fun name -> rejected ("Test." ^ name)) names;
    List.iter rejected ["Test."; "Test..Specification"];
    let names_input = Filename.concat output "names.tsv" in
    write names_input "Test\tchosen_name\n";
    if run ~extra:["--graded-names"; names_input] "Test.Specification" = 0 then
      failwith "accepted a curated names input as generated output";
    if read names_input <> "Test\tchosen_name\n" then failwith "replaced the curated names input";
    Sys.remove names_input;
    let external_names = file "curated.sail" in
    write external_names "Test\tchosen_name\n";
    Unix.symlink external_names names_input;
    if run ~extra:["--graded-names"; external_names] "Test.Specification" = 0 then
      failwith "accepted an output symlink to a curated names input";
    if read external_names <> "Test\tchosen_name\n" then failwith "replaced the symlinked names input";
    Sys.remove names_input;
    Unix.link external_names names_input;
    if run ~extra:["--graded-names"; external_names] "Test.Specification" = 0 then
      failwith "accepted an output hard link to a curated names input";
    if read external_names <> "Test\tchosen_name\n" then failwith "replaced the hard-linked names input";
    Sys.remove names_input;
    let included = file "inner.sail" and generated_type = Filename.concat output "Types.grd" in
    let included_text = "val Test : unit -> bool\nfunction Test () = true\n" in
    write included included_text;
    write source "$include \"inner.sail\"\n";
    Sys.remove generated_type;
    Unix.symlink included generated_type;
    if run "Test.Specification" = 0 then failwith "accepted generated output over an included source";
    if read included <> included_text then failwith "replaced an included source";
    Sys.remove generated_type;
    write generated_type "sentinel";
    let directive_text = "$define PRESENT\n" in
    write included directive_text;
    write source "$include \"inner.sail\"\nval Test : unit -> bool\n$ifdef PRESENT\nfunction Test () = true\n$else\nfunction Test () = false\n$endif\n";
    Sys.remove generated_type;
    Unix.symlink included generated_type;
    if run "Test.Specification" = 0 then failwith "accepted output over a directive-only include";
    if read included <> directive_text then failwith "replaced a directive-only include";
    write source "$ifdef NEVER_DEFINED\n$include \"inner.sail\"\n$endif\nval Test : unit -> bool\nfunction Test () = true\n";
    if run "Test.Specification" = 0 then failwith "accepted output over an inactive include";
    if read included <> directive_text then failwith "replaced an inactive include";
    Sys.remove generated_type;
    write generated_type "sentinel";
    let generated_state = Filename.concat output "State.grd" and shared = file "shared" in
    write shared "preserve";
    Sys.remove generated_type;
    Sys.remove generated_state;
    Unix.symlink shared generated_type;
    Unix.symlink shared generated_state;
    if run "Test.Specification" = 0 then failwith "accepted overlapping generated output paths";
    if read shared <> "preserve" then failwith "changed an overlapping output target";
    Sys.remove generated_type;
    Sys.remove generated_state;
    Unix.link shared generated_type;
    Unix.link shared generated_state;
    if run "Test.Specification" = 0 then failwith "accepted hard-linked generated output paths";
    if read shared <> "preserve" then failwith "changed a hard-linked output target";
    Sys.remove generated_type;
    Sys.remove generated_state;
    write generated_type "sentinel";
    write generated_state "sentinel";
    let saved_input = Filename.concat output "Functions.grd" in
    if run ~extra:["--graded-save-ast"; saved_input] "Test.Specification" = 0 then
      failwith "accepted a snapshot destination as a generated theory";
    if read saved_input <> "sentinel" then failwith "replaced a colliding snapshot destination";
    if run "Test.Specification" <> 0 then failwith ("valid prefix refused: " ^ read log);
    if Sys.file_exists bounded then failwith "successful translation left a stale bounded report";
    if not (Sys.file_exists (Filename.concat output "Specification.grd")) then
      failwith "valid prefix did not create its umbrella";
    if run ~extra:["--graded-names"; external_names] "Test.Specification" <> 0 then
      failwith ("a names table ending in .sail was treated as source: " ^ read log);
    if not (contains (read (Filename.concat output "Functions.grd")) "chosen_name") then
      failwith "the curated names table was not used";
    let functions = Filename.concat output "Functions.grd" in
    let before = read functions in
    write source "default Order inc\n$include <vector_inc.sail>\nregister Values : vector(2, int)\nval ReadFirst : unit -> int\nfunction ReadFirst () = Values[0]\n";
    if run "Test.Specification" = 0 then failwith "accepted increasing vector order";
    if not (contains (read log) "increasing vector order is not represented") then
      failwith "missing increasing-order diagnostic";
    if read functions <> before then failwith "increasing-order rejection changed generated output";
    let save = file "inc.save" in
    let command = Filename.quote_command "sail" ~stdout:log ~stderr:log
      ["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-save-ast"; save; source] in
    if Sys.command command <> 0 then failwith ("saving increasing-order model failed: " ^ read log);
    if run ~extra:["--graded-load-ast"; save] "Test.Specification" = 0 then
      failwith "accepted a saved increasing-order model";
    if not (contains (read log) "increasing vector order is not represented") then
      failwith "missing saved-model increasing-order diagnostic";
    if read functions <> before then failwith "saved-model rejection changed generated output")
