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
  let dir = Filename.temp_dir "graded-curated-names" "" in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source = file "model.sail" and names = file "names.tsv" and log = file "sail.log" and output = file "output" in
    write source "struct First = { first : bool }\nstruct Second = { second : bool }\nval Test : unit -> bool\nfunction Test () = true\nval Other : unit -> bool\nfunction Other () = false\n";
    let run entries =
      write names ("# curated names\n" ^ entries);
      let command = Filename.quote_command "sail" ~stdout:log ~stderr:log
        ["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-allow-partial"; "--graded-library"; library;
         "--graded-names"; names; "--graded-output-dir"; output;
         "--graded-theory-prefix"; "Test.Specification"; source] in
      Sys.command command in
    List.iter (fun name ->
      if run ("Test\t" ^ name ^ "\n") = 0 then failwith ("accepted invalid curated name " ^ name);
      if not (contains (read log) "names.tsv:2:") then failwith "missing file and line in name diagnostic";
      if Sys.file_exists output then failwith "invalid name produced output")
      ["if"; "two words"; "bad.name"; "1name"];
    if run "Test\tsame\nOther\tsame\n" <> 0 then failwith ("collision run failed: " ^ read log);
    let functions = read (Filename.concat output "Functions.grd") in
    if contains functions "def same" then failwith "colliding curated names were emitted";
    let diagnostics = read log in
    if not (contains diagnostics "Test left out") || not (contains diagnostics "Other left out") then
      failwith "colliding names were not both diagnosed";
    remove output;
    if run "First\tsame_type\nSecond\tsame_type\n" <> 0 then failwith ("type collision run failed: " ^ read log);
    if contains (read (Filename.concat output "Types.grd")) "structure same_type" then
      failwith "colliding curated type names were emitted";
    let diagnostics = read log in
    if not (contains diagnostics "First left out") || not (contains diagnostics "Second left out") then
      failwith "colliding type names were not both diagnosed";
    remove output;
    if run "Test\tpure\n" <> 0 then failwith ("library collision run failed: " ^ read log);
    if contains (read (Filename.concat output "Functions.grd")) "def pure" then
      failwith "a curated name hid a library operation";
    if not (contains (read log) "Test left out") then failwith "library collision was not diagnosed";
    remove output;
    if run "Test\tvalid_test\n" <> 0 then failwith ("valid name refused: " ^ read log);
    if not (contains (read (Filename.concat output "Functions.grd")) "def valid_test : bool") then
      failwith "valid curated name was not emitted";
    remove output;
    write source "struct Carrier = { field : int }\noutcome first : int -> unit = { impl emulator(_) = () }\noutcome second : int -> unit = { impl emulator(_) = () }\ninstantiation first\ninstantiation second\nval Send : int -> unit\nfunction Send x = { first(x); second(x) }\n";
    if run "first\tSameEvent\nsecond\tSameEvent\n" = 0 then
      failwith "accepted two events with the same constructor";
    if not (contains (read log) "share the Graded name SameEvent") then failwith "missing event collision diagnostic";
    if Sys.file_exists output then failwith "colliding events produced output";
    if run "first\tTrue\n" = 0 then failwith "accepted an event with a reserved constructor";
    if not (contains (read log) "reserved Graded name True") then failwith "missing reserved constructor diagnostic";
    if Sys.file_exists output then failwith "reserved event produced output";
    if run "Send\tFirst\n" = 0 then failwith "accepted a function that hides an event constructor";
    if not (contains (read log) "term Send and constructor first share the Graded name First") then
      failwith "missing constructor and term collision diagnostic";
    if Sys.file_exists output then failwith "event and function collision produced output";
    if run "Carrier.field\tFirst\n" = 0 then failwith "accepted a field that hides an event constructor";
    if not (contains (read log) "field Carrier.field and constructor first share the Graded name First") then
      failwith "missing constructor and field collision diagnostic";
    if Sys.file_exists output then failwith "event and field collision produced output";
    if run "first\tFirstEvent\nsecond\tSecondEvent\n" <> 0 then failwith ("distinct events refused: " ^ read log);
    let types = read (Filename.concat output "Types.grd") in
    if not (contains types "FirstEvent") || not (contains types "SecondEvent") then
      failwith "distinct events were not emitted";
    remove output;
    write source "let First = 1\nlet Second = 2\nval Func : unit -> int\nfunction Func () = 3\n";
    if run "First\tsame\nSecond\tsame\n" <> 0 then failwith ("constant collision run failed: " ^ read log);
    if contains (read (Filename.concat output "Functions.grd")) "def same" then
      failwith "colliding constants were emitted";
    let diagnostics = read log in
    if not (contains diagnostics "First left out") || not (contains diagnostics "Second left out") then
      failwith "colliding constants were not both diagnosed";
    remove output;
    if run "First\tsame\nFunc\tsame\n" <> 0 then failwith ("constant/function collision run failed: " ^ read log);
    if contains (read (Filename.concat output "Functions.grd")) "def same" then
      failwith "a colliding constant and function were emitted";
    let diagnostics = read log in
    if not (contains diagnostics "First left out") || not (contains diagnostics "Func left out") then
      failwith "the constant/function collision was not diagnosed";
    remove output;
    if run "First\tfirst_value\nSecond\tsecond_value\n" <> 0 then failwith ("distinct constants refused: " ^ read log);
    let functions = read (Filename.concat output "Functions.grd") in
    if not (contains functions "def first_value") || not (contains functions "def second_value") then
      failwith "distinct constants were not emitted";
    remove output;
    write source "struct Carrier = { field : int }\noutcome first : int -> unit = { impl emulator(_) = () }\ninstantiation first\nlet Mark = 1\n";
    if run "Mark\tFirst\n" = 0 then failwith "accepted a constant that hides an event constructor";
    if not (contains (read log) "term Mark and constructor first share the Graded name First") then
      failwith "missing constructor and constant collision diagnostic";
    if Sys.file_exists output then failwith "event and constant collision produced output";
    if run "Mark\tfield\n" <> 0 then failwith ("field qualification failed: " ^ read log);
    if not (contains (read (Filename.concat output "Types.grd")) "carrier_field") then
      failwith "the field sharing a constant name was not qualified";
    if not (contains (read (Filename.concat output "Functions.grd")) "def field") then
      failwith "the noncolliding constant was not emitted")
