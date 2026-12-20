let read path = In_channel.with_open_bin path In_channel.input_all
let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)

let rec remove path =
  if Sys.is_directory path then begin
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Sys.rmdir path
  end else Sys.remove path

let contains text fragment =
  let n = String.length fragment in
  let rec go i = i + n <= String.length text && (String.sub text i n = fragment || go (i + 1)) in
  go 0

let () =
  if Array.length Sys.argv <> 6 then failwith "expected plugin, library, model profile, repaired and pinned measures";
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let plugin, library, profile = absolute Sys.argv.(1), absolute Sys.argv.(2), absolute Sys.argv.(3) in
  let repaired, pinned = absolute Sys.argv.(4), absolute Sys.argv.(5) in
  let dir = Filename.temp_dir "graded-measure-provenance" "" in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source, other, log = file "model.sail", file "other.sail", file "sail.log" in
    let output, snapshot = file "output", file "model.save" in
    let base = ["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-library"; library;
                "--graded-model-profile"; profile] in
    let run args =
      let command = Filename.quote_command "sail" ~stdout:log ~stderr:log (base @ args) in
      let status = Sys.command command in status, read log in
    let succeeds args = match run args with 0, _ -> () | _, text -> failwith text in
    let generate args = succeeds (["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Measure"] @ args) in
    let check digest =
      List.iter (fun name ->
        let text = read (Filename.concat output name) in
        if not (contains text digest) || not (contains text "Source tracking does not establish") then
          failwith (name ^ " lost measure provenance"))
        ["Types.grd"; "State.grd"; "Functions.grd"; "Measure.grd"; "measure_provenance.txt"] in
    write source "val Test : unit -> bool\nfunction Test () = true\n";
    write other "// a file that is not a source\n";
    generate ["--graded-measure-source"; source; source];
    check (Digest.to_hex (Digest.file source));
    generate [source];
    if Sys.file_exists (Filename.concat output "measure_provenance.txt") then
      failwith "an unmarked output kept stale measure provenance";
    (match run ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Measure";
                "--graded-measure-source"; other; source] with
     | 0, _ -> failwith "an untracked measure source was accepted"
     | _, text when contains text "not a tracked model input" -> ()
     | _, text -> failwith text);
    succeeds ["--graded-save-ast"; snapshot; source];
    generate ["--graded-load-ast"; snapshot; "--graded-measure-source"; source];
    check (Digest.to_hex (Digest.file source));
    (* Even an inactive include is tracked: it must be identified but never
       claimed to have been activated. *)
    let copy = file "repaired.sail" in
    write copy (read repaired);
    write source "$ifdef NEVER_DEFINED\n$include \"repaired.sail\"\n$endif\nval Test : unit -> bool\nfunction Test () = true\n";
    generate [source];
    check "Tracked source matches repaired FloorPow2 measure digest";
    write copy (read pinned);
    generate [source];
    check "Tracked source matches pinned Arm measure digest")
