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
  if Array.length Sys.argv <> 3 then failwith "expected plugin and library";
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let plugin, library = absolute Sys.argv.(1), absolute Sys.argv.(2) in
  let dir = Filename.temp_dir "graded-splice-profile" "" in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source, profile, other = file "model.sail", file "profile\nwith space.sail", file "other.sail" in
    let output, snapshot, log = file "output", file "model.save", file "sail.log" in
    let base = ["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-library"; library] in
    let run args =
      let command = Filename.quote_command "sail" ~stdout:log ~stderr:log (base @ args) in
      let status = Sys.command command in status, read log in
    let succeeds args = match run args with 0, _ -> () | _, text -> failwith text in
    let generate args = succeeds (["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Profile"] @ args) in
    let check expected =
      List.iter (fun name ->
        let text = read (Filename.concat output name) in
        if contains text "Explicitly selected Sail splice " <> expected then
          failwith (name ^ " has incorrect splice provenance"))
        ["Types.grd"; "State.grd"; "Functions.grd"; "Profile.grd"];
      let provenance = Filename.concat output "profile_provenance.txt" in
      if Sys.file_exists provenance <> expected then failwith "stale profile provenance file";
      if expected && not (contains (read provenance) "Explicitly selected Sail splice ") then
        failwith "profile provenance file lost its digest" in
    write source "val Test : unit -> bool\nfunction Test () = true\nval Other : unit -> bool\nfunction Other () = undefined\n";
    write profile "function Test () = false\n";
    write other "function Test () = true\n";
    generate [source]; check false;
    generate ["--splice"; profile; "--graded-profile-source"; profile; source];
    check true;
    let text = read (Filename.concat output "Functions.grd") in
    if not (contains text (Digest.to_hex (Digest.file profile))) || not (contains text "= False")
       || not (contains text "other = (unknown : machine bool)") then
      failwith "selected profile bytes or translated body were lost";
    generate ["--splice"; profile; source]; check true;
    let text = read (Filename.concat output "Functions.grd") in
    if not (contains text "profile_with_space.sail digest:") || contains text "profile\nwith space.sail"
       || contains text dir then
      failwith "profile basename was not safely sanitized or leaked its directory";
    generate [source]; check false;
    generate ["--graded-profile-source"; profile; "--graded-no-profile-source"; source]; check false;
    (match run ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Profile";
                "--graded-profile-source"; profile; source] with
     | 0, _ -> failwith "an unselected profile was accepted"
     | _, text when contains text "requires exactly one explicit matching --splice" -> ()
     | _, text -> failwith text);
    (match run ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Profile";
                "--splice"; other; "--graded-profile-source"; profile; source] with
     | 0, _ -> failwith "a different profile was accepted"
     | _, text when contains text "requires exactly one explicit matching --splice" -> ()
     | _, text -> failwith text);
    write source ("$ifdef NEVER_DEFINED\n$option --splice " ^ other ^ "\n$endif\n"
                  ^ "val Test : unit -> bool\nfunction Test () = true\n");
    (match run ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Profile";
                "--splice"; profile; "--graded-profile-source"; profile; source] with
     | 0, _ -> failwith "a potentially conflicting inline splice was accepted"
     | _, text when contains text "requires exactly one explicit matching --splice" -> ()
     | _, text -> failwith text);
    write source "val Test : unit -> bool\nfunction Test () = true\n";
    succeeds ["--splice"; profile; "--graded-save-ast"; snapshot; source];
    generate ["--graded-load-ast"; snapshot; "--graded-profile-source"; profile]; check true;
    if not (contains (read (Filename.concat output "Functions.grd")) "profile_with_space.sail digest:") then
      failwith "snapshot reload lost the sanitized profile name";
    let plain_snapshot, script = file "plain.save", file "switch.script" in
    succeeds ["--graded-save-ast"; plain_snapshot; source];
    write script (":option --graded-no-profile-source\n:option --graded-load-ast " ^ plain_snapshot
                  ^ "\n:target graded, test\n");
    generate ["--graded-load-ast"; snapshot; "--graded-profile-source"; profile; "--is"; script];
    check false;
    write script (":option --graded-load-ast " ^ snapshot ^ "\n:target graded, test\n");
    generate ["--graded-load-ast"; plain_snapshot; "--is"; script];
    check true;
    if not (contains (read (Filename.concat output "Functions.grd")) "profile_with_space.sail digest:") then
      failwith "a later target lost its selected splice provenance";
    write profile "function Test () = true\n";
    (match run ["--graded-load-ast"; snapshot; "--graded-output-dir"; output;
                "--graded-theory-prefix"; "Test.Profile"] with
     | 0, _ -> failwith "a modified saved profile was accepted"
     | _, text when contains text "has changed since it was saved" -> ()
     | _, text -> failwith text))
