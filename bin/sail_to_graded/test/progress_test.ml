(* Progress markers must be opt-in and must not change translated output. *)
let read path = In_channel.with_open_bin path In_channel.input_all

let contains text part =
  let n = String.length part in
  let rec find i = i + n <= String.length text &&
    (String.sub text i n = part || find (i + 1)) in
  find 0

let () =
  let plugin = Sys.argv.(1) in
  let directory = Filename.temp_dir "sail-progress" "" in
  let run name flags =
    let output = Filename.concat directory name in
    let log = output ^ ".log" in
    let arguments = ["--no-memo-z3"; "--plugin"; plugin; "--graded"] @ flags @
      ["--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Sail";
       "--graded-library"; "../library.tsv"; "--graded-names"; "../arm/names.tsv";
       "--graded-words"; "../arm/words.tsv"; "--graded-docs"; "docs.tsv";
       "--graded-features"; "features.tsv"; "prelude.sail"; "sliced_layouts.sail"] in
    let status = Sys.command (Filename.quote_command "sail" ~stdout:log ~stderr:log arguments) in
    let diagnostic = read log in
    if status <> 0 then failwith diagnostic;
    output, diagnostic in
  let plain, plain_log = run "plain" [] in
  let saved = Filename.concat directory "model.saved" in
  let observed, log = run "observed" ["--graded-progress"; "--graded-save-ast"; saved] in
  assert (not (contains plain_log "sail_to_graded: progress "));
  List.iter (fun marker -> assert (contains log marker))
    ["before rewrites"; "after rewrites; entering target";
     "before model capture or snapshot load"; "after model capture or snapshot load";
     "before output input protection"; "after output input protection";
     "before snapshot save"; "after snapshot save"; "before interface and selection";
     "after interface and selection"; "after translation and output"; "heap_words="];
  List.iter (fun name -> assert (read (Filename.concat plain name) = read (Filename.concat observed name)))
    ["Types.grd"; "State.grd"; "Functions.grd"; "Sail.grd"; "names.tsv"];
  assert (Sys.file_exists saved)
