(** Publication replaces a complete site only with another, recovers one that
    stopped part way, and preserves the previous site whenever it fails. *)
open Graded
open Check
module Directory = Graded_presentation.Site_directory
module File_tree = Graded_host.File_tree

let write path text = Out_channel.with_open_bin path (fun channel -> output_string channel text)
let read path = In_channel.with_open_bin path In_channel.input_all
let identity path = let stat = Unix.lstat path in Printf.sprintf "%d:%d" stat.Unix.st_dev stat.Unix.st_ino

(* A previous site and a complete stage beside it. *)
let fixture name =
  let parent = Unix.realpath (temporary_directory name) in
  let output = Filename.concat parent "site" and stage = Filename.concat parent "stage" in
  List.iter (fun directory ->
      Unix.mkdir directory 0o755;
      write (Filename.concat directory Directory.marker) "A documentation site written by graded_cli html.") [output; stage];
  write (Filename.concat output "obsolete.html") "old complete site";
  write (Filename.concat stage "index.html") "new complete site";
  parent, output, stage

(* A rename that fails when it would install [stage]. *)
let failing_install stage from target = if from = stage then failwith "injected install failure" else Unix.rename from target

(* A receipt for a process that has ended. *)
let receipt ~output ~previous ~stage =
  Printf.sprintf {|{"schema":1,"output":"%s","pid":2147483647,"previous":%s,"stageId":"%s"}|} output
    (match previous with Some previous -> "\"" ^ previous ^ "\"" | None -> "null") stage

(* A failure whose message names [fragment]: messages lead with the path. *)
let refused name fragment f =
  match f () with
  | _ -> check (name ^ " (no failure)") false
  | exception Graded_presentation.Publication_error.Failed actual -> check (name ^ ": " ^ actual) (contains actual fragment)

let write_receipt path text =
  write path text;
  Unix.chmod path 0o600

let () =
  run "publication installs the stage and removes the previous site and every recovery path" (fun () ->
      let parent, output, stage = fixture "graded-publication" in
      Directory.publish ~stage ~output ();
      check_eq "the new site is installed" ~show:Fun.id "new complete site" (read (Filename.concat output "index.html"));
      check "the obsolete page is gone" (not (File_tree.exists (Filename.concat output "obsolete.html")));
      check "nothing is left beside it" (Sys.readdir parent = [|"site"|]));
  run "a stage left by a process killed outright is removed by the next" (fun () ->
      let parent, output, _ = fixture "graded-stage-sweep-" in
      let left pid = let path = Filename.concat parent (".graded-html-stage-" ^ pid ^ "-abc123") in Unix.mkdir path 0o700; path in
      let dead = left "2147483647" and live = left (string_of_int (Unix.getppid ())) in
      (* A running process that took the ID of one long gone. *)
      let reused = Filename.concat parent (".graded-html-stage-" ^ string_of_int (Unix.getppid ()) ^ "-old456") in
      Unix.mkdir reused 0o700;
      let long_ago = Unix.gettimeofday () -. Directory.abandoned_after -. 3600. in
      Unix.utimes reused long_ago long_ago;
      let other = Filename.concat parent ".graded-html-stage.XYZ123" in
      Unix.mkdir other 0o700;
      let stage = Directory.stage ~prefix:".graded-html-stage" output in
      check "the abandoned stage is removed" (not (Sys.file_exists dead));
      check "a stage of a running process is kept" (Sys.file_exists live);
      check "a stage older than any publication is removed, whoever has its process's ID"
        (not (Sys.file_exists reused));
      check "a directory that names no process is kept" (Sys.file_exists other);
      check "the new stage is beside the output, named for this process"
        (Filename.dirname stage = parent
         && String.starts_with ~prefix:(".graded-html-stage-" ^ string_of_int (Unix.getpid ()) ^ "-") (Filename.basename stage)));
  run "a failed installation restores the previous site" (fun () ->
      let parent, output, stage = fixture "graded-publication-rollback" in
      fails_with "installation failure propagates" "injected install failure" (fun () ->
          Directory.publish ~rename:(failing_install stage) ~stage ~output ());
      check_eq "the previous page is restored" ~show:Fun.id "old complete site" (read (Filename.concat output "obsolete.html"));
      check "the stage is kept and nothing else" (List.sort compare (Array.to_list (Sys.readdir parent)) = ["site"; "stage"]));
  run "a publication that stopped after renaming the old site aside is recovered" (fun () ->
      let _, output, stage = fixture "graded-publication-recovery" in
      let previous = identity output in
      Unix.rename output (output ^ ".graded-backup");
      write_receipt (output ^ ".graded-publish") (receipt ~output ~previous:(Some previous) ~stage:(identity stage));
      fails_with "the later installation fails" "injected install failure" (fun () ->
          Directory.publish ~rename:(failing_install stage) ~stage ~output ());
      check_eq "the previous site is back" ~show:Fun.id "old complete site" (read (Filename.concat output "obsolete.html"));
      check "the receipt is gone" (not (File_tree.exists (output ^ ".graded-publish"))));
  run "a receipt this module leaves behind is one the next publication recovers" (fun () ->
      let parent, output, stage = fixture "graded-publication-own-receipt" in
      (* Installation and rollback both fail: the backup and receipt stay. *)
      let rename from target = if File_tree.exists (output ^ ".graded-backup") && from <> output then failwith "stuck" else Unix.rename from target in
      refused "both renames fail" "installation failed" (fun () -> Directory.publish ~rename ~stage ~output ());
      let text = read (output ^ ".graded-publish") in
      let live = Printf.sprintf "\"pid\":%d," (Unix.getpid ()) in
      check "the receipt has the documented form" (String.starts_with ~prefix:"{\"schema\":1,\"output\":" text
                                                   && contains text live && contains text "\"stageId\":");
      (* As if this process had stopped there. *)
      let at = Option.get (Text.find text live) in
      write_receipt (output ^ ".graded-publish")
        (String.sub text 0 at ^ "\"pid\":2147483647," ^ String.sub text (at + String.length live) (String.length text - at - String.length live));
      Directory.publish ~stage ~output ();
      check_eq "the stage is then installed" ~show:Fun.id "new complete site" (read (Filename.concat output "index.html"));
      check "nothing is left beside it" (Sys.readdir parent = [|"site"|]));
  run "a live publication's receipt is left alone" (fun () ->
      let _, output, stage = fixture "graded-publication-live" in
      let text = Printf.sprintf {|{"schema":1,"output":"%s","pid":%d,"previous":"%s","stageId":"%s"}|}
          output (Unix.getpid ()) (identity output) (identity stage) in
      write_receipt (output ^ ".graded-publish") text;
      refused "publication is refused" "another publication is active" (fun () -> Directory.publish ~stage ~output ());
      check_eq "the receipt is unchanged" ~show:Fun.id text (read (output ^ ".graded-publish"));
      check "both sites are untouched" (File_tree.exists (Filename.concat output "obsolete.html") && File_tree.exists (Filename.concat stage "index.html"));
      (* As if a running process had since taken the ID of one long gone. *)
      let long_ago = Unix.gettimeofday () -. Directory.abandoned_after -. 3600. in
      Unix.utimes (output ^ ".graded-publish") long_ago long_ago;
      Directory.publish ~stage ~output ();
      check_eq "a receipt older than any publication is recovered" ~show:Fun.id "new complete site"
        (read (Filename.concat output "index.html")));
  run "a receipt others may write, a missing stage and an output that is no site are refused" (fun () ->
      let parent, output, stage = fixture "graded-publication-refusals" in
      write (output ^ ".graded-publish") "{}";
      Unix.chmod (output ^ ".graded-publish") 0o666;
      refused "an open receipt" "unsafe publication receipt" (fun () -> Directory.publish ~stage ~output ());
      Unix.unlink (output ^ ".graded-publish");
      refused "a missing stage" "there is no such directory" (fun () ->
          Directory.publish ~stage:(Filename.concat parent "missing") ~output ());
      Unix.unlink (Filename.concat output Directory.marker);
      refused "an output that is no site" "not a site written by graded_cli html" (fun () -> Directory.publish ~stage ~output ());
      check "the output is untouched" (File_tree.exists (Filename.concat output "obsolete.html")));
  run "a publication that stopped while deleting the old site is finished by the next" (fun () ->
      let parent, output, stage = fixture "graded-publication-partial-delete" in
      let previous = identity output and backup = output ^ ".graded-backup" in
      Unix.rename output backup;
      Unix.unlink (Filename.concat backup Directory.marker);
      Unix.rename stage output;
      write_receipt (output ^ ".graded-publish") (receipt ~output ~previous:(Some previous) ~stage:(identity output));
      let next = Filename.concat parent "next" in
      Unix.mkdir next 0o755;
      write (Filename.concat next Directory.marker) "A documentation site written by graded_cli html.";
      write (Filename.concat next "index.html") "the next complete site";
      Directory.publish ~stage:next ~output ();
      check_eq "the next site is installed" ~show:Fun.id "the next complete site" (read (Filename.concat output "index.html"));
      check "the partly deleted backup is gone" (not (File_tree.exists backup));
      check "the receipt is gone" (not (File_tree.exists (output ^ ".graded-publish"))));
  run "a symbolic link, an unrecorded backup or an active recovery leaves everything untouched" (fun () ->
      let parent, output, stage = fixture "graded-publication-paths" in
      let backup = output ^ ".graded-backup" and recovering = output ^ ".graded-publish-recovery" in
      Unix.mkdir backup 0o755;
      refused "an unrecorded backup" "unrecorded backup" (fun () -> Directory.publish ~stage ~output ());
      File_tree.remove backup;
      write recovering "";
      refused "an active recovery" "active or interrupted recovery" (fun () -> Directory.publish ~stage ~output ());
      Unix.unlink recovering;
      let moved = Filename.concat parent "moved" in
      Unix.rename output moved;
      Unix.symlink moved output;
      refused "a linked output" "not a symlink" (fun () -> Directory.publish ~stage ~output ());
      check "both sites are untouched" (File_tree.exists (Filename.concat moved "obsolete.html") && File_tree.exists (Filename.concat stage "index.html")));
  run "a failed or rejected rendering preserves the previous site" (fun () ->
      let foundation = Foundation.create (Bootstrap.create ()) in
      let checked = success (check_document foundation {|/// A tiny rendered theory.
theory Example where
/// A picture.
/// ```tikz A point
/// \begin{tikzpicture}\draw (0,0) circle (1pt);\end{tikzpicture}
/// ```
lemma truth: shows ⊤ by truth
|}) in
      let parent = temporary_directory "graded-site-staging" in
      let output = Filename.concat parent "site" in
      let generate ?draw ?accept () = Site_fixture.write ?draw ?accept ~base:foundation ~output ~roots:[]
          [Theory_name.of_string "Example", Theory_document.presentation_of_checked checked] in
      let original = generate () in
      let page = Filename.concat output "Example.html" in
      let before = read page in
      write (Filename.concat output "obsolete.html") "old complete page";
      fails_with "drawing exception propagates" "drawing failed" (fun () ->
          generate ~draw:(fun _ -> failwith "drawing failed") ());
      check_eq "old rendered bytes survive" ~show:Fun.id before (read page);
      check_eq "old inventory survives" ~show:Fun.id "old complete page" (read (Filename.concat output "obsolete.html"));
      check "no stage or backup leaked" (Sys.readdir parent = [|"site"|]);
      let refused = generate ~draw:(fun _ -> Error (Graded_presentation.Tikz.failure "reported picture failure")) ~accept:Site_fixture.clean () in
      check "a rejected rendering is reported" (refused.undrawn <> [] && not (Site_fixture.clean refused));
      check_eq "and installs nothing" ~show:Fun.id "old complete page" (read (Filename.concat output "obsolete.html"));
      check "nor leaks its stage" (Sys.readdir parent = [|"site"|]);
      let replacement = generate () in
      check "successful replacement removes obsolete pages" (not (File_tree.exists (Filename.concat output "obsolete.html")));
      check_eq "page count is unchanged" ~show:string_of_int original.pages replacement.pages;
      check "link checking is preserved" (replacement.dangling = original.dangling));
  (* Linux's /dev/full accepts the open and fails every flush. *)
  if Sys.file_exists "/dev/full" then
    run "a page the disk cannot hold is an error, however little of it is buffered" (fun () ->
        check "the failed flush is reported"
          (match Graded_presentation.Site_content.write_file "/dev/full" "a short page" with
           | () -> false
           | exception Sys_error _ -> true));
  finish ()
