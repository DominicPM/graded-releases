(** Style and import coverage of the published mathematics library. *)
open Graded
open Check
module Library_wiring = Graded_editor.Library_wiring

let () =
  run "published library sources satisfy the established text style rules" (fun () ->
      let violations = Library_fixture.source_files "../src/mathematics" |> List.concat_map (fun path ->
          let text = In_channel.with_open_text path In_channel.input_all in
          Style.check_text text |> List.map (fun (line, message) -> Printf.sprintf "%s:%d: %s" path line message)) in
      (* Each violation is one line, so all are listed: a library-wide fix
         needs to know every place that remains. *)
      List.iter (fun violation -> check violation false) violations);
  run "every physical library theory is wired through complete public owners" (fun () ->
      let report = Library_wiring.audit "../src/mathematics" in
      Printf.printf "library wiring: %d theories, %d directories, %d reachable\n%!"
        report.theories report.directories report.reachable;
      List.iter (fun error -> check error false) report.errors);
  finish ()
