(** Style and import coverage of the repository's published libraries. *)
open Graded
open Check
module Library = Graded_editor.Library
module Library_wiring = Graded_editor.Library_wiring

(* Each library of the repository with its root: the mathematics library and
   every library beneath src/libraries. *)
let libraries =
  let collection = Repository_libraries.collection ".." in
  List.map (fun (manifest : Library.manifest) ->
      manifest.name, Option.get (Library.Collection.library_root collection manifest.name))
    (Library.Collection.libraries collection)

let () =
  run "the repository's libraries are found" (fun () ->
      check "the mathematics library is among them" (List.mem_assoc "mathematics" libraries));
  run "published library sources satisfy the established text style rules" (fun () ->
      let violations = List.concat_map (fun (_, root) -> Library_fixture.source_files root) libraries
                       |> List.concat_map (fun path ->
          let text = In_channel.with_open_text path In_channel.input_all in
          Style.check_text text |> List.map (fun (line, message) -> Printf.sprintf "%s:%d: %s" path line message)) in
      (* Each violation is one line, so all are listed: a library-wide fix
         needs to know every place that remains. *)
      List.iter (fun violation -> check violation false) violations);
  run "every physical theory of each library is wired through complete public owners" (fun () ->
      List.iter (fun (name, root) ->
          let report = Library_wiring.audit ~search:(Repository_libraries.search "..") root in
          Printf.printf "library wiring of %s: %d theories, %d directories, %d reachable\n%!"
            name report.theories report.directories report.reachable;
          List.iter (fun error -> check (name ^ ": " ^ error) false) report.errors) libraries);
  finish ()
