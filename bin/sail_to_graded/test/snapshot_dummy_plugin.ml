(* An automatically loaded plugin used to test snapshot provenance. *)
let () = match Sys.getenv_opt "GRADED_TEST_PLUGIN_MARKER" with
  | Some path -> Out_channel.with_open_bin path (fun out -> output_string out "loaded")
  | None -> ()

let () =
  let open Libsail in
  let handler = Frontend.get_handler ~path:(Sail_file.Path.actual "example.sail") ".sail" in
  Frontend.register_file_handler ~extension:".custom" handler
