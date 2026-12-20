(** Load an explicit source-library dependency over a caller-owned foundation. *)
open Graded

(** Published theory sources beneath a library root, in path order. Match
    research dependant discovery: private dot entries and symbolic links
    are not sources of the physical workspace. *)
let source_files = Graded.Library_validation.source_files

let library = "../src/mathematics"

(* The trusted theory images of the store GRADED_TEST_IMAGES names, else of
   the library's default artefact store, opened once per process; none when
   the variable is empty. The store may be shared with an engine, so this
   process only adds images and never removes one. A default store that
   cannot be opened leaves the imports to be checked from source, as an
   engine's implicit default does; a named one must open. *)
let images = lazy (
  let open_store directory =
    let store = Theory_image.create ~secret:(Theory_image.user_secret ()) ~housekeeping:false ~directory () in
    at_exit (fun () -> Theory_image.close store);
    Some (Theory_image.verifier store) in
  match Sys.getenv_opt "GRADED_TEST_IMAGES" with
  | Some "" -> None
  | Some directory -> open_store directory
  | None ->
      let directory = Filename.concat (Theory_image.default_cache library) "images" in
      let unavailable reason =
        Printf.eprintf "library fixture: the image store %s is unavailable (%s); imports are checked from source\n%!"
          directory reason;
        None in
      try open_store directory with
      | Invalid_argument reason | Failure reason | Sys_error reason -> unavailable reason
      | Unix.Unix_error (error, _, _) -> unavailable (Unix.error_message error))

(* Check one theory, given by its text, with the source library as its
   imports. Successive root loads intentionally evict unrelated theories;
   collecting their old snapshots could then mix two independently declared
   instances of a shared ancestor. *)
let check ?verifier ?on_steps foundation name text =
  let workspace = Graded_editor.Workspace.create library in
  let root = Theory_name.of_string name in
  let source = Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text in
  let read name = if name = root then Ok source else Graded_editor.Workspace.read workspace name in
  match Theory_loader.load ?on_steps (Theory_loader.create ?verifier foundation) ~read root with
  | Ok (loader, entry) -> loader, entry
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)

let verifier () = Lazy.force images

let load_with ?on_steps foundation name text = check ?verifier:(verifier ()) ?on_steps foundation name text

let load_text foundation name text = snd (load_with foundation name text)

(* Every theory the load checked, as the export command passes them to code
   generation as declaring contexts. *)
let load_export foundation name text =
  let loader, entry = load_with foundation name text in
  entry.theory, List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader)

(* The named theories, then the prelude, which a theory importing them would
   import without naming: a theory exports none of its private imports, the
   prelude among them. *)
let load_all foundation names =
  if names = [] then [] else
  let entry = load_text foundation "LibraryFixture"
      ("theory LibraryFixture where " ^ String.concat " " (List.map (fun name -> "import " ^ name) names)) in
  let dependency name = List.assoc_opt (Theory_name.of_string name) entry.Theory_loader.dependencies in
  List.map (fun name -> Option.get (dependency name)) names
  @ (if List.mem (Theory_name.to_string Namespace.prelude) names then []
     else Option.to_list (dependency (Theory_name.to_string Namespace.prelude)))

let load foundation name = List.hd (load_all foundation [name])
