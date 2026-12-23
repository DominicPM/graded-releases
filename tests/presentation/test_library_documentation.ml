(** Library metadata selection is independent of theory and asset roots. *)
open Graded_presentation
open Check

(* A publication refusal whose message contains [expected]. *)
let refuses_reporting name expected action = match action () with
  | _ -> check (name ^ " (accepted)") false
  | exception Publication_error.Failed actual ->
      check (name ^ ": " ^ actual) (Option.is_some (Graded.Text.find actual expected))

let write path text =
  Graded_core.File.make_directory (Filename.dirname path);
  Out_channel.with_open_bin path (fun channel -> output_string channel text)
let read path = In_channel.with_open_bin path In_channel.input_all
let registry = "## Tags\n\n| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n| `results` | Results | Notable results | ordinal | https://example.test/results |\n"
let catalogue = "## Shapes\n\nSubject: Shapes\n\n| Result | Fact | Grade |\n| --- | --- | --- |\n| A point | `Shapes.Basic.point` | I |\n\n" ^ registry
let configure root path = write (Filename.concat root "documentation.json")
    (Graded_wire.Json.encode (Object ["version", Graded_wire.Json.integer 1; "catalogue", String path]))

let () =
  run "unconfigured roots preserve the optional README default" (fun () ->
      let root = temporary_directory "graded-library-docs-default-" in
      let empty = Library_documentation.capture root in
      check "an absent README contributes no metadata" (Library_documentation.catalogue empty = [] && Library_documentation.tags empty = []);
      Library_documentation.verify empty;
      write (Filename.concat root "README.md") catalogue;
      refuses_reporting "creating a formerly absent source invalidates its snapshot"
        "/README.md: documentation input changed during checking or publication"
        (fun () -> Library_documentation.verify empty);
      let inputs = Library_documentation.capture root in
      check "the default catalogue is read" (List.map (fun (area : Catalogue.area) -> area.title) (Library_documentation.catalogue inputs) = ["Shapes"]);
      check "the registry is read from the same source" (List.map (fun (set : Tag_registry.set) -> set.name) (Library_documentation.tags inputs) = ["results"]);
      Library_documentation.verify inputs;
      let identity = Library_documentation.fingerprint inputs in
      Unix.utimes (Filename.concat root "README.md") 1. 1.;
      check_eq "metadata timestamps do not enter its content identity" ~show:Fun.id identity
        (Library_documentation.fingerprint (Library_documentation.capture root));
      write (Filename.concat root "documentation.json") "{broken";
      refuses_reporting "adding configuration invalidates a previously default selection"
        "/documentation.json: documentation input changed during checking or publication"
        (fun () -> Library_documentation.verify inputs));

  run "configured external metadata is canonical and watched independently" (fun () ->
      let project = temporary_directory "graded-library-docs-config-" in
      let root = Filename.concat project "theories" in
      Graded_core.File.make_directory root;
      write (Filename.concat project "book/catalogue.md") catalogue;
      write (Filename.concat root "README.md") "A short overview, not the catalogue.\n";
      configure root "../book/catalogue.md";
      let inputs = Library_documentation.capture root in
      let identity = Library_documentation.fingerprint inputs in
      check_eq "diagnostics name the canonical external source" ~show:Fun.id
        (Unix.realpath (Filename.concat project "book/catalogue.md")) (Library_documentation.path inputs);
      check "subject names remain data, independent of metadata location"
        (List.map (fun (area : Catalogue.area) -> area.subject) (Library_documentation.catalogue inputs) = [Some "Shapes"]);
      write (Filename.concat root "README.md") "A revised overview.\n";
      Library_documentation.verify inputs;
      write (Filename.concat project "book/catalogue.md") (catalogue ^ "\nchanged\n");
      check "metadata bytes change its content identity"
        (identity <> Library_documentation.fingerprint (Library_documentation.capture root));
      refuses_reporting "metadata edits invalidate publication"
        "/book/catalogue.md: documentation input changed during checking or publication"
        (fun () -> Library_documentation.verify inputs);
      let changed = Library_documentation.capture root in
      configure root "../book/missing.md";
      refuses_reporting "selector changes invalidate its snapshot"
        "/theories/documentation.json: documentation input changed during checking or publication"
        (fun () -> Library_documentation.verify changed);
      refuses_reporting "an explicit missing source cannot fall back to README"
        "/book/missing.md: configured documentation metadata is missing"
        (fun () -> Library_documentation.capture root));

  run "malformed and oversized metadata inputs are ordinary refusals" (fun () ->
      let root = temporary_directory "graded-library-docs-invalid-" in
      let config = Filename.concat root "documentation.json" in
      List.iter (fun (text, expected) ->
          write config text;
          refuses_reporting "invalid selector is refused" ("/documentation.json: " ^ expected)
            (fun () -> Library_documentation.capture root))
        ["{", "JSON at byte 1: expected '\"'";
         "{}", "version: missing object member version";
         "{\"version\":2,\"catalogue\":\"a.md\"}", "unsupported documentation configuration version";
         "{\"version\":1,\"catalogue\":\"\"}", "catalogue must be a nonempty relative path";
         "{\"version\":1,\"catalogue\":\"/absolute.md\"}", "catalogue must be a nonempty relative path";
         "{\"version\":1,\"catalogue\":\"a.md\",\"typo\":true}", "unknown documentation field typo"];
      configure root "catalogue.md";
      write (Filename.concat root "catalogue.md") "## Tags\n\n| broken | table |\n| --- | --- |\n| a | b |\n";
      refuses_reporting "a malformed selected registry is refused"
        "/catalogue.md:3: a table under the Tags heading must have the header Tag | List | Title | Key | Link"
        (fun () -> Library_documentation.capture root);
      write (Filename.concat root "catalogue.md") (String.make (8 * 1024 * 1024 + 1) 'x');
      refuses_reporting "metadata byte limits are enforced before parsing"
        "/catalogue.md: documentation input exceeds its byte allowance"
        (fun () -> Library_documentation.capture root));

  run "stable symlinks are captured but retargeting is refused" (fun () ->
      let root = temporary_directory "graded-library-docs-links-" in
      write (Filename.concat root "first.md") registry;
      write (Filename.concat root "second.md") registry;
      let selected = Filename.concat root "selected.md" in
      Unix.symlink (Filename.concat root "first.md") selected;
      configure root "selected.md";
      let inputs = Library_documentation.capture root in
      let identity = Library_documentation.fingerprint inputs in
      Library_documentation.verify inputs;
      Unix.unlink selected;
      Unix.symlink (Filename.concat root "second.md") selected;
      check "canonical retargeting changes the identity even for equal bytes"
        (identity <> Library_documentation.fingerprint (Library_documentation.capture root));
      refuses_reporting "retargeting the source invalidates even equal bytes"
        "/selected.md: documentation input changed during checking or publication"
        (fun () -> Library_documentation.verify inputs));

  run "changing metadata during rendering preserves the previous site" (fun () ->
      let root = temporary_directory "graded-library-docs-publication-" in
      let source = Filename.concat root "README.md" and output = Filename.concat root "site" in
      write source registry;
      let open Graded in
      let base = Foundation.create (Bootstrap.create ()) in
      let checked = Check.check_document ~uri:"file:///Fixture.grd" ~version:0 base
          "/// A fixture.\n///\n/// ```tikz A line\n/// \\begin{tikzpicture}\\draw (0,0) -- (1,0);\\end{tikzpicture}\n/// ```\ntheory Fixture where\n\n/// A fact.\nlemma fact: shows ⊤ by truth\n" |> success in
      let checked = Theory_document.presentation_of_checked checked in
      let inputs = Library_documentation.capture root in
      let publish draw = Site_fixture.write ~draw ~tags:(Library_documentation.tags inputs)
          ~accept:(fun report -> Library_documentation.verify inputs; Site_fixture.clean report)
          ~base ~output ~roots:[Theory_name.of_string "Fixture"] [Theory_name.of_string "Fixture", checked] in
      ignore (publish (fun _ -> Ok "<svg/>"));
      let previous = read (Filename.concat output "Fixture.html") in
      refuses_reporting "a changed source refuses staged publication"
        "/README.md: documentation input changed during checking or publication"
        (fun () ->
          publish (fun _ -> write source (registry ^ "\nChanged while rendering.\n"); Ok "<svg/>"));
      check_eq "the prior site survives" ~show:Fun.id previous (read (Filename.concat output "Fixture.html")));
  finish ()
