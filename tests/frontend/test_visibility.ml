(** What a theory reaches through a private import of the source library:
    the laws registered [[algebra]] travel only along public imports, as
    every other registration does. *)
open Graded
open Check

let foundation = Foundation.create (Bootstrap.create ())

let workspace = Graded_editor.Workspace.create "../src/mathematics"

(* [Arithmetic.Natural.Basic] registers the additive laws of the naturals
   [algebra]. [Public] re-exports it, [Private] imports it privately and
   [Mixed] re-exports [Private]. *)
let chain = [
  "Private", "theory Private where import Arithmetic.Natural.Basic";
  "Public", "theory Public where import Arithmetic.Natural.Basic public";
  "Mixed", "theory Mixed where import Private public" ]

let read root name =
  match List.assoc_opt (Theory_name.to_string name) (("Root", root) :: chain) with
  | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
  | None -> Graded_editor.Workspace.read workspace name

(* The library the chain needs, checked once for every case. *)
let warm =
  let root = "theory Root where import Private import Public import Mixed" in
  fst (success (Theory_loader.load (Theory_loader.create foundation) ~read:(read root) (Theory_name.of_string "Root")))

let load root = Theory_loader.load warm ~read:(read root) (Theory_name.of_string "Root")

let () =
  run "algebra laws reach a theory only along public imports" (fun () ->
      (* The addition of the naturals is visible throughout, its laws not. *)
      let root importer = "theory Root where import Arithmetic.Natural.Addition import " ^ importer
                          ^ "\nlemma use:\n  fixes x y : ℕ\n  shows x + y = y + x\nby ring" in
      List.iter (fun importer -> match load (root importer) with
          | Ok _ -> ()
          | Error diagnostic -> check ("ring through " ^ importer ^ ": " ^ Diagnostic.to_string diagnostic) false)
        ["Arithmetic.Natural.Basic"; "Public"];
      List.iter (fun importer -> match load (root importer) with
          | Ok _ -> check ("the laws through " ^ importer ^ " are hidden") false
          | Error diagnostic ->
              let shown = Diagnostic.to_string diagnostic in
              check ("ring through " ^ importer ^ ": " ^ shown)
                (contains shown "ring: " && contains shown "Arithmetic.Natural.Basic ("))
        ["Private"; "Mixed"]);
  finish ()
