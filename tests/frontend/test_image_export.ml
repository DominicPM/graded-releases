(** A library closure installed from its images joins each theory's imports
    as an importer that installs none of them would join them: every such
    join, and each theory's own declarations read over it, are those of the
    real import join ({!Theory_image.export_validations}). *)
open Graded
open Check

let base = Foundation.create (Bootstrap.create ())
let secret = String.make 32 's'
let workspace = Graded_editor.Workspace.create "../src/mathematics"

(* The quotient of a carrier imports the naturals' addition, which restates
   simplification rules of the prelude, and maps of carriers, which record
   facts by their transport: each is joined from the theory installed. *)
let root = Theory_name.of_string "Algebra.Carrier.Quotient"

let load directory =
  let store = Theory_image.create ~secret ~directory () in
  Fun.protect ~finally:(fun () -> Theory_image.close store) (fun () ->
      let loaded, _ = success (Theory_loader.load ~jobs:1
          (Theory_loader.create ~verifier:(Theory_image.verifier store) base) ~read:(Graded_editor.Workspace.read workspace) root) in
      Theory_image.drain store;
      (* The built-in base is not checked. *)
      List.length (List.filter (fun (_, entry) -> Option.is_some (Theory_loader.checked entry)) (Theory_loader.entries loaded)))

let () =
  run "a closure joins each theory's imports alike without installing them" (fun () ->
      (* Only this case validates: the other library tests keep their pace. *)
      Unix.putenv "GRADED_VALIDATE_EXPORT" "1";
      Fun.protect ~finally:(fun () -> Unix.putenv "GRADED_VALIDATE_EXPORT" "") @@ fun () ->
      let directory = Filename.concat (temporary_directory "image-export") "images" in
      let validated () = fst (Theory_image.export_validations ()) in
      let before = validated () in
      let theories = load directory in
      check_eq "every theory checked from source joins its imports alike" ~show:string_of_int theories
        (validated () - before);
      let before = validated () in
      ignore (load directory);
      check_eq "every theory installed, and the root checked again, joins its imports alike" ~show:string_of_int theories
        (validated () - before));
  finish ()
