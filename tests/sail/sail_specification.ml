(** The record of the Arm specification's agreement with its translation;
    see the interface. *)

let translator = "bin/sail_to_graded"
let arm = Filename.concat translator "arm"
let manifest = Filename.concat arm "specification.tsv"
let features = "bin/arm_to_graded/aarchmrs/features.tsv"
(* The specification's directory relative to the root: its path beneath the
   root of the repository library that owns it. *)
let specification root =
  let theory = Graded.Theory_name.of_string "Language.AArch64.Specification.Specification" in
  match Graded_editor.Library.Collection.root (Repository_libraries.collection root) theory with
  | None -> failwith "no library of the repository owns Language.AArch64.Specification"
  | Some library ->
      let repository = Graded_editor.Workspace.root (Graded_editor.Workspace.create root) ^ "/" in
      if not (String.starts_with ~prefix:repository library) then
        failwith (Printf.sprintf "the library %s holding the specification lies outside the repository" library)
      else
        let relative = String.sub library (String.length repository) (String.length library - String.length repository) in
        Filename.concat relative "Language/AArch64/Specification"

(* The files directly in a directory that a predicate keeps, by path
   relative to the root. *)
let files root directory keep =
  Sys.readdir (Filename.concat root directory) |> Array.to_list
  |> List.filter (fun name ->
      keep name && not (Sys.is_directory (Filename.concat root (Filename.concat directory name))))
  |> List.map (Filename.concat directory)

let rec theories root directory =
  Sys.readdir (Filename.concat root directory) |> Array.to_list
  |> List.concat_map (fun name ->
      let path = Filename.concat directory name in
      if Sys.is_directory (Filename.concat root path) then theories root path
      else if Filename.check_suffix name ".grd" then [path] else [])

let source name =
  List.exists (Filename.check_suffix name) [".ml"; ".mli"; ".c"; ".tsv"]
  || List.mem name ["dune"; "dune-project"; "toolchain.sh"; "survey.sh"; "survey-output.sh"]

let text ~root =
  let row kind path = String.concat "\t" [kind; path; Digest.to_hex (Digest.file (Filename.concat root path))] in
  let translator_files =
    files root translator source @ files root arm (fun name -> Filename.concat arm name <> manifest) @ [features] in
  let rows =
    List.map (row "translator") (List.sort compare translator_files)
    @ List.map (row "theory") (List.sort compare (theories root (specification root))) in
  String.concat "\n"
    ("# The translator files that the Arm translation reads and the theories of"
     :: "# Language.AArch64.Specification, with their MD5 digests, when make"
     :: "# sail-arm-record last found the theories equal to the translation."
     :: rows) ^ "\n"

let rows text =
  String.split_on_char '\n' text
  |> List.filter_map (fun line ->
      if line = "" || line.[0] = '#' then None
      else match String.split_on_char '\t' line with
        | [kind; path; digest] -> Some ((kind, path), digest)
        | _ -> failwith ("a malformed row of the specification record: " ^ line))
