(** The production documentation pipeline; see the interface. *)
open Graded
open Graded_presentation

module Snapshot = Documentation_snapshot

type undrawn = Documentation_snapshot_site.undrawn = {
  page : string;
  location : (string * int) option;
  reason : string;
}

type misgraded = Snapshot.misgraded = {
  names : string list;
  stated : string list;
  proved : string list;
}

type report = Documentation_snapshot_site.report = {
  pages : int;
  declarations : int;
  dangling : (string * string) list;
  duplicate_ids : (string * string) list;
  pictures : int;
  undrawn : undrawn list;
  unresolved : string list;
  misgraded : misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}

let clean = Documentation_snapshot_site.clean

type frozen = { snapshot : Snapshot.t; root : string }

let source_root () =
  let root = Unix.realpath (Filename.temp_dir "graded-site-fixture-" "") in
  at_exit (fun () -> if Graded_host.File_tree.exists root then Graded_host.File_tree.remove root);
  Out_channel.with_open_bin (Filename.concat root "Inventory.grd")
    (fun channel -> output_string channel "theory Inventory where\n");
  root

let freeze ?jobs ?catalogue ?tags ?asset_root ?cache ~base ~roots theories =
  let root = source_root () in
  let source_fingerprint = Library_validation.fingerprint (Library_validation.snapshot_sources root) in
  let documentation_fingerprint = Library_documentation.fingerprint (Library_documentation.capture root) in
  let store_directory = Unix.realpath (Filename.temp_dir "graded-site-bodies-" "") in
  at_exit (fun () -> if Graded_host.File_tree.exists store_directory then Graded_host.File_tree.remove store_directory);
  let bodies = Filename.concat store_directory "documentation.bodies" in
  let snapshot = Documentation_snapshot_extraction.freeze ?jobs ?catalogue ?tags ?asset_root ?cache ~bodies ~base ~roots
      ~diagnostic_source:(Filename.concat root "README.md") ~source_fingerprint ~documentation_fingerprint theories in
  {snapshot; root}

type summary = {
  page_count : int;
  theory_count : int;
  search_count : int;
  indexed_declarations : int;
  picture_alternatives : string list;
}

let summary {snapshot; _} = {
  page_count = List.length snapshot.pages;
  theory_count = List.length snapshot.theories;
  search_count = List.fold_left (fun count (search : Snapshot.search) -> count + search.count) 0 snapshot.search;
  indexed_declarations = snapshot.indexed_declarations;
  picture_alternatives = List.concat_map (fun (picture : Snapshot.picture) ->
      List.map (fun (occurrence : Snapshot.picture_occurrence) -> occurrence.alt) picture.occurrences)
      snapshot.pictures;
}

(* As graded_cli html does, the snapshot is written beside its store and
   rendered from the file. *)
let render ?jobs ?draw ?accept ~output {snapshot; root} =
  let path = Filename.concat (Filename.dirname snapshot.bodies) "documentation.snapshot" in
  Snapshot.Codec.write_file path snapshot;
  Snapshot.Reader.with_file path (fun snapshot ->
      Documentation_snapshot_site.write ?jobs ?draw ?accept ~root ~output snapshot)

let write ?jobs ?draw ?catalogue ?tags ?asset_root ?cache ?accept ~base ~output ~roots theories =
  render ?jobs ?draw ?accept ~output (freeze ?jobs ?catalogue ?tags ?asset_root ?cache ~base ~roots theories)

let files directory =
  let rec walk path =
    if Sys.is_directory path then
      Sys.readdir path |> Array.to_list |> List.sort String.compare
      |> List.concat_map (fun child -> walk (Filename.concat path child))
    else [path, In_channel.with_open_bin path In_channel.input_all] in
  List.map (fun (path, contents) ->
      String.sub path (String.length directory) (String.length path - String.length directory), contents) (walk directory)
