(** The durable documentation snapshot is self-contained, bounded and exact. *)
open Graded_presentation
open Check

module Snapshot = Documentation_snapshot

let write path text = Out_channel.with_open_bin path (fun channel -> output_string channel text)
let read path = In_channel.with_open_bin path In_channel.input_all

let fixture_directory = temporary_directory "graded-documentation-snapshot-fixture-"
let bodies = Filename.concat fixture_directory "documentation.bodies"
let store = Snapshot.Bodies.create bodies
let body = Snapshot.Bodies.add store

let theory : Snapshot.theory = {
  name = "Example";
  path = "Example.html";
  source_path = "source/Example.html";
  results = 1;
}

let picture_tex = "\\begin{tikzpicture}\\draw (0,0)--(1,0);\\end{tikzpicture}"

let snapshot : Snapshot.t = {
  title = "Example library";
  diagnostic_source = "/workspace/README.md";
  source_fingerprint = String.make 64 'a';
  documentation_fingerprint = String.make 64 'b';
  bodies;
  roots = ["Example"];
  theories = [theory];
  search = [Snapshot.search_of store ~theory:"Example"
               [{kind = "fact"; keyword = "lemma";
                 theory = "Example"; name = "Example.answer"; href = "Example.html#fact:Example.answer";
                 tags = ["result"; "logic"]; grades = []}]
               ["true", "documented answer"]];
  pages = [
    {path = "index.html"; title = "Example library"; description = "The examples.";
     body = body "<h1>Examples</h1>"; inserts = None; outline = None; trail_html = []; theory = None};
    {path = "Example.html"; title = "Example"; description = "An example theory.";
     body = body "<article>answer</article>"; inserts = None; outline = Some (body "<a href=\"#answer\">answer</a>");
     trail_html = ["Example"]; theory = Some "Example"};
    {path = "source/Example.html"; title = "Source of Example"; description = "An example theory.";
     body = body "<ol><li>theory Example</li></ol>"; inserts = None; outline = None;
     trail_html = ["Example"; "Source"]; theory = Some "Example"};
  ];
  assets = [{path = "assets/cards/Example.js";
             body = body "window.gradedCards.set('fact:Example.answer','<div>answer</div>');\n"}];
  pictures = [{key = Digest.to_hex (Digest.string picture_tex); tex = picture_tex;
               occurrences = [{page = "Example.html"; ordinal = 0;
                               source_uri = "file:///Example.grd"; fence_line = 3; alt = "A line"}]}];
  indexed_declarations = 1;
  producer_report = {unresolved = []; misgraded = []; unattributed = [];
                     tag_counts = ["result", 1]; unknown_tags = []; invalid_tags = []};
}

let () = Snapshot.Bodies.close store

(* The last sixteen bytes of a snapshot are the digest of the rest. *)
let resealed text =
  let payload = String.sub text 0 (String.length text - 16) in
  payload ^ Digest.string payload

(* A publication refusal with exactly [expected] as its message. *)
let refuses_with name expected action = match action () with
  | _ -> check (name ^ " (accepted)") false
  | exception Publication_error.Failed actual -> check_eq name ~show:Fun.id expected actual

(* A codec refusal, pinned to its message like [fails_with]. *)
let codec_fails name expected action = match action () with
  | _ -> check (name ^ " (accepted)") false
  | exception Snapshot.Codec.Error {message; _} -> check_eq name ~show:Fun.id expected message

(* Everything a reader gives, read whole. *)
let read_whole ?limits path = Snapshot.Reader.with_file ?limits path (fun (snapshot : Snapshot.Reader.t) : Snapshot.t ->
    {title = snapshot.title; diagnostic_source = snapshot.diagnostic_source;
     source_fingerprint = snapshot.source_fingerprint; documentation_fingerprint = snapshot.documentation_fingerprint;
     bodies = snapshot.bodies; roots = snapshot.roots; theories = snapshot.theories;
     search = List.of_seq (Snapshot.Reader.searches snapshot); pages = List.of_seq (Snapshot.Reader.pages snapshot);
     assets = snapshot.assets; pictures = snapshot.pictures; indexed_declarations = snapshot.indexed_declarations;
     producer_report = snapshot.producer_report})

let failure action = match action () with
  | _ -> None
  | exception Publication_error.Failed message -> Some message

let contains text fragment =
  let size = String.length fragment in
  let rec search index =
    index + size <= String.length text && (String.sub text index size = fragment || search (index + 1)) in
  search 0

let () =
  run "page inserts are filled exactly where their markers are" (fun () ->
      let encoded = Snapshot.Inserts.encode [3, Html.markup "<b>three</b>"; 0, Html.empty; 12, Html.markup "x:1:-->"] in
      let marker index = Html.to_string (Snapshot.Inserts.marker index) in
      check_eq "markers take their inserts and a marker without one is removed" ~show:Fun.id
        "a<b>three</b>bx:1:-->c<!-- kept -->"
        (Snapshot.Inserts.fill encoded
           ("a" ^ marker 3 ^ "b" ^ marker 12 ^ marker 0 ^ "c" ^ marker 5 ^ "<!-- kept -->"));
      refuses_with "a malformed encoding is refused"
        "documentation snapshot: malformed page inserts"
        (fun () -> Snapshot.Inserts.fill "1:9:short" "");
      refuses_with "a repeated insert is refused"
        "documentation snapshot: malformed page inserts"
        (fun () -> Snapshot.Inserts.fill "1:1:a1:1:b" "");
      refuses_with "a malformed marker is refused"
        "documentation snapshot: a malformed insert marker"
        (fun () -> Snapshot.Inserts.fill "" "<!--graded-insert:x-->"));
  run "search rows go to the store and are read back exactly" (fun () ->
      let path = Filename.concat fixture_directory "rows.bodies" in
      let rows : Snapshot.search_entry list = [
        {kind = "fact"; keyword = "lemma"; theory = "Example"; name = "Example.a:b"; href = "Example.html#a";
         tags = ["1:2"; ""]; grades = ["C"]};
        {kind = "theory"; keyword = "theory"; theory = "Example"; name = "Example"; href = "Example.html";
         tags = []; grades = []}] in
      let rows_store = Snapshot.Bodies.create path in
      let search = Snapshot.search_of rows_store ~theory:"Example" rows ["x:1", ""; "", "prose"] in
      invalid_with "a row of another theory is refused"
        "Documentation_snapshot.search_of: a row of Example among those of Other"
        (fun () -> Snapshot.search_of rows_store ~theory:"Other" rows ["", ""; "", ""]);
      invalid_with "texts that are not one for each row are refused"
        "Documentation_snapshot.search_of: the texts are not one for each row"
        (fun () -> Snapshot.search_of rows_store ~theory:"Example" rows ["", ""]);
      Snapshot.Bodies.close rows_store;
      check "the rows read back exactly" (Snapshot.search_rows path search = rows);
      check "and their texts" (Snapshot.search_texts path search = ["x:1", ""; "", "prose"]);
      check_eq "the count is the rows'" ~show:string_of_int 2 search.count);
  run "documentation snapshots round-trip every presentation field" (fun () ->
      let path = Filename.concat fixture_directory "exact.snapshot" in
      Snapshot.Codec.write_file path snapshot;
      check "the fixed-order codec is exact" (read_whole path = snapshot);
      let paths (pages : Snapshot.page list) = List.map (fun (page : Snapshot.page) -> page.path) pages in
      Snapshot.Reader.with_file path (fun reader ->
          check "the reader knows every page's path before reading a page"
            (reader.page_paths = paths snapshot.pages);
          let pages = Snapshot.Reader.pages reader in
          let first = Seq.uncons pages in
          check "sequences over the one file read independently and again"
            (List.of_seq (Snapshot.Reader.searches reader) = snapshot.search
             && List.of_seq pages = snapshot.pages
             && Option.map fst first = Some (List.hd snapshot.pages)
             && Option.map (fun (_, rest) -> paths (List.of_seq rest)) first = Some (List.tl (paths snapshot.pages))));
      let escaped = Snapshot.Reader.with_file path Snapshot.Reader.pages in
      check "a sequence forced after its file is closed is refused"
        (match Seq.uncons escaped with
         | _ -> false
         | exception Snapshot.Codec.Error _ -> true));

  run "documentation snapshot validation catches broken ownership" (fun () ->
      let negative = {snapshot with theories = [{theory with results = -1}]} in
      invalid_with "declaration counts are nonnegative"
        "documentation snapshot: negative declaration count for Example"
        (fun () -> Snapshot.validate negative);
      let missing_root = {snapshot with roots = ["Missing"]} in
      invalid_with "roots cannot name theories absent from the snapshot"
        "documentation snapshot: unknown root theory Missing"
        (fun () -> Snapshot.validate missing_root);
      let malformed = {snapshot with source_fingerprint = "not-a-blake256-digest"} in
      invalid_with "publication receipts are fixed lowercase BLAKE256 hex" "documentation snapshot: invalid source fingerprint"
        (fun () -> Snapshot.validate malformed));

  run "documentation snapshot output paths are confined" (fun () ->
      let escapes = [""; "/absolute.html"; "../outside.html"; "pages/../outside.html";
                     "pages//outside.html"; "pages\\outside.html"; "./outside.html"] in
      List.iter (fun path ->
          let escaped = {snapshot with pages = [{(List.hd snapshot.pages) with path}]} in
          invalid_with ("unsafe output path is refused: " ^ path) ("documentation snapshot: unsafe page output path " ^ path)
            (fun () -> Snapshot.validate escaped)) escapes;
      let collision = {snapshot with assets = [{path = theory.path; body = (List.hd snapshot.assets).body}]} in
      invalid_with "assets cannot overwrite a generated page"
        "documentation snapshot: duplicate output path Example.html"
        (fun () -> Snapshot.validate collision));

  run "documentation snapshot pages and picture jobs are exact" (fun () ->
      let without_source = {snapshot with
        pages = List.filter (fun (page : Snapshot.page) -> page.path <> theory.source_path) snapshot.pages} in
      invalid_with "each theory must carry its exact frozen source page"
        "documentation snapshot: missing source page source/Example.html"
        (fun () -> Snapshot.validate without_source);
      let corrupt = {snapshot with pictures = [{(List.hd snapshot.pictures) with key = "not-the-digest"}]} in
      invalid_with "picture keys are the digest of their captured TeX"
        "documentation snapshot: invalid picture digest not-the-digest"
        (fun () -> Snapshot.validate corrupt);
      let picture = List.hd snapshot.pictures in
      let occurrence = List.hd picture.occurrences in
      let duplicate = {snapshot with pictures = [{picture with occurrences = [occurrence; occurrence]}]} in
      invalid_with "a page placeholder belongs to one captured picture"
        "documentation snapshot: duplicate picture occurrence on Example.html"
        (fun () -> Snapshot.validate duplicate));

  run "documentation snapshot decoding rejects corruption and trailing state" (fun () ->
      let directory = temporary_directory "graded-documentation-snapshot-corrupt-" in
      let path = Filename.concat directory "library.gds" in
      Snapshot.Codec.write_file path snapshot;
      let encoded = Bytes.of_string (read path) in
      let version_last = String.length "GRADED-DOCUMENTATION-SNAPSHOT\n" + 3 in
      Bytes.set encoded version_last (Char.chr (Char.code (Bytes.get encoded version_last) + 1));
      write path (resealed (Bytes.to_string encoded));
      codec_fails "unknown versions are refused" "unsupported version 10" (fun () -> read_whole path);
      Snapshot.Codec.write_file path snapshot;
      write path (resealed (read path ^ "x"));
      codec_fails "trailing process state is refused" "trailing data" (fun () -> read_whole path);
      Snapshot.Codec.write_file path snapshot;
      let text = read path in
      let index = let rec find i = if String.sub text i 10 = "index.html" then i else find (i + 1) in find 0 in
      write path (resealed (String.sub text 0 index ^ "../ex.html"
                            ^ String.sub text (index + 10) (String.length text - index - 10)));
      codec_fails "a sealed file is validated as it is read"
        "documentation snapshot: unsafe page output path ../ex.html" (fun () -> read_whole path));

  run "a damaged snapshot file is refused before it is parsed" (fun () ->
      let directory = temporary_directory "graded-documentation-snapshot-damage-" in
      let path = Filename.concat directory "library.gds" in
      Snapshot.Codec.write_file path snapshot;
      let intact = read path in
      let flipped = Bytes.of_string intact in
      let middle = String.length intact / 2 in
      Bytes.set flipped middle (Char.chr (Char.code (Bytes.get flipped middle) lxor 1));
      write path (Bytes.to_string flipped);
      codec_fails "a changed byte is refused" "snapshot does not match its digest" (fun () -> read_whole path);
      write path (String.sub intact 0 middle);
      codec_fails "a truncated file is refused" "snapshot does not match its digest" (fun () -> read_whole path);
      write path "x";
      codec_fails "a file too short for its digest is refused" "truncated snapshot" (fun () -> read_whole path));

  run "the body store returns exactly what was added, or refuses" (fun () ->
      let directory = temporary_directory "graded-documentation-bodies-" in
      let path = Filename.concat directory "documentation.bodies" in
      let writer = Snapshot.Bodies.create path in
      let added = List.concat (List.map Domain.join (List.init 4 (fun worker ->
          Domain.spawn (fun () -> List.init 200 (fun index ->
              let text = String.make (index + 1) (Char.chr (65 + worker)) in
              text, Snapshot.Bodies.add writer text))))) in
      Snapshot.Bodies.close writer;
      check "concurrent additions stay whole"
        (List.for_all (fun (text, body) -> Snapshot.Bodies.read path body = text) added);
      let text, body = List.hd added in
      let intact = read path in
      write path (String.map (fun character -> if character = text.[0] then 'z' else character) intact);
      check "changed bytes are refused"
        (match failure (fun () -> Snapshot.Bodies.read path body) with
         | Some message -> contains message "digest"
         | None -> false);
      write path "";
      check "a truncated store is refused"
        (match failure (fun () -> Snapshot.Bodies.read path body) with
         | Some message -> contains message "truncated"
         | None -> false));

  run "documentation snapshot bounds apply before strings are allocated" (fun () ->
      let directory = temporary_directory "graded-documentation-snapshot-bounds-" in
      let path = Filename.concat directory "library.gds" in
      Snapshot.Codec.write_file path snapshot;
      let limits : Snapshot.Codec.limits = {max_bytes = 256; max_string_bytes = 64; max_items = 128} in
      codec_fails "an oversized file is refused from its metadata" "snapshot exceeds the byte limit"
        (fun () -> read_whole ~limits path);
      let prior = read path in
      let write_limits : Snapshot.Codec.limits = {max_bytes = 4096; max_string_bytes = 4; max_items = 128} in
      invalid_with "oversized fields are refused while writing" "documentation snapshot: string exceeds the codec limit"
        (fun () -> Snapshot.Codec.write_file ~limits:write_limits path snapshot);
      check_eq "a refused atomic replacement preserves the complete prior snapshot" ~show:Fun.id prior (read path));
  finish ()
