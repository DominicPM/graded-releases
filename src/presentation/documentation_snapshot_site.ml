[@@@warning "+4"]

(** Theory-free snapshot publication; see the interface. *)

module S = Documentation_snapshot
open Site_content

type undrawn = { page : string; location : (string * int) option; reason : string }
type report = {
  pages : int;
  declarations : int;
  dangling : (string * string) list;
  duplicate_ids : (string * string) list;
  pictures : int;
  undrawn : undrawn list;
  unresolved : string list;
  misgraded : S.misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}

let clean report =
  report.dangling = [] && report.duplicate_ids = [] && report.undrawn = [] && report.unresolved = []
  && report.misgraded = [] && report.unattributed = []
  && report.unknown_tags = [] && report.invalid_tags = []

let generated_path path =
  path = "assets/library-tree.js" || path = "assets/search-index.js"
  || String.starts_with ~prefix:"assets/search/" path
  || List.exists (fun (static, _) -> static = path) Site_assets.files

let validate_assets (snapshot : S.Reader.t) =
  List.iter (fun (asset : S.asset) ->
      if generated_path asset.path then
        invalid_arg ("documentation snapshot: captured asset collides with generated asset " ^ asset.path))
    snapshot.assets

let verify_fingerprints ~root sources (snapshot : S.Reader.t) =
  let source = Graded.Library_validation.fingerprint sources in
  let documentation = Library_documentation.fingerprint (Library_documentation.capture root) in
  if source <> snapshot.source_fingerprint then
    Publication_error.fail (snapshot.diagnostic_source ^ ": theory sources changed during checking or publication");
  if documentation <> snapshot.documentation_fingerprint then
    Publication_error.fail (snapshot.diagnostic_source ^ ": documentation inputs changed during checking or publication")

(* The library's theories and their result counts, in as many parts as they
   take, as every large script is written. *)
let tree_file output theories =
  let open Graded_wire.Json in
  let rows = List.map (fun (theory : S.theory) ->
      encode ~max_bytes:part_bytes (Array [String theory.name; integer theory.results])) theories in
  let path = "assets/library-tree.js" in
  List.iter (fun (path, contents) -> write_file (Filename.concat output path) contents)
    (script_asset ~path ~before:"window.gradedTree=(" ~continued:"window.gradedTree=window.gradedTree.concat("
       ~after:");\n" rows);
  path

(* The occurrence a page's placeholder must match, by page and ordinal. *)
let picture_manifest (snapshot : S.Reader.t) =
  let manifest = Hashtbl.create 64 in
  List.iter (fun (picture : S.picture) -> List.iter (fun (occurrence : S.picture_occurrence) ->
      Hashtbl.add manifest (occurrence.page, occurrence.ordinal) (picture, occurrence)) picture.occurrences)
    snapshot.pictures;
  manifest

(* The ordinals of a page's placeholders, each checked against the manifest. *)
let checked_placeholders manifest page html =
  List.map (fun (found : Site_content.picture_occurrence) ->
      (match Hashtbl.find_opt manifest (page, found.ordinal) with
       | Some ((picture : S.picture), (occurrence : S.picture_occurrence))
         when picture.key = found.key && picture.tex = found.tex
              && occurrence.alt = Html.unescape found.alt -> ()
       | Some _ -> invalid_arg (Printf.sprintf "documentation snapshot: TikZ placeholder %d on %s does not match its manifest"
                                  found.ordinal page)
       | None -> invalid_arg (Printf.sprintf "documentation snapshot: unrecorded TikZ placeholder %d on %s"
                                found.ordinal page));
      found.ordinal) (picture_occurrences html)

let require_all_placeholders manifest seen =
  let found = Hashtbl.create (Hashtbl.length manifest) in
  List.iter (fun (page, ordinals) -> List.iter (fun ordinal -> Hashtbl.replace found (page, ordinal) ()) ordinals) seen;
  Hashtbl.iter (fun (page, ordinal) _ -> if not (Hashtbl.mem found (page, ordinal)) then
      invalid_arg (Printf.sprintf "documentation snapshot: missing TikZ placeholder %d on %s" ordinal page)) manifest

(* Each page's occurrences of each picture, in order of appearance. *)
let occurrences_by_page (pictures : S.picture list) =
  let by_page = Hashtbl.create 64 in
  List.iter (fun (picture : S.picture) ->
      List.iter (fun (occurrence : S.picture_occurrence) ->
          let keyed = Option.value ~default:[] (Hashtbl.find_opt by_page occurrence.page) in
          Hashtbl.replace by_page occurrence.page ((picture.key, occurrence) :: keyed)) picture.occurrences) pictures;
  Hashtbl.iter (fun page keyed ->
      Hashtbl.replace by_page page
        (List.sort (fun (_, (left : S.picture_occurrence)) (_, (right : S.picture_occurrence)) ->
             Int.compare left.ordinal right.ordinal) keyed)) (Hashtbl.copy by_page);
  by_page

let render_pictures preview by_page cache page html =
  let html = inline_previews preview html in
  let html, failures = draw_pictures cache html in
  let remaining = Hashtbl.create 16 in
  List.iter (fun (key, occurrence) ->
      Hashtbl.replace remaining key (Option.value ~default:[] (Hashtbl.find_opt remaining key) @ [occurrence]))
    (Option.value ~default:[] (Hashtbl.find_opt by_page page));
  let undrawn = List.map (fun (key, (failure : Tikz.failure)) ->
      let occurrence = match Hashtbl.find_opt remaining key with
        | Some (occurrence :: rest) -> Hashtbl.replace remaining key rest; Some occurrence
        | Some [] | None -> None in
      let location = Option.map (fun (occurrence : S.picture_occurrence) ->
          occurrence.source_uri, occurrence.fence_line + Option.value ~default:0 failure.line) occurrence in
      {page; location; reason = failure.message}) failures in
  html, undrawn

(* A page's distinct anchors as one string, sorted, each ended by NUL: a
   library has millions of them, and they are kept until every page is
   written. *)
module Names = struct
  let separator = '\000'

  let of_list names =
    let buffer = Buffer.create 256 in
    List.iter (fun name -> Buffer.add_string buffer name; Buffer.add_char buffer separator)
      (List.sort_uniq String.compare names);
    Buffer.contents buffer

  let mem blob name =
    let rec search low high =
      low < high &&
      let middle = (low + high) / 2 in
      (* The entry holding [middle] starts after the last separator before it. *)
      let start = match String.rindex_from_opt blob (middle - 1) separator with
        | Some previous when previous >= low -> previous + 1
        | _ -> low in
      let stop = String.index_from blob start separator in
      match String.compare name (String.sub blob start (stop - start)) with
      | 0 -> true
      | order when order < 0 -> search low start
      | _ -> search (stop + 1) high in
    search 0 (String.length blob)

end

(* A page's anchors, those it defines more than once, and the site paths
   its links and embedded resources name, from its parts, each a sequence
   of whole elements. *)
let links_of parts =
  let values name = List.concat_map (attribute_values name) parts in
  let ids = List.map Html.unescape (values "id") in
  let seen = Hashtbl.create 64 and repeated = ref [] in
  List.iter (fun id ->
      if Hashtbl.mem seen id then repeated := id :: !repeated else Hashtbl.add seen id ()) ids;
  Names.of_list ids, List.sort_uniq String.compare !repeated,
  List.sort_uniq String.compare (List.filter (fun href -> not (external_link href))
                                   (List.map Html.unescape (values "href" @ values "src")))

(* What every page links, each target once, however many pages link it:
   a page and the anchor on it, if any, with the first page by name that
   links it and the link as that page writes it. A whole library's pages
   link far fewer distinct places than they write links. *)
type targets = { lock : Mutex.t; wanted : (string * string option, string * string) Hashtbl.t }

let targets () = {lock = Mutex.create (); wanted = Hashtbl.create 4096}

let want targets page hrefs =
  let located = List.map (fun href ->
      let target, fragment = match String.index_opt href '#' with
        | Some hash -> String.sub href 0 hash,
                       Some (percent_decode (String.sub href (hash + 1) (String.length href - hash - 1)))
        | None -> href, None in
      let target = if target = "" then (if String.contains page '/' then "./" else page) else target in
      (target, fragment), (page, href)) hrefs in
  Mutex.protect targets.lock (fun () ->
      List.iter (fun (place, citation) -> match Hashtbl.find_opt targets.wanted place with
          | Some first when compare first citation <= 0 -> ()
          | Some _ | None -> Hashtbl.replace targets.wanted place citation) located)

let dangling targets pages asset_paths =
  let anchors = Hashtbl.create (List.length pages) in
  List.iter (fun (page, ids) -> Hashtbl.replace anchors page ids) pages;
  let assets = Hashtbl.create (List.length asset_paths) in
  List.iter (fun path -> Hashtbl.replace assets path ()) asset_paths;
  let resolves target fragment =
    match fragment, Hashtbl.find_opt anchors target with
    | None, Some _ -> true
    | None, None -> Hashtbl.mem assets target
    | Some fragment, Some ids -> Names.mem ids fragment
    | Some _, None -> false in
  Hashtbl.fold (fun (target, fragment) citation found ->
      if resolves target fragment then found else citation :: found) targets.wanted []
  |> List.sort_uniq compare

(* The page body bytes the pages being written may have between them. *)
let render_budget = 64 * 1024 * 1024

let write_generation ?(jobs = 1) ?draw ?(on_page = ignore) ~output (snapshot : S.Reader.t) =
  validate_assets snapshot;
  prepare output;
  let pictures = pictures ?draw () in
  let read = S.Bodies.read snapshot.bodies in
  let assets = Hashtbl.create (List.length snapshot.assets) in
  List.iter (fun (asset : S.asset) -> Hashtbl.replace assets asset.path asset.body) snapshot.assets;
  let preview path = Option.map read (Hashtbl.find_opt assets path) in
  let manifest = picture_manifest snapshot in
  let by_page = occurrences_by_page snapshot.pictures in
  let targets = targets () in
  (* A reference to a theory is linked when the theory has a page here. *)
  let written = Hashtbl.create (List.length snapshot.page_paths) in
  List.iter (fun path -> Hashtbl.replace written path ()) snapshot.page_paths;
  let resolve ?json text =
    Documentation_html.resolve_theories ~written:(fun theory -> Hashtbl.mem written (Entity_index.page theory)) ?json text in
  (* Pages are read from the snapshot as they are rendered. *)
  (* A page's parts are HTML this program wrote, read back from stores
     whose digests check. *)
  let stored body = Html.trusted (read body) in
  (* Writing a page holds several copies of its body, and the largest are
     a hundred times the smallest, so pages start while those under way
     have room in a budget of body bytes: a giant page is written alone. *)
  let budget = render_budget, fun (page : S.page) -> S.Bodies.length page.body in
  let rendered = Parallel.map ~jobs ~budget (S.Reader.pages snapshot) (fun (page : S.page) ->
      let body_html = resolve (S.page_body snapshot.bodies page) in
      let ordinals = checked_placeholders manifest page.path body_html in
      let body, failures = render_pictures preview by_page pictures page.path (Html.trusted body_html) in
      let opening, closing = Layout.frame ~path:page.path ~title:page.title ~description:page.description
          ?outline:(Option.map stored page.outline)
          ~trail:(List.map Html.trusted page.trail_html) ?theory:page.theory () in
      (* The frame is written around the body, which is never joined to it. *)
      let parts = List.map Html.to_string [opening; body; closing] in
      write_parts (Filename.concat output page.path) parts;
      on_page ();
      let ids, repeated, hrefs = links_of parts in
      want targets page.path hrefs;
      ((page.path, ids), List.map (fun id -> page.path, id) repeated), (page.path, ordinals), failures) in
  let pages = List.map (fun ((links, _), _, _) -> links) rendered in
  require_all_placeholders manifest (List.map (fun (_, ordinals, _) -> ordinals) rendered);
  (* Interactive figures are written as their authors wrote them; every
     other asset is the site's own script of JSON strings of HTML. *)
  List.iter (fun (asset : S.asset) ->
      let contents = read asset.body in
      write_file (Filename.concat output asset.path)
        (if String.starts_with ~prefix:"assets/diagrams/" asset.path then contents else resolve ~json:true contents))
    snapshot.assets;
  List.iter (fun (path, contents) -> write_file (Filename.concat output path) contents) Site_assets.files;
  let write path contents = write_file (Filename.concat output path) contents in
  let search = Search_data.files ~bodies:snapshot.bodies (fun () -> S.Reader.searches snapshot) write in
  let tree = tree_file output snapshot.theories in
  let asset_paths = tree :: search @ List.map fst Site_assets.files
                    @ List.map (fun (asset : S.asset) -> asset.path) snapshot.assets in
  let produced = snapshot.producer_report in
  {pages = List.length pages; declarations = snapshot.indexed_declarations;
   dangling = dangling targets pages asset_paths;
   duplicate_ids = List.concat_map (fun ((_, repeated), _, _) -> repeated) rendered; pictures = picture_count pictures;
   undrawn = List.concat_map (fun (_, _, failures) -> failures) rendered;
   unresolved = produced.unresolved; misgraded = produced.misgraded;
   unattributed = produced.unattributed; tag_counts = produced.tag_counts;
   unknown_tags = produced.unknown_tags; invalid_tags = produced.invalid_tags}

let write ?jobs ?draw ?on_page ?(accept = fun _ -> true) ?sources ~root ~output snapshot =
  validate_assets snapshot;
  (* The sources are read once; afterwards only those whose files changed. *)
  let sources = Graded.Library_validation.snapshot_sources (Option.value sources ~default:[root]) in
  verify_fingerprints ~root sources snapshot;
  Graded_core.File.make_directory (Filename.dirname output);
  Site_directory.validate_output output;
  let stage = Site_directory.stage ~prefix:".graded-html-stage" output in
  Fun.protect ~finally:(fun () -> if Graded_host.File_tree.exists stage then Graded_host.File_tree.remove stage) (fun () ->
      let report = write_generation ?jobs ?draw ?on_page ~output:stage snapshot in
      if accept report then begin
        verify_fingerprints ~root (Graded.Library_validation.refresh sources) snapshot;
        Site_directory.publish ~stage ~output ()
      end;
      report)
