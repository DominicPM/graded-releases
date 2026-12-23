[@@@warning "+4"]

(** Standalone Markdown books; see the interface. *)
open Graded
module J = Graded_wire.Json

type anchor_style = Graded | Github
type repository = { root : string; files : string; directories : string; anchors : anchor_style }
type report = { pages : int; pictures : int }
type chapter = { title : string; file : string; path : string; children : chapter list }
type page = { chapter : chapter; block : Documentation.block; documentation : Documentation.t; parents : chapter list; absolute : string }

let limit = 8 * 1024 * 1024
let fail path message = Publication_error.fail (path ^ ": " ^ message)
let read ~maximum path =
  let approved = Unix.lstat path in
  if approved.st_kind <> Unix.S_REG || Unix.realpath path <> path then fail path "expected an unchanged regular source file";
  let descriptor = Unix.openfile path [Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC] 0 in
  let channel = Unix.in_channel_of_descr descriptor in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
      let stat = Unix.fstat descriptor in
      if stat.st_kind <> Unix.S_REG || stat.st_dev <> approved.st_dev || stat.st_ino <> approved.st_ino then
        fail path "file changed while opening";
      if stat.st_size > maximum then fail path "document exceeds its byte allowance";
      let text = try really_input_string channel stat.st_size with End_of_file -> fail path "file changed while reading" in
      (try ignore (input_char channel); fail path "file changed while reading" with End_of_file -> ());
      let current = Unix.lstat path in
      if current.st_kind <> Unix.S_REG || current.st_dev <> stat.st_dev || current.st_ino <> stat.st_ino
         || current.st_size <> stat.st_size || current.st_mtime <> stat.st_mtime || current.st_ctime <> stat.st_ctime
         || Unix.realpath path <> path then fail path "file changed while reading";
      text)

let within root path = path = root || String.starts_with ~prefix:(if root = "/" then root else root ^ "/") path

let confined root path =
  let resolved = Unix.realpath path in
  if not (within root resolved) then fail path "path escapes its source root";
  resolved

let encode_path path = String.concat "/" (List.map Html.fragment (String.split_on_char '/' path))
let url base path = String.trim base |> fun base ->
  let base = if String.ends_with ~suffix:"/" base then String.sub base 0 (String.length base - 1) else base in
  base ^ "/" ^ encode_path path

let safe_relative path =
  path <> "" && Filename.is_relative path && not (String.contains path '\\')
  && not (String.contains path '\000')
  && List.for_all (fun part -> part <> "" && part <> "." && part <> "..") (String.split_on_char '/' path)

let output_path file =
  if Filename.basename file = "README.md" then
    let directory = Filename.dirname file in if directory = "." then "index.html" else directory ^ "/index.html"
  else String.sub file 0 (String.length file - 3) ^ ".html"

let fields allowed value =
  let fields = J.as_object value in
  List.iter (fun (name, _) -> if not (List.mem name allowed) then invalid_arg ("unknown book field " ^ name)) fields;
  fields

let manifest root =
  let path = Filename.concat root "book.json" in
  let json = J.parse ~max_bytes:(1024 * 1024) ~max_nodes:16384 (read ~maximum:(1024 * 1024) (confined root path)) in
  ignore (fields ["title"; "chapters"] json);
  let title = J.field "title" J.as_string json in
  if String.trim title = "" then fail path "the book title must be nonempty";
  let seen = Hashtbl.create 32 and outputs = Hashtbl.create 32 and count = ref 0 in
  let rec chapter depth value =
    if depth > 16 then fail path "chapter nesting exceeds 16 levels";
    incr count; if !count > 1024 then fail path "a book permits at most 1024 chapters";
    ignore (fields ["title"; "file"; "children"] value);
    let title = J.field "title" J.as_string value and file = J.field "file" J.as_string value in
    if String.trim title = "" then fail path "chapter titles must be nonempty";
    if not (safe_relative file && Filename.check_suffix file ".md") then fail path ("invalid Markdown chapter path " ^ file);
    let path = output_path file in
    if Hashtbl.mem seen file || Hashtbl.mem outputs path then fail file "duplicate chapter or output path";
    if String.starts_with ~prefix:"assets/" path || String.starts_with ~prefix:(Site_directory.marker ^ "/") path then fail file "chapter collides with site assets";
    Hashtbl.add seen file (); Hashtbl.add outputs path ();
    let children = match J.member_opt "children" value with
      | None -> [] | Some children -> List.map (chapter (depth + 1)) (J.as_array children) in
    {title; file; path; children} in
  let chapters = List.map (chapter 0) (J.field "chapters" J.as_array json) in
  Hashtbl.iter (fun path () ->
      let rec check directory =
        if directory <> "." then (
          if Hashtbl.mem outputs directory then fail path ("output directory collides with chapter " ^ directory);
          check (Filename.dirname directory)) in
      check (Filename.dirname path)) outputs;
  if chapters = [] || (List.hd chapters).path <> "index.html" then fail path "the first chapter must be README.md";
  title, chapters

let anchors style text =
  let doc = Cmarkit.Doc.of_string ~strict:false text in
  let seen = Hashtbl.create 16 in
  Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block:(fun _ found -> function
      | Cmarkit.Block.Heading (heading, _) ->
          let words = Cmarkit.Inline.to_plain_text ~break_on_soft:false (Cmarkit.Block.Heading.inline heading) in
          let title = String.concat "\n" (List.map (String.concat "") words) in
          let base = match style with Graded -> Documentation_html.slug title
            | Github -> Cmarkit.Inline.id (Cmarkit.Block.Heading.inline heading) in
          let rec fresh n =
            let id = if n = 1 then base else base ^ "-" ^ string_of_int (if style = Github then n - 1 else n) in
            if Hashtbl.mem seen id then fresh (n + 1) else (Hashtbl.add seen id (); id) in
          `Fold (fresh 1 :: found)
      | _ -> `Default) ()) [] doc

let write ?draw ?asset_root ?repository ?publication_output ?(cancelled = fun () -> false) ~root ~output () =
  let poll () =
    if cancelled () then raise Control_exception.Cancelled;
    Option.iter (fun exhaustion ->
        Control_exception.exceeded ~cause:Control_exception.Memory
          ("book rendering reached the memory budget: " ^ Runtime_memory.describe_exhaustion exhaustion))
      (Runtime_memory.exhaustion ()) in
  let root = Unix.realpath root in
  let repository = Option.map (fun repository ->
      List.iter (fun base ->
          if not (String.starts_with ~prefix:"https://" base || String.starts_with ~prefix:"http://" base) then
            invalid_arg "repository web bases must be HTTP(S) URLs") [repository.files; repository.directories];
      {repository with root = Unix.realpath repository.root}) repository in
  let rec physical path = try Unix.realpath path with
    | Unix.Unix_error (Unix.ENOENT, _, _) -> Filename.concat (physical (Filename.dirname path)) (Filename.basename path) in
  if output = "" then invalid_arg "book output must be nonempty";
  let outputs = List.map physical (output :: Option.to_list publication_output) in
  let protects path = List.iter (fun physical_output ->
      if within physical_output path then
        fail output ("publication would replace an input source: " ^ path)) outputs in
  List.iter protects (root :: Option.to_list (Option.map (fun repository -> repository.root) repository)
      @ Option.to_list (Option.map Unix.realpath asset_root));
  let title, chapters = try manifest root with
    | J.Error {offset; message} -> fail (Filename.concat root "book.json") (Printf.sprintf "JSON at byte %d: %s" offset message)
    | J.Schema {path; message} -> fail (Filename.concat root "book.json") (J.schema_message path message)
    | Invalid_argument message -> fail (Filename.concat root "book.json") message in
  let total = ref 0 in
  let rec capture parents chapters = List.concat_map (fun chapter ->
      poll ();
      let absolute = confined root (Filename.concat root chapter.file) in
      protects absolute;
      let text = read ~maximum:limit absolute in
      total := !total + String.length text;
      if !total > 64 * 1024 * 1024 then fail root "the book exceeds its 64 MiB source allowance";
      let source = Source.make ~uri:((Graded_editor.Workspace.uri_of_path absolute)) ~version:0 text in
      let block = Documentation.markdown source in
      let documentation, warnings = Documentation.analyse block ~resolve:(fun _ _ -> []) in
      let errors = Documentation.diagram_errors block @ warnings in
      List.iter (fun diagnostic -> fail absolute (Diagnostic.to_string diagnostic)) errors;
      {chapter; block; documentation; parents; absolute} :: capture (parents @ [chapter]) chapter.children) chapters in
  let pages = capture [] chapters in
  let by_source = Hashtbl.create (List.length pages) in
  List.iter (fun page -> Hashtbl.add by_source page.absolute page.chapter.path) pages;
  let linker : Documentation_html.linker = {href = (fun _ -> None); referenced = ignore; popups = false; deferred = false} in
  let aliases = Hashtbl.create (List.length pages) in
  let fresh ?(github = false) used base =
    let rec loop n = let id = if n = 1 then base else base ^ "-" ^ string_of_int (if github then n - 1 else n) in
      if Hashtbl.mem used id then loop (n + 1) else (Hashtbl.add used id (); id) in
    loop 1 in
  List.iter (fun page ->
      let source_ids = Hashtbl.create 16 and output_ids = Hashtbl.create 16 in
      List.iter (fun id -> Hashtbl.add output_ids id ()) Layout.reserved_ids;
      let ids = Hashtbl.create 16 in
      Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block:(fun _ () -> function
          | Cmarkit.Block.Heading (heading, _) ->
              let title = Documentation_html.plain (Documentation_html.inline_html linker (Cmarkit.Block.Heading.inline heading)) in
              let base = Documentation_html.slug title in
              Hashtbl.add ids (fresh ~github:true source_ids (Cmarkit.Inline.id (Cmarkit.Block.Heading.inline heading))) (fresh output_ids base);
              `Fold ()
          | _ -> `Default) ()) () (Documentation.parse page.documentation);
      Hashtbl.add aliases page.chapter.path ids) pages;
  let chapter_fragment path fragment =
    if fragment = "" then "" else
    let id = Site_content.percent_decode (String.sub fragment 1 (String.length fragment - 1)) in
    let id = match Hashtbl.find_opt (Hashtbl.find aliases path) id with
      | Some id -> id | None -> fail path ("unknown Markdown heading fragment " ^ id) in
    "#" ^ Html.fragment id in
  let images = Hashtbl.create 16 and image_bytes = ref 0 and image_paths = Hashtbl.create 16 in
  let source_anchors = Hashtbl.create 16 and source_bytes = ref 0 in
  let destination page ~image written =
    poll ();
    if written = "" then encode_path page.chapter.path else
    if Cmarkit.Inline.Link.is_unsafe written then fail page.chapter.file ("unsafe link " ^ written)
    else if Site_content.external_link written || String.starts_with ~prefix:"//" written then written
    else
      let target, fragment = match String.index_opt written '#' with
        | None -> written, "" | Some hash -> String.sub written 0 hash, String.sub written hash (String.length written - hash) in
      if String.contains target '?' then fail page.chapter.file ("local links do not take query strings: " ^ written);
      let target = Site_content.percent_decode target in
      let source = Filename.concat root page.chapter.file in
      let target = if target = "" then source else Filename.concat (Filename.dirname source) target in
      let target = Unix.realpath target in
      protects target;
      let local = match Hashtbl.find_opt by_source target with
        | Some path -> Some path
        | None when (Unix.stat target).st_kind = Unix.S_DIR ->
            (try Hashtbl.find_opt by_source (Unix.realpath (Filename.concat target "README.md")) with Unix.Unix_error (Unix.ENOENT, _, _) -> None)
        | None -> None in
      match local with
      | Some path when not image -> encode_path path ^ chapter_fragment path fragment
      | _ when image ->
          let asset_root = match repository with Some repository -> repository.root | None -> root in
          ignore (confined asset_root target);
          let extension = String.lowercase_ascii (Filename.extension target) in
          if not (List.mem extension [".svg"; ".png"; ".jpg"; ".jpeg"; ".gif"; ".webp"; ".avif"]) then fail target "unsupported image format";
          let name = match Hashtbl.find_opt image_paths target with
            | Some name -> name
            | None ->
                let bytes = read ~maximum:(16 * 1024 * 1024) target in
                let name = "assets/book/" ^ Digest.BLAKE256.to_hex (Digest.BLAKE256.string bytes) ^ extension in
                if not (Hashtbl.mem images name) then (
                  image_bytes := !image_bytes + String.length bytes;
                  if !image_bytes > 64 * 1024 * 1024 then fail root "image assets exceed 64 MiB";
                  Hashtbl.add images name bytes);
                Hashtbl.add image_paths target name;
                name in
          name ^ fragment
      | _ ->
          let repository = match repository with Some repository -> repository
            | None -> fail source ("source link needs --repository-root and --repository-url: " ^ written) in
          ignore (confined repository.root target);
          if fragment <> "" && Filename.check_suffix target ".md" then (
            let id = Site_content.percent_decode (String.sub fragment 1 (String.length fragment - 1)) in
            let known = match Hashtbl.find_opt source_anchors target with
              | Some known -> known
              | None ->
                  let text = read ~maximum:limit target in
                  source_bytes := !source_bytes + String.length text;
                  if !source_bytes > 64 * 1024 * 1024 || Hashtbl.length source_anchors >= 1024 then
                    fail root "linked Markdown sources exceed their 64 MiB/1024-file allowance";
                  let known = anchors repository.anchors text in
                  Hashtbl.add source_anchors target known; known in
            if not (List.mem id known) then fail source ("unknown source Markdown fragment " ^ written));
          let prefix = if repository.root = "/" then 1 else String.length repository.root + 1 in
          let relative = if target = repository.root then "" else String.sub target prefix (String.length target - prefix) in
          url (if (Unix.stat target).st_kind = Unix.S_DIR then repository.directories else repository.files) relative ^ fragment in
  let assets = Figure_assets.collect_blocks ?asset_root (List.map (fun page -> page.block) pages) in
  let asset_root = Option.value ~default:root asset_root |> Unix.realpath in
  List.iter (fun (path, _) -> protects (confined asset_root (Filename.concat asset_root path))) assets;
  let pictures = Site_content.pictures ?draw () in
  let rec navigation current chapters = Html.element "ul" (Html.concat (List.map (fun chapter ->
      poll ();
      let marked = if current = chapter.path then ["aria-current", "page"] else [] in
      Html.(element "li" (element "a" ~attributes:(("href", encode_path chapter.path) :: marked) (text chapter.title)
                          ++ (if chapter.children = [] then empty else navigation current chapter.children)))) chapters)) in
  let rendered_bytes = ref 0 in
  let rendered = List.mapi (fun index page ->
      poll ();
      let path = page.chapter.path and headings = ref [] and used = Hashtbl.create 16 in
      List.iter (fun id -> Hashtbl.add used id ()) Layout.reserved_ids;
      let heading level title =
        let base = Documentation_html.slug title in
        let rec fresh n = let id = if n = 1 then base else base ^ "-" ^ string_of_int n in
          if Hashtbl.mem used id then fresh (n + 1) else (Hashtbl.add used id (); id) in
        let id = fresh 1 in headings := (level, title, id) :: !headings; min 6 level, id in
      let content = Documentation_html.render ~heading ~anchor:(Layout.self ~path)
          ~link:(destination page) linker (Documentation.parse page.documentation) in
      let content, failures = Site_content.draw_pictures ~path pictures (Site_content.inline_previews ~path (fun name -> List.assoc_opt name assets) content) in
      List.iter (fun (_, (failure : Tikz.failure)) -> fail page.chapter.file failure.message) failures;
      let outline = Html.element "ol" (Html.concat (List.map (fun (level, title, id) ->
          Html.(element "li" ~attributes:["class", "level-" ^ string_of_int level]
                  (element "a" ~attributes:["href", Layout.self ~path id] (text title)))) (List.rev !headings))) in
      let trail = List.map (fun chapter -> Html.element "a" ~attributes:["href", encode_path chapter.path] (Html.text chapter.title))
          page.parents
                  @ [Html.element "span" ~attributes:["aria-current", "page"] (Html.text page.chapter.title)] in
      let nearby class_ label index =
        if index < 0 || index >= List.length pages then Html.empty else
        let chapter = (List.nth pages index).chapter in
        Html.element "a" ~attributes:["class", class_; "href", encode_path chapter.path;
                                      "rel", if class_ = "next" then "next" else "prev"]
          (Html.text (label ^ ": " ^ chapter.title)) in
      let pagination = Html.element "nav" ~attributes:["class", "book-pagination"; "aria-label", "Chapter sequence"]
          Html.(nearby "previous" "Previous" (index - 1) ++ nearby "next" "Next" (index + 1)) in
      let html = Html.to_string
          (Layout.page ~book:{title; navigation = navigation path chapters} ~path ~title:(if path = "index.html" then title else page.chapter.title) ~outline ~trail
             (Html.element "article" ~attributes:["class", "book-chapter"]
                Html.(element "div" ~attributes:["class", "doc"] content ++ pagination))) in
      if String.length html > 16 * 1024 * 1024 then fail path "rendered page exceeds 16 MiB";
      rendered_bytes := !rendered_bytes + String.length html;
      if !rendered_bytes > 128 * 1024 * 1024 then fail root "rendered pages exceed 128 MiB";
      path, html) pages in
  let all_assets = Site_assets.files @ assets @ (Hashtbl.to_seq images |> List.of_seq) in
  let defined = Hashtbl.create 128 in
  List.iter (fun (path, html) ->
      Hashtbl.replace defined path ();
      List.iter (fun id ->
          let key = path ^ "#" ^ Html.unescape id in
          if Hashtbl.mem defined key then fail path ("duplicate generated anchor " ^ id);
          Hashtbl.add defined key ()) (Site_content.attribute_values "id" html)) rendered;
  List.iter (fun (path, _) -> Hashtbl.replace defined path ()) all_assets;
  List.iter (fun (path, html) -> List.iter (fun written ->
      let href = Html.unescape written in
      if not (Site_content.external_link href || String.starts_with ~prefix:"//" href) then (
        let target, fragment = match String.index_opt href '#' with
          | None -> href, "" | Some hash -> String.sub href 0 hash, "#" ^ Site_content.percent_decode (String.sub href (hash + 1) (String.length href - hash - 1)) in
        let target = if target = "" then (if String.contains path '/' then "index.html" else path) else Site_content.percent_decode target in
        if not (Hashtbl.mem defined (target ^ fragment)) then fail path ("link names no output page or anchor: " ^ href)))
      (Site_content.attribute_values "href" html @ Site_content.attribute_values "src" html)) rendered;
  Graded_core.File.make_directory (Filename.dirname output);
  Site_directory.validate_output output;
  let stage = Site_directory.stage ~prefix:".graded-book-stage" output in
  Fun.protect ~finally:(fun () -> if Graded_host.File_tree.exists stage then Graded_host.File_tree.remove stage) (fun () ->
      Site_content.prepare stage;
      List.iter (fun (path, bytes) -> poll (); Site_content.write_file (Filename.concat stage path) bytes) (rendered @ all_assets);
      Site_directory.publish ~stage ~output ());
  {pages = List.length pages; pictures = Site_content.picture_count pictures}
