[@@@warning "+4"]

(** The notable results; see the interface. *)
open Graded

type entry = { result : Cmarkit.Inline.t; facts : Cmarkit.Inline.t; grade : string }

type area = { title : string; subject : string option; entries : entry list }

let plain inline = String.concat "\n" (List.map (String.concat "") (Cmarkit.Inline.to_plain_text ~break_on_soft:false inline))

let parse text =
  let doc = Cmarkit.Doc.of_string ~strict:false text in
  let blocks = match Cmarkit.Doc.block doc with
    | Cmarkit.Block.Blocks (blocks, _) -> blocks
    | block -> [block] in
  let cells row = List.map fst row in
  let subjects = Hashtbl.create 32 in
  let _, areas = List.fold_left (fun (title, areas) block ->
      match block with
      | Cmarkit.Block.Heading (heading, _) ->
          if Cmarkit.Block.Heading.level heading = 2 then Some (String.trim (plain (Cmarkit.Block.Heading.inline heading))), areas
          else if Cmarkit.Block.Heading.level heading < 2 then None, areas
          else title, areas
      | Cmarkit.Block.Paragraph (paragraph, _) ->
          (* A paragraph [Subject: Dir] names the directory of the area's
             subject. *)
          let text = String.trim (plain (Cmarkit.Block.Paragraph.inline paragraph)) in
          (match title, String.split_on_char ':' text with
           | Some title, ["Subject"; subject] -> Hashtbl.replace subjects title (String.trim subject)
           | _ -> ());
          title, areas
      | Cmarkit.Block.Ext_table (table, _) ->
          (match title, List.map (fun (row, _) -> fst row) (Cmarkit.Block.Table.rows table) with
           | Some title, `Header header :: rows
             when List.map (fun cell -> String.trim (plain cell)) (cells header) = ["Result"; "Fact"; "Grade"] ->
               let entries = List.filter_map (function
                   | `Data [(result, _); (facts, _); (grade, _)] -> Some {result; facts; grade = String.trim (plain grade)}
                   | _ -> None) rows in
               Some title, {title; subject = None; entries} :: areas
           | _ -> title, areas)
      | _ -> title, areas) (None, []) blocks in
  (* An area whose table is split keeps one section. *)
  List.fold_left (fun merged area -> match merged with
      | previous :: rest when previous.title = area.title -> {previous with entries = previous.entries @ area.entries} :: rest
      | _ -> area :: merged) [] (List.rev areas) |> List.rev
  |> List.map (fun area -> {area with subject = Hashtbl.find_opt subjects area.title})

let indexed index (entity : Documentation.entity) = Option.is_some (Entity_index.href index entity)

(* A name component, or a subject directory, that stays where it is named. *)
let local part = part <> "" && part <> "." && part <> ".." && not (String.contains part '/' || String.contains part '\\')

let filter ~include_name areas =
  let included entry =
    let keep = ref true in
    let inline _ () = function
      | Cmarkit.Inline.Code_span (span, _) ->
          if not (include_name (String.trim (Cmarkit.Inline.Code_span.code span))) then keep := false;
          Cmarkit.Folder.ret ()
      | _ -> Cmarkit.Folder.default in
    Cmarkit.Folder.fold_inline (Cmarkit.Folder.make ~inline ()) () entry.facts;
    !keep in
  List.filter_map (fun area ->
      match List.filter included area.entries with
      | [] -> None
      | entries -> Some {area with entries}) areas

let within ~roots ~theories areas =
  let loaded = Hashtbl.create (List.length theories) in
  List.iter (fun name -> Hashtbl.replace loaded name ()) theories;
  let theory_file parts =
    List.for_all local parts
    && List.exists (fun root -> Sys.file_exists (Filename.concat root (String.concat Filename.dir_sep parts ^ ".grd"))) roots in
  (* The longest prefix of a name that is a theory under a root. *)
  let rec owner = function
    | [] -> None
    | _ :: shorter as reversed ->
        let parts = List.rev reversed in
        if theory_file parts then Some (String.concat "." parts) else owner shorter in
  let owners = Hashtbl.create 256 in
  let include_name name =
    match Hashtbl.find_opt owners name with
    | Some included -> included
    | None ->
        let included = match owner (List.rev (String.split_on_char '.' name)) with
          | Some theory -> Hashtbl.mem loaded theory
          | None -> true in
        Hashtbl.add owners name included;
        included in
  filter ~include_name areas

let unknown_subjects ~roots areas =
  List.filter (fun area -> match area.subject with
      | Some subject ->
          not (local subject && List.exists (fun root ->
              let directory = Filename.concat root subject in
              Sys.file_exists directory && Sys.is_directory directory) roots)
      | None -> false) areas

type names = {
  index : Entity_index.t;
  by_basename : (string, Documentation.entity * Theory_name.t) Hashtbl.t;
}

let names index =
  let by_basename = Hashtbl.create 16384 in
  List.iter (fun ((entity : Documentation.entity), theory) ->
      Hashtbl.add by_basename (Ident.basename entity.name) (entity, theory)) (Entity_index.entities index);
  {index; by_basename}

let kinds = [Documentation.Fact; Theory; Locale; Constant; Type; Class]

(* A name as a reader writes it: canonical, or a declaring theory followed by
   the name within it, as [Geometry.Euclidean.Feuerbach.EuclideanPlane.feuerbach]
   names the fact [Geometry.Euclidean.Plane.EuclideanPlane.feuerbach] that the
   theory Feuerbach declares in a reopened locale. *)
let lookup names candidate =
  match List.find_map (fun kind ->
      Option.bind (Entity_index.entity kind candidate) (fun entity ->
          if indexed names.index entity then Some entity else None)) kinds with
  | Some entity -> Some entity
  | None ->
      let components = String.split_on_char '.' candidate in
      let count = List.length components in
      let basename = List.nth components (count - 1) in
      let declared = Hashtbl.find_all names.by_basename basename in
      List.find_map (fun split ->
          let theory = String.concat "." (List.filteri (fun index _ -> index < split) components) in
          let rest = "." ^ String.concat "." (List.filteri (fun index _ -> index >= split) components) in
          match List.filter (fun ((entity : Documentation.entity), declaring) ->
              List.mem entity.kind kinds && Theory_name.to_string declaring = theory
              && String.ends_with ~suffix:rest ("." ^ Ident.to_string entity.name)) declared with
          | [(entity, _)] -> Some entity
          | _ -> None) (List.init (count - 1) (fun split -> count - 1 - split))

let resolve_with names ~previous name =
  let prefixes = match previous with
    | None -> []
    | Some full ->
        let components = String.split_on_char '.' full in
        (* A theory's own name first, as [`twice`] after [`Fixture`] names
           a fact of that theory; then the longest proper prefix first. *)
        let theory = match Entity_index.entity Theory full with
          | Some entity when indexed names.index entity -> [full]
          | _ -> [] in
        theory @ List.init (List.length components - 1) (fun count ->
            String.concat "." (List.filteri (fun index _ -> index < List.length components - 1 - count) components)) in
  let candidates = name :: List.map (fun prefix -> prefix ^ "." ^ name) prefixes in
  List.find_map (fun candidate ->
      Option.map (fun entity -> entity, candidate) (lookup names candidate)) candidates

(* The names in an entry's fact cell, in order. *)
let codes entry =
  let inline _ found = function
    | Cmarkit.Inline.Code_span (span, _) -> Cmarkit.Folder.ret (String.trim (Cmarkit.Inline.Code_span.code span) :: found)
    | _ -> Cmarkit.Folder.default in
  List.rev (Cmarkit.Folder.fold_inline (Cmarkit.Folder.make ~inline ()) [] entry.facts)

let named index areas =
  let names = names index in
  List.concat_map (fun area -> List.concat_map (fun entry ->
      let previous = ref None in
      List.filter_map (fun name ->
          Option.map (fun ((entity : Documentation.entity), as_written) -> previous := Some as_written; entity)
            (resolve_with names ~previous:!previous name)) (codes entry)) area.entries) areas

(* A name resolves as written, or after a prefix of the name the last
   resolved one was written as ([resolve_with]); that was itself one of the
   entry's earlier candidates, so every candidate of each name, after the
   prefixes of every earlier candidate, covers what it can be written as. *)
let candidates areas =
  let prefixes full =
    let components = String.split_on_char '.' full in
    List.init (List.length components) (fun count ->
        String.concat "." (List.filteri (fun index _ -> index < List.length components - count) components)) in
  List.concat_map (fun area -> List.concat_map (fun entry ->
      List.fold_left (fun earlier name ->
          let written = name :: List.concat_map (fun candidate ->
              List.map (fun prefix -> prefix ^ "." ^ name) (prefixes candidate)) earlier in
          List.sort_uniq String.compare (written @ earlier)) [] (codes entry)) area.entries) areas
  |> List.sort_uniq String.compare

let anchor title = "results-" ^ String.map (fun character -> if character = ' ' then '-' else Char.lowercase_ascii character) title

type misgraded = { names : string list; stated : string list; proved : string list }

type report = { unresolved : string list; misgraded : misgraded list }

let render ~subjects index ~grades linker areas =
  let names = names index in
  let unresolved = ref [] in
  let misgraded = ref [] in
  let buffer = Html.buffer 65536 in
  let add = Html.add buffer in
  add (Html.markup "<div class=\"catalogue\">\n");
  List.iter (fun area ->
      add Html.(markup "<section class=\"notable\" id=\"" ++ attribute (anchor area.title) ++ markup "\">\n"
                ++ element "h3" (element "a" ~attributes:["href", "#" ^ fragment (anchor area.title)] (text area.title))
                ++ markup "\n");
      (* The way on to every theory of the area's subject, where the site
         has its page. *)
      Option.iter (fun subject ->
          if List.mem subject subjects then
            add Html.(element "p" ~attributes:["class", "subject"]
                        (text "Theories: " ++ element "a" ~attributes:["href", Subject_page.path subject] (text subject))
                      ++ markup "\n")) area.subject;
      add (Html.markup "<ul class=\"results\">\n");
      List.iter (fun entry ->
          let previous = ref None in
          let written = ref [] and resolved = ref [] and missing = ref false in
          let code name =
            let name = String.trim name in
            written := name :: !written;
            match resolve_with names ~previous:!previous name with
            | Some ((entity : Documentation.entity), as_written) ->
                let canonical = Ident.to_string entity.name in
                previous := Some as_written;
                resolved := entity :: !resolved;
                let shown = if entity.kind = Theory then canonical else Ident.basename entity.name in
                Some (Documentation_html.link linker entity (Html.element "code" (Html.text shown)))
            | None -> unresolved := name :: !unresolved; missing := true; None in
          let facts = Documentation_html.inline_html linker ~code entry.facts in
          (* The grades are the kernel's, each once, in the order the facts
             are named. The README's must be among them and as strong. *)
          let proved = List.fold_left (fun proved entity ->
              List.fold_left (fun proved grade ->
                  if List.exists (World.equal grade) proved then proved else proved @ [grade]) proved
                (grades entity)) [] (List.rev !resolved) in
          let stated = List.filter (( <> ) "") (List.map String.trim (String.split_on_char ',' entry.grade)) in
          let strongest = function [] -> None | first :: rest -> Some (List.fold_left World.join first rest) in
          let honest = match List.map World_name.of_name stated with
            | worlds when List.for_all Option.is_some worlds ->
                let worlds = List.map Option.get worlds in
                List.for_all (fun world -> List.exists (World.equal world) proved) worlds
                && Option.equal World.equal (strongest worlds) (strongest proved)
            | _ -> false in
          if not !missing && not honest then
            misgraded := {names = List.rev !written; stated; proved = List.map World_name.name proved} :: !misgraded;
          add Html.(element "li" (element "div" ~attributes:["class", "result"] (Documentation_html.inline_html linker entry.result)
                                  ++ element "div" ~attributes:["class", "facts"] (facts ++ concat (List.map Grades.badge proved)))
                    ++ markup "\n")) area.entries;
      add (Html.markup "</ul>\n</section>\n")) areas;
  add (Html.markup "</div>\n");
  Html.contents buffer, {unresolved = List.rev !unresolved; misgraded = List.rev !misgraded}

let outline areas =
  Html.concat (List.map (fun area ->
      Html.(element "li" ~attributes:["class", "level-3"]
              (element "a" ~attributes:["href", "#" ^ fragment (anchor area.title)] (text area.title))
            ++ markup "\n")) areas)
