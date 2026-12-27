[@@@warning "+4"]

(** The registry of tag sets; see the interface. *)
open Graded

type key_kind = Wikidata | Catalogue | Ordinal | Keyless

type set = { name : string; list : string; title : string; key_kind : key_kind; link : string }

type t = set list

let plain inline = String.trim (String.concat "\n" (List.map (String.concat "") (Cmarkit.Inline.to_plain_text ~break_on_soft:false inline)))

let key_kind_of_name = function
  | "wikidata" -> Some Wikidata
  | "catalogue" -> Some Catalogue
  | "ordinal" -> Some Ordinal
  | "none" -> Some Keyless
  | _ -> None

exception Malformed of { line : int; message : string }

(* The line, from 1, where a node of the README begins. *)
let line_of meta =
  let location = Cmarkit.Meta.textloc meta in
  if Cmarkit.Textloc.is_none location then 1 else fst (Cmarkit.Textloc.first_line location)

let malformed meta message = raise (Malformed {line = line_of meta; message})

let parse text =
  let doc = Cmarkit.Doc.of_string ~strict:false ~locs:true text in
  let blocks = match Cmarkit.Doc.block doc with
    | Cmarkit.Block.Blocks (blocks, _) -> blocks
    | block -> [block] in
  let _, sets = List.fold_left (fun (inside, sets) block ->
      match block with
      | Cmarkit.Block.Heading (heading, _) ->
          let level = Cmarkit.Block.Heading.level heading in
          if level = 2 then plain (Cmarkit.Block.Heading.inline heading) = "Tags", sets
          else if level < 2 then false, sets
          else inside, sets
      | Cmarkit.Block.Ext_table (table, meta) when inside ->
          (match List.map fst (Cmarkit.Block.Table.rows table) with
           | (`Header header, _) :: rows when List.map (fun (cell, _) -> plain cell) header = ["Tag"; "List"; "Title"; "Key"; "Link"] ->
               let rows = List.filter_map (function
                   | `Data [(name, _); (list, _); (title, _); (kind, _); (link, _)], meta ->
                       let name = plain name and kind = plain kind in
                       let link = plain link in
                       let web = String.starts_with ~prefix:"https://" link || String.starts_with ~prefix:"http://" link in
                       (match key_kind_of_name kind with
                        | Some key_kind ->
                            let internal = link = "-" && key_kind = Keyless in
                            if not (web || internal) then
                              malformed meta (Printf.sprintf "the Tags table links %s to %s, which is no http or https address" name link);
                            Some {name; list = plain list; title = plain title; key_kind; link = if internal then "" else link}
                        | None -> malformed meta (Printf.sprintf
                            "the Tags table gives %s the key kind %s, which is not wikidata, catalogue, ordinal or none" name kind))
                   | `Data cells, meta -> malformed meta (Printf.sprintf
                       "a row of the Tags table has %d cells, not the five of Tag, List, Title, Key and Link" (List.length cells))
                   | (`Header _ | `Sep _), _ -> None) rows in
               inside, sets @ rows
           | _ -> malformed meta "a table under the Tags heading must have the header Tag | List | Title | Key | Link")
      | _ -> inside, sets) (false, []) blocks in
  sets

let find registry name = List.find_opt (fun set -> set.name = name) registry

type problem = Unknown_set | Bad_key of string

let digits text = text <> "" && String.for_all (fun character -> character >= '0' && character <= '9') text

let catalogue_key key =
  let length = String.length key in
  let rec after_digits index =
    if index < length && key.[index] >= '0' && key.[index] <= '9'
    then after_digits (index + 1) else index in
  let suffix = if length > 1 && key.[0] = 'Q' then after_digits 1 else 0 in
  suffix > 1 && String.for_all (fun character -> character >= 'A' && character <= 'Z')
    (String.sub key suffix (length - suffix))

let key_error kind key = match kind with
  | Wikidata ->
      if String.length key > 1 && key.[0] = 'Q' && digits (String.sub key 1 (String.length key - 1)) then None
      else Some (Printf.sprintf "%s is not a Wikidata identifier, which is Q and digits" key)
  | Catalogue ->
      if catalogue_key key then None
      else Some (Printf.sprintf
          "%s is not a catalogue key, which is a Wikidata identifier and an optional uppercase-letter suffix" key)
  | Ordinal ->
      if digits key then None else Some (Printf.sprintf "%s is not an ordinal, which is digits" key)
  | Keyless -> Some (Printf.sprintf "the set takes no key, but the tag gives %s" key)

let check registry (tag : Documentation.tag) =
  match find registry tag.set with
  | None -> Some Unknown_set
  | Some set ->
      Option.bind tag.key (fun key -> Option.map (fun reason -> Bad_key reason) (key_error set.key_kind key))

(* The 1000+ table reuses the first row's id for these three entries.
   Select the second title by text, retaining the shared id as a fallback
   for browsers without text fragments. Keep the full key in the index. *)
let catalogue_anchor = function
  | "Q180345X" -> "Q180345:~:text=Integral%20root%20theorem"
  | "Q245098X" -> "Q245098:~:text=Bolzano%27s%20theorem"
  | "Q1067156X" -> "Q1067156:~:text=Bounded%20convergence%20theorem"
  | key -> key

let entry_href set ~key = match set.key_kind with
  | Catalogue -> set.link ^ "?length=-1#" ^ catalogue_anchor key
  | Wikidata -> set.link ^ "?length=-1#" ^ key
  | Ordinal | Keyless -> set.link

let page set = "tags/" ^ set.name ^ ".html"

let badge_html registry (tag : Documentation.tag) =
  match find registry tag.set with
  | None -> Html.element "span" ~attributes:["class", "tag unknown"] (Html.text ("#" ^ Documentation.tag_to_string tag))
  | Some set ->
      let name = Html.element "a" ~attributes:["class", "set"; "href", page set; "title", "Everything tagged from " ^ set.title]
          (Html.text set.list) in
      let key = match tag.key with
        | None -> Html.empty
        | Some key ->
            Html.element "a" ~attributes:["class", "key"; "href", entry_href set ~key; "title", key ^ " in " ^ set.title;
                                          "rel", "noopener"] (Html.text key) in
      Html.(element "span" ~attributes:["class", "tag"] (name ++ key))

let badges registry = function
  | [] -> Html.empty
  | tags -> Html.element "span" ~attributes:["class", "tags"] (Html.concat (List.map (badge_html registry) tags))
