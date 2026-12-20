[@@@warning "+4"]

(** Shared rendering and assets for documentation sites; see the interface. *)
open Graded

(* The channel is closed by hand: what [Out_channel.with_open_bin] holds back
   is flushed with errors ignored, and a full disk would lose a page's end. *)
let write_parts path parts =
  Graded_core.File.make_directory (Filename.dirname path);
  let channel = open_out_bin path in
  match List.iter (output_string channel) parts; close_out channel with
  | () -> ()
  | exception error -> close_out_noerr channel; raise error

let write_file path contents = write_parts path [contents]

let part_bytes = 16 * 1024 * 1024

let script_asset ~path ~before ?(continued = before) ~after items =
  if not (String.starts_with ~prefix:"assets/" path) then invalid_arg ("Site_content.script_asset: " ^ path);
  let rest = String.sub path 7 (String.length path - 7) in
  (* Items in order, a part ending before an item that would take it beyond
     the bound; an item larger than that is a part of its own. *)
  let groups, current, _ = List.fold_left (fun (groups, current, size) item ->
      let length = String.length item + 1 in
      if current <> [] && size + length > part_bytes then (List.rev current :: groups, [item], length)
      else (groups, item :: current, size + length)) ([], [], 0) items in
  let groups = List.rev (List.rev current :: groups) in
  let file before items = String.concat "" [before; "["; String.concat "," items; "]"; after] in
  let json text = Graded_wire.Json.encode (Graded_wire.Json.String text) in
  match groups with
  | [] -> [path, file before []]
  | first :: further ->
      let parts = List.mapi (fun index items ->
          "assets/parts/" ^ string_of_int (index + 2) ^ "/" ^ rest, file continued items) further in
      let register = if parts = [] then ""
        else "(window.gradedParts||=new Map()).set(" ^ json path ^ ",["
             ^ String.concat "," (List.map (fun (part, _) -> json part) parts) ^ "]);\n" in
      (path, file before first ^ register) :: parts

let prepare output =
  Graded_core.File.make_directory output;
  write_file (Filename.concat output Site_directory.marker) "A documentation site written by Graded; it is replaced whole.\n"

(* Whether [pattern] occurs in [text] at [index], without copying either. *)
let occurs_at text index pattern =
  let length = String.length pattern in
  index >= 0 && index + length <= String.length text
  && (let rec same offset = offset = length || (text.[index + offset] = pattern.[offset] && same (offset + 1)) in
      same 0)

let html_space = function ' ' | '\t' | '\n' | '\r' | '\012' -> true | _ -> false

(* Whether the bytes of [text] from [start] up to [stop] spell [name], in
   either case, as HTML reads the names of elements and attributes. *)
let names text start stop name =
  stop - start = String.length name
  && (let rec same offset = offset = String.length name
        || (Char.lowercase_ascii text.[start + offset] = Char.lowercase_ascii name.[offset] && same (offset + 1)) in
      same 0)

(* Where the end tag of the raw element [element] begins, at or after [from]. *)
let raw_end html element from =
  let length = String.length html and width = String.length element in
  let rec find from = match Text.find ~from html "</" with
    | None -> None
    | Some index ->
        let start = index + 2 and stop = index + 2 + width in
        if stop <= length && names html start stop element
           && (stop = length || html_space html.[stop] || html.[stop] = '/' || html.[stop] = '>')
        then Some index
        else find start in
  find from

(* The values of one attribute on the page's tags, as written, but for the
   page's [<base>], which is no link. One pass over the page, reading what a
   browser reads as a tag: text, comments and the raw content of a script or
   style can mention an attribute without having one, and a tag's own quoted
   values can hold anything. *)
let attribute_values name html =
  let length = String.length html in
  let past from found closing =
    Option.map (fun index -> index + String.length closing, found) (Text.find ~from html closing) in
  let rec text from found =
    match String.index_from_opt html from '<' with
    | None -> found
    | Some opening when opening + 1 >= length -> found
    | Some opening ->
        let next = opening + 1 in
        let skipped =
          if occurs_at html next "!--" then past (next + 3) found "-->"
          else if occurs_at html next "![CDATA[" then past (next + 8) found "]]>"
          else match html.[next] with
            | '!' | '?' | '/' -> Option.map (fun close -> close + 1, found) (String.index_from_opt html next '>')
            | 'a'..'z' | 'A'..'Z' -> tag next found
            | _ -> Some (next, found) in
        (match skipped with
         | Some (position, found) -> text position found
         | None -> found)
  (* A tag the text ends inside is no tag: it contributes nothing. *)
  and tag start found =
    let stop = ref start in
    while !stop < length && not (html_space html.[!stop] || html.[!stop] = '>' || html.[!stop] = '/') do incr stop done;
    let base = names html start !stop "base" in
    let raw = List.find_opt (names html start !stop) ["script"; "style"] in
    let rec attributes position kept =
      let position = ref position in
      while !position < length && (html_space html.[!position] || html.[!position] = '/') do incr position done;
      if !position >= length then None
      else if html.[!position] = '>' then begin
        let after = !position + 1 in
        (* An element an inlined drawing closes with [/>] has no content. *)
        match raw with
        | Some element when html.[!position - 1] <> '/' ->
            Some (Option.value ~default:length (raw_end html element after), kept)
        | _ -> Some (after, kept)
      end else begin
        let first = !position in
        (* A stray [=] begins a name, so that every pass makes progress. *)
        incr position;
        while !position < length
              && not (html_space html.[!position] || List.mem html.[!position] ['='; '>'; '/']) do incr position done;
        let last = !position in
        while !position < length && html_space html.[!position] do incr position done;
        if !position >= length || html.[!position] <> '=' then attributes !position kept
        else begin
          incr position;
          while !position < length && html_space html.[!position] do incr position done;
          if !position >= length then None
          else
            let value_range = match html.[!position] with
              | ('"' | '\'') as quote ->
                  Option.map (fun close -> !position + 1, close, close + 1)
                    (String.index_from_opt html (!position + 1) quote)
              | _ ->
                  let close = ref !position in
                  while !close < length && not (html_space html.[!close] || html.[!close] = '>') do incr close done;
                  Some (!position, !close, !close) in
            match value_range with
            | None -> None
            | Some (value_start, value_stop, next) ->
                attributes next
                  (if not base && names html first last name
                   then String.sub html value_start (value_stop - value_start) :: kept
                   else kept)
        end
      end in
    attributes !stop found in
  List.rev (text 0 [])

let percent_decode text =
  let buffer = Buffer.create (String.length text) in
  let length = String.length text in
  let rec go index =
    if index < length then
      match if text.[index] = '%' && index + 2 < length then int_of_string_opt ("0x" ^ String.sub text (index + 1) 2) else None with
      | Some code -> Buffer.add_char buffer (Char.chr code); go (index + 3)
      | None -> Buffer.add_char buffer text.[index]; go (index + 1) in
  go 0;
  Buffer.contents buffer

(* A link with a scheme, such as [https:], leaves the site. *)
let external_link href = match String.index_opt href ':', String.index_opt href '#' with
  | Some colon, Some hash -> colon < hash
  | Some _, None -> true
  | None, _ -> false

(* TikZ placeholders, as {!Documentation_html} writes them, replaced by the
   pictures [draw] makes of them, each drawn once. A picture [draw] fails on,
   or every picture where there is no [draw], is left as its source. *)
type drawing = Drawing of Condition.t | Drawn of (string, Tikz.failure) result

type pictures = {
  draw : (string -> (string, Tikz.failure) result) option;
  drawn : (string, drawing) Hashtbl.t;
  lock : Mutex.t;
}

let pictures ?draw () = {draw; drawn = Hashtbl.create 64; lock = Mutex.create ()}

let picture_count pictures = Hashtbl.length pictures.drawn

let placeholder = "<pre class=\"tikz\" data-alt=\""

type picture_occurrence = {
  key : string;
  tex : string;
  alt : string;
  ordinal : int;
}

type picture_bounds = {
  start : int;
  alt_start : int;
  alt_stop : int;
  body_start : int;
  body_stop : int;
}

(* Parse exactly the placeholder grammar drawing accepts. If the first
   placeholder opening in the remaining text is incomplete, drawing leaves
   that suffix untouched, so manifest extraction stops there too. *)
let find_picture html from =
  Option.bind (Text.find ~from html placeholder) (fun start ->
      let alt_start = start + String.length placeholder in
      Option.bind (String.index_from_opt html alt_start '"') (fun alt_stop ->
          Option.bind (String.index_from_opt html alt_stop '>') (fun tag_stop ->
              Option.map (fun body_stop ->
                  {start; alt_start; alt_stop; body_start = tag_stop + 1; body_stop})
                (Text.find ~from:(tag_stop + 1) html "</pre>"))))

let picture_occurrences html =
  let rec collect from ordinal found = match find_picture html from with
    | None -> List.rev found
    | Some bounds ->
        let tex = Html.unescape (String.sub html bounds.body_start (bounds.body_stop - bounds.body_start)) in
        let occurrence = {
          key = Digest.to_hex (Digest.string tex);
          tex;
          alt = String.sub html bounds.alt_start (bounds.alt_stop - bounds.alt_start);
          ordinal;
        } in
        collect (bounds.body_stop + String.length "</pre>") (ordinal + 1) (occurrence :: found) in
  collect 0 0 []

(* Draw one source once even when several pages reach it concurrently. The
   drawing itself stays outside the mutex, so unrelated pictures proceed in
   parallel; only another use of the same picture waits. *)
let rec draw_once pictures draw key source =
  Mutex.lock pictures.lock;
  match Hashtbl.find_opt pictures.drawn key with
  | Some (Drawn result) -> Mutex.unlock pictures.lock; result
  | Some (Drawing ready) ->
      Condition.wait ready pictures.lock;
      Mutex.unlock pictures.lock;
      draw_once pictures draw key source
  | None ->
      let ready = Condition.create () in
      Hashtbl.add pictures.drawn key (Drawing ready);
      Mutex.unlock pictures.lock;
      match draw source with
      | result ->
          Mutex.lock pictures.lock;
          Hashtbl.replace pictures.drawn key (Drawn result);
          Condition.broadcast ready;
          Mutex.unlock pictures.lock;
          result
      | exception error ->
          Mutex.lock pictures.lock;
          Hashtbl.remove pictures.drawn key;
          Condition.broadcast ready;
          Mutex.unlock pictures.lock;
          raise error

(* Each occurrence of a pattern replaced by its replacement, in one pass:
   where several patterns occur at one place, the first listed wins. The
   patterns are few and short, so the pass is linear in the text. *)
let replace_each replacements text =
  let buffer = Buffer.create (String.length text) in
  let rec copy from index =
    if index >= String.length text then Buffer.add_substring buffer text from (index - from)
    else match List.find_opt (fun (pattern, _) -> pattern <> "" && occurs_at text index pattern) replacements with
      | Some (pattern, replacement) ->
          Buffer.add_substring buffer text from (index - from);
          Buffer.add_string buffer replacement;
          let next = index + String.length pattern in
          copy next next
      | None -> copy from (index + 1) in
  copy 0 0;
  Buffer.contents buffer

(* A drawn picture as an element of the page: its XML prolog dropped, its
   ids made unique to it (several pictures share one page, and each names
   its glyphs from zero), its black made the page's ink and its white the
   page's card, so the dark theme draws it as it draws text.
   Cairo emits numeric RGB colours, including the tints and shades made by
   xcolor. Each hue of {!Tikz.palette}, and its blends with black or white,
   becomes the stylesheet's colour for that hue, so cached TikZ drawings
   follow the same theme as live figures. Other colours stay intact. *)
let theme_svg svg =
  let vector r g b = [|r; g; b|] in
  let ink = vector 0. 0. 0. and paper = vector 1. 1. 1. in
  let palette = ("currentColor", ink) :: List.map (fun (name, (r, g, b)) ->
      "var(--figure-" ^ name ^ ")", vector (float r /. 255.) (float g /. 255.) (float b /. 255.)) Tikz.palette in
  let channel text =
    let text = String.trim text in
    let percent = String.ends_with ~suffix:"%" text in
    let number = if percent then String.sub text 0 (String.length text - 1) else text in
    Option.map (fun value -> value /. (if percent then 100. else 255.)) (float_of_string_opt number) in
  let colour text = match List.map channel (String.split_on_char ',' text) with
    | [Some r; Some g; Some b] ->
        let value = vector r g b in
        List.find_map (fun (token, base) ->
            List.find_map (fun (background, ground) ->
                let numerator = ref 0. and denominator = ref 0. in
                for i = 0 to 2 do
                  let delta = base.(i) -. ground.(i) in
                  numerator := !numerator +. (value.(i) -. ground.(i)) *. delta;
                  denominator := !denominator +. delta *. delta
                done;
                if !denominator = 0. then None else
                let fraction = !numerator /. !denominator in
                if fraction < -.0.0002 || fraction > 1.0002
                   || not (Array.for_all Fun.id (Array.init 3 (fun i ->
                       abs_float (value.(i) -. (ground.(i) +. fraction *. (base.(i) -. ground.(i)))) < 0.0002)))
                then None
                else Some (if fraction < 0.0002 then background
                           else if fraction > 0.9998 then token
                           else Printf.sprintf "color-mix(in srgb, %s %.1f%%, %s)" token (100. *. fraction) background))
              ["var(--card)", paper; "currentColor", ink]) palette
    | _ -> None in
  let buffer = Buffer.create (String.length svg) in
  let rec copy from = match Text.find ~from svg "rgb(" with
    | None -> Buffer.add_substring buffer svg from (String.length svg - from)
    | Some first ->
        (match String.index_from_opt svg (first + 4) ')' with
         | None -> Buffer.add_substring buffer svg from (String.length svg - from)
         | Some last ->
             Buffer.add_substring buffer svg from (first - from);
             Buffer.add_string buffer (Option.value ~default:(String.sub svg first (last - first + 1))
                 (colour (String.sub svg (first + 4) (last - first - 4))));
             copy (last + 1)) in
  copy 0;
  Buffer.contents buffer

let inline_svg ~path ~kind ~key ~occurrence ~classes ~alt ~size svg =
  let path = Layout.url_path path in
  let svg = match Graded.Text.find svg "<svg" with
    | Some start -> String.sub svg start (String.length svg - start)
    | None -> svg in
  let prefix = "d" ^ kind ^ String.sub key 0 (min 8 (String.length key)) ^ "-" ^ string_of_int occurrence ^ "-" in
  let svg = theme_svg (replace_each ["id=\"", "id=\"" ^ prefix; "href=\"#", "href=\"" ^ path ^ "#" ^ prefix; "url(#", "url(" ^ path ^ "#" ^ prefix] svg) in
  (* Keep the authored explanation available independently of the caption,
     including when the interactive board replaces its hidden preview. *)
  let svg, description = match Text.find svg "<desc" with
    | None -> svg, ""
    | Some start ->
        (match String.index_from_opt svg start '>' with
         | None -> svg, ""
         | Some stop ->
             let tag = String.sub svg start (stop - start) in
             let id = Option.bind (Text.find tag " id=\"") (fun first ->
                 let first = first + 5 in
                 Option.map (fun last -> String.sub tag first (last - first)) (String.index_from_opt tag first '"')) in
             let id, svg = match id with
               | Some id -> id, svg
               | None ->
                   let rec unused n =
                     let id = prefix ^ "description" ^ (if n = 0 then "" else "-" ^ string_of_int n) in
                     if Text.find svg ("id=\"" ^ id ^ "\"") <> None then unused (n + 1) else id in
                   let id = unused 0 in
                   id, String.sub svg 0 stop ^ " id=\"" ^ id ^ "\"" ^ String.sub svg stop (String.length svg - stop) in
             svg, " aria-describedby=\"" ^ Html.to_string (Html.attribute id) ^ "\"") in
  (* The root's own width and height, in points, give way to the pixel size. *)
  let stop = match String.index_opt svg '>' with Some stop -> stop | None -> String.length svg in
  let header = String.sub svg 0 stop in
  let drop name header = match Graded.Text.find header (" " ^ name ^ "=\"") with
    | None -> header
    | Some start ->
        (match String.index_from_opt header (start + String.length name + 3) '"' with
         | Some finish -> String.sub header 0 start ^ String.sub header (finish + 1) (String.length header - finish - 1)
         | None -> header) in
  let header = drop "role" (drop "aria-label" (drop "aria-labelledby" (drop "aria-describedby"
      (drop "width" (drop "height" header))))) in
  let header = "<svg class=\"" ^ classes ^ "\" role=\"img\" aria-label=\"" ^ alt ^ "\"" ^ description ^ size
               ^ String.sub header 4 (String.length header - 4) in
  header ^ String.sub svg stop (String.length svg - stop)

let draw_pictures ?(path = "") pictures page =
  let html = Html.to_string page in
  let failures = ref [] in
  let buffer = Buffer.create (String.length html) in
  let occurrence = ref 0 in
  let rest from = Buffer.add_substring buffer html from (String.length html - from) in
  let rec copy from =
    (* A placeholder without its closing quote, tag or [</pre>] is left as written. *)
    match find_picture html from with
    | None -> rest from
    | Some {start; alt_start; alt_stop; body_start; body_stop} ->
        let source = Html.unescape (String.sub html body_start (body_stop - body_start)) in
        let key = Digest.to_hex (Digest.string source) in
        let result = match pictures.draw with
          | None -> None
          | Some draw -> Some (draw_once pictures draw key source) in
        Buffer.add_substring buffer html from (start - from);
        (match result with
         | Some (Ok svg) ->
             let classes, size = match Tikz.size svg with
               | Some (width, height) ->
                   (if height > 0. && width /. height >= 7. then "tikz wide" else "tikz"),
                   (* 9pt TikZ nodes become 18px and script-style labels
                      about 14px: readable beside the article's body text.
                      A picture wider than its column shrinks to fit, down
                      to two thirds of that size, and scrolls beyond it. *)
                   Printf.sprintf " width=\"%.0f\" height=\"%.0f\" style=\"min-width: %.0fpx\""
                     (1.5 *. width) (1.5 *. height) width
               | None -> "tikz", "" in
             let alt = String.sub html alt_start (alt_stop - alt_start) in
             Buffer.add_string buffer "<div class=\"diagram-viewport\">";
             Buffer.add_string buffer (inline_svg ~path ~kind:"t" ~key ~occurrence:!occurrence ~classes ~alt ~size svg);
             incr occurrence;
             Buffer.add_string buffer "</div>";
             (* The drawing is named by the caption's text, so its caption is
                not read a second time. *)
             let next = body_stop + 6 and caption = "<figcaption>" in
             if occurs_at html next caption then begin
               Buffer.add_string buffer "<figcaption aria-hidden=\"true\">";
               copy (next + String.length caption)
             end else copy next
         | Some (Error message) ->
             failures := (key, message) :: !failures;
             Buffer.add_string buffer "<pre class=\"tikz undrawn\"";
             copy (alt_start - 1 - String.length " data-alt=")
         | None -> Buffer.add_string buffer placeholder; copy alt_start) in
  copy 0;
  (* The page as it was, with drawings that TeX made in place of their
     placeholders. *)
  Html.trusted (Buffer.contents buffer), List.rev !failures

(* Preview SVGs are inlined so the same theme tokens govern the live figure
   and its static/print view. Namespacing makes repeated figures independent. *)
let inline_previews ?(path = "") assets body =
  let html = Html.to_string body in
  let page = path in
  let marker = "<img class=\"figure-preview\" src=\"" in
  let buffer = Buffer.create (String.length html) in
  let rec copy from occurrence =
    match Text.find ~from html marker with
    | None -> Buffer.add_substring buffer html from (String.length html - from)
    | Some first ->
        let start = first + String.length marker in
        let stop = String.index_from html start '"' in
        let finish = String.index_from html stop '>' in
        let path = Html.unescape (String.sub html start (stop - start)) in
        let tag = String.sub html first (finish - first + 1) in
        let alt = match attribute_values "alt" tag with first :: _ -> first | [] -> "A diagram" in
        Buffer.add_substring buffer html from (first - from);
        (match assets path with
         | None -> Buffer.add_string buffer tag
         | Some svg ->
             let key = Digest.to_hex (Digest.string (path ^ string_of_int occurrence)) in
             Buffer.add_string buffer (inline_svg ~path:page ~kind:"p" ~key ~occurrence ~classes:"figure-preview" ~alt ~size:"" svg));
        copy (finish + 1) (occurrence + 1) in
  copy 0 0;
  (* The page as it was, with the previews that the figures' authors drew in
     place of their images. *)
  Html.trusted (Buffer.contents buffer)
