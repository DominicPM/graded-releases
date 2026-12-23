[@@@warning "+4"]

(** The data the site's search reads; see the interface. *)
open Graded

(* Search retains complete statements; only browser result snippets are cut. *)
let squeeze text =
  let words = String.split_on_char ' ' (String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) text) in
  let text = String.concat " " (List.filter (( <> ) "") words) in
  text

(* A signature without the keyword and name it begins with, such as
   [theorem Data.List.Basic.append_nil: ], which the search result shows already. *)
let statement (entity : Documentation.entity) text =
  let text = String.trim text in
  let name = Ident.basename entity.name in
  let rec colon from = match String.index_from_opt text from ':' with
    | Some index when index + 1 < String.length text && String.contains " \n\t" text.[index + 1] -> Some index
    | Some index -> colon (index + 1)
    | None -> None in
  match colon 0 with
  | Some index when index >= String.length name && String.sub text (index - String.length name) (String.length name) = name ->
      String.trim (String.sub text (index + 1) (String.length text - index - 1))
  | _ -> text

(* The characters a browser's lowercasing gives: each character's full
   lower case, and a capital sigma that ends a word the final sigma, as
   JavaScript's [toLowerCase] gives them. *)
let lowercase characters =
  let cased step from =
    let rec look position =
      position >= 0 && position < Array.length characters
      && (let character = characters.(position) in
          if Uucp.Case.is_case_ignorable character then look (position + step) else Uucp.Case.is_cased character) in
    look (from + step) in
  let sigma = Uchar.of_int 0x03A3 and final = Uchar.of_int 0x03C2 in
  List.concat (List.mapi (fun position character ->
      if Uchar.equal character sigma && cased (-1) position && not (cased 1 position) then [final]
      else match Uucp.Case.Map.to_lower character with `Self -> [character] | `Uchars lower -> lower)
      (Array.to_list characters))

(* The white space of a JavaScript pattern's [\s]. *)
let space character = match Uchar.to_int character with
  | 0x09 | 0x0A | 0x0B | 0x0C | 0x0D | 0x20 | 0xA0 | 0x1680 | 0x2028 | 0x2029 | 0x202F | 0x205F | 0x3000 | 0xFEFF -> true
  | code -> code >= 0x2000 && code <= 0x200A

(* A letter, a number, an underscore or a prime, as [[\p{L}\p{N}_']]. *)
let wordy character = match Uucp.Gc.general_category character with
  | `Lu | `Ll | `Lt | `Lm | `Lo | `Nd | `Nl | `No -> true
  | _ -> Uchar.equal character (Uchar.of_char '_') || Uchar.equal character (Uchar.of_char '\'')

let characters text =
  let rec decode offset characters =
    if offset >= String.length text then List.rev characters
    else
      let decoded = String.get_utf_8_uchar text offset in
      decode (offset + Uchar.utf_decode_length decoded) (Uchar.utf_decode_uchar decoded :: characters) in
  decode 0 []

let utf_8 characters =
  let buffer = Buffer.create 16 in
  List.iter (Buffer.add_utf_8_uchar buffer) characters;
  Buffer.contents buffer

let tokens text =
  let tokens = ref [] and word = ref [] in
  let close () = if !word <> [] then (tokens := utf_8 (List.rev !word) :: !tokens; word := []) in
  List.iter (fun character ->
      if wordy character then word := character :: !word
      else begin
        close ();
        if not (space character) then tokens := utf_8 [character] :: !tokens
      end) (lowercase (Array.of_list (characters text)));
  close ();
  List.rev !tokens

let first token = utf_8 [List.hd (characters token)]

(* The key of the shard of terms that holds a token: its first two
   characters, or its only one. *)
let key token = match characters token with
  | one :: two :: _ -> utf_8 [one; two]
  | _ -> token

(* The entries a shard of text holds: few enough that the snippets of a
   page of results load little more than they show. *)
let entries_per_text = 32

let hex text =
  String.concat "" (List.map (fun byte -> Printf.sprintf "%02x" (Char.code byte)) (List.of_seq (String.to_seq text)))

let term_path key = "assets/search/terms/" ^ hex key ^ ".js"

let text_path shard = Printf.sprintf "assets/search/text/%d.js" shard

(* Entries in increasing order, each by its distance from the last, the
   first from -1, and a run of n entries that follow the last as -n. *)
let postings entries =
  let open Graded_wire.Json in
  let rec run entry count = function
    | next :: rest when next = entry + count -> run entry (count + 1) rest
    | rest -> count, rest in
  let rec encode last = function
    | [] -> []
    | entry :: rest when entry = last + 1 ->
        let count, rest = run entry 1 rest in
        integer (if count = 1 then 1 else - count) :: encode (entry + count - 1) rest
    | entry :: rest -> integer (entry - last) :: encode entry rest in
  Array (encode (-1) entries)

(* Postings are noted in memory, a buffer for each shard, and appended to
   the shards' spool files whenever together they reach [spool_bytes]: a
   file is opened once for each flush that has something for it, however
   the terms of consecutive entries alternate between shards. *)
type spool = {
  root : string;
  pending : (string, Buffer.t) Hashtbl.t;
  mutable bytes : int;
}

let spool_bytes = 16 * 1024 * 1024

let index_path = "assets/search-index.js"

let entries_path = "assets/search/entries.js"

(* The most bytes of the index's words, theories and shard keys, which grow
   with the vocabulary of the library and not with its entries. *)
let index_bytes = 16 * 1024 * 1024

let flush_spool spool =
  Hashtbl.iter (fun shard buffer ->
      Out_channel.with_open_gen [Open_binary; Open_wronly; Open_creat; Open_append] 0o600
        (Filename.concat spool.root (hex shard ^ ".bin")) (fun channel -> Buffer.output_buffer channel buffer))
    spool.pending;
  Hashtbl.reset spool.pending;
  spool.bytes <- 0

let spool_note spool shard term which entry =
  let buffer = match Hashtbl.find_opt spool.pending shard with
    | Some buffer -> buffer
    | None -> let buffer = Buffer.create 256 in Hashtbl.add spool.pending shard buffer; buffer in
  let before = Buffer.length buffer in
  Buffer.add_int32_be buffer (Int32.of_int (String.length term));
  Buffer.add_string buffer term;
  Buffer.add_uint8 buffer which;
  Buffer.add_int32_be buffer (Int32.of_int entry);
  spool.bytes <- spool.bytes + Buffer.length buffer - before;
  if spool.bytes >= spool_bytes then flush_spool spool

let read_spool path =
  let terms = Hashtbl.create 256 in
  In_channel.with_open_bin path (fun channel ->
      let rec read () = match input_binary_int channel with
        | length ->
            let term = really_input_string channel length in
            let which = input_byte channel and entry = input_binary_int channel in
            let postings = match Hashtbl.find_opt terms term with
              | Some postings -> postings
              | None -> let postings = [|[]; []|] in Hashtbl.add terms term postings; postings in
            (match postings.(which) with
             | previous :: _ when previous = entry -> ()
             | previous -> postings.(which) <- entry :: previous);
            read ()
        | exception End_of_file -> () in
      read ());
  terms

let entries cards theory (checked : Theory_document.Presentation.t) =
  let index = Entity_card.index cards and tags = Entity_card.tags cards in
  let quiet : Documentation_html.linker = {href = (fun _ -> None); referenced = ignore; popups = false; deferred = false} in
  let text documentation = Documentation_html.plain (Documentation_html.render quiet (Entity_card.parsed cards documentation)) in
  let introduction = Option.fold ~none:[] ~some:(fun documentation -> [text documentation])
      (Theory.documentation checked.theory (Documentation.theory_entity theory)) in
  let sections = List.concat_map (fun (result : Theory_document.Presentation.result) ->
      List.filter_map (fun (entities, documentation) -> if entities = [] then Some (text documentation) else None)
        result.documented) checked.results in
  let titles = List.filter_map (fun (command : Theory_syntax.command) ->
      match[@warning "-4"] command.node with Heading (_, title) -> Some title | _ -> None) checked.document.commands in
  let own = {Documentation_snapshot.kind = "theory"; keyword = "theory";
             theory = Theory_name.to_string theory; name = Theory_name.to_string theory; href = Entity_index.page theory;
             tags = List.map Documentation.tag_to_string (Tag_index.tags tags (Documentation.theory_entity theory)); grades = []},
            ("", String.concat " " (introduction @ titles @ sections)) in
  let rows = own :: List.filter_map (fun (entity : Documentation.entity) -> Option.map (fun href ->
      (* Only a fact or constant has a statement to search. *)
      let statement = match[@warning "-4"] entity.kind with
        | Fact | Constant ->
            let parts = Option.value ~default:[] (Entity_card.describe cards entity) in
            let displays = List.exists (function Graded_editor.Entity_signature.Display _ -> true
                | Text _ | Grade _ -> false) parts in
            if displays then
              let parts = List.filter (function Graded_editor.Entity_signature.Grade _ -> false
                  | Text _ | Display _ -> true) parts in
              squeeze (statement entity (Graded_editor.Entity_signature.text parts))
            else Option.fold ~none:"" ~some:squeeze (Entity_card.authored_statement cards entity)
        | _ -> "" in
      {Documentation_snapshot.kind = Documentation.kind_name entity.kind;
       keyword = Option.value ~default:(Documentation.kind_name entity.kind) (Entity_card.keyword cards entity);
       theory = Theory_name.to_string theory;
       name = Ident.to_string entity.name; href;
       tags = List.map Documentation.tag_to_string (Tag_index.tags tags entity);
       grades = List.filter (fun grade -> not (World.equal grade World.intuitionistic))
           (Entity_card.grades cards entity) |> List.map World_name.name},
      (statement, Option.fold ~none:"" ~some:text (Theory.documentation checked.theory entity)))
      (Entity_index.href index entity)) (Entity_index.declarations index theory) in
  List.split rows

let files ~bodies searches emit =
  let open Graded_wire.Json in
  (* Read one theory at a time: first to find the theories, then to write
     their rows, and finally to spool terms and emit text shards together. *)
  let each_entry f = Seq.iter (fun search -> List.iter f (Documentation_snapshot.search_rows bodies search)) (searches ()) in
  let each_text f = Seq.iter (fun search -> List.iter f (Documentation_snapshot.search_texts bodies search)) (searches ()) in
  (* The theories whose pages entries link, and the kinds and keywords of
     entries, each written once and named by its position. *)
  let theories = ref [] in
  each_entry (fun (entry : Documentation_snapshot.search_entry) ->
      if entry.kind = "theory" then theories := entry.theory :: !theories);
  let theories = Array.of_list (List.rev !theories) in
  let pages = Hashtbl.create (Array.length theories) in
  Array.iteri (fun position theory -> Hashtbl.replace pages (theory ^ ".html") position) theories;
  let words = Hashtbl.create 32 and spelled = ref [] in
  let word text = match Hashtbl.find_opt words text with
    | Some position -> integer position
    | None ->
        let position = Hashtbl.length words in
        Hashtbl.add words text position;
        spelled := String text :: !spelled;
        integer position in
  (* A name row, which the first keystroke searches, and the texts of the
     same entry, loaded behind it. A row names its theory, and its name
     within that theory, from which the browser spells its whole name and
     link; only a link the name does not give is written out. *)
  let row (entry : Documentation_snapshot.search_entry) =
    let page, anchor = match String.index_opt entry.href '#' with
      | Some hash -> String.sub entry.href 0 hash, Some (String.sub entry.href (hash + 1) (String.length entry.href - hash - 1))
      | None -> entry.href, None in
    let theory = Hashtbl.find pages page in
    let home = theories.(theory) in
    let local =
      if entry.name = home then String ""
      else if String.starts_with ~prefix:(home ^ ".") entry.name then
        String (String.sub entry.name (String.length home + 1) (String.length entry.name - String.length home - 1))
      else Array [String entry.name] in
    (* An explicit anchor must be the derived one. *)
    let[@warning "-4"] derived = match local, anchor with
      | String "", None -> true
      | String "", Some _ -> false
      | _, anchor -> anchor = Some (Html.fragment (entry.kind ^ ":" ^ entry.name)) in
    let optional = [Array (List.map (fun tag -> String tag) entry.tags);
                    Array (List.map (fun grade -> String grade) entry.grades)]
                   @ (if derived then [] else [String (Option.value ~default:"" anchor)]) in
    (* Only a tail of empty arrays is trimmed. *)
    let[@warning "-4"] rec trim = function
      | Array [] :: rest when List.for_all (( = ) (Array [])) rest -> []
      | field :: rest -> field :: trim rest
      | [] -> [] in
    Array (word entry.kind :: word entry.keyword :: [integer theory; local] @ trim optional) in
  (* Kinds and keywords are numbered in canonical row order. *)
  let names = ref [] in
  each_entry (fun entry -> names := row entry :: !names);
  let names = List.rev !names in
  (* Postings are spooled by shard, then one shard at a time is retained
     and encoded. *)
  let directory = Filename.temp_dir ~temp_dir:(Filename.dirname bodies) ".graded-search-spool-" "" in
  let spool = {root = directory; pending = Hashtbl.create 1024; bytes = 0} in
  let shards = Hashtbl.create 1024 in
  (* A shard of terms or of text runs its items in as many parts as they
     take, each part adding to what the others add. *)
  let emit_parts ~path ~before ~continued ~after items =
    List.iter (fun (path, contents) -> emit path contents)
      (Site_content.script_asset ~path ~before ~continued ~after items) in
  let note shard term which entry =
    Hashtbl.replace shards shard ();
    spool_note spool shard term which entry in
  let term_paths, text_paths, keys = Fun.protect
      ~finally:(fun () -> if Graded_host.File_tree.exists directory then Graded_host.File_tree.remove directory)
      (fun () ->
         let entry = ref 0 in
         (* Emit each text shard in entry order while spooling postings,
            retaining one theory's texts and the shard being filled. *)
         let text_paths = ref [] and pending = ref [] and filled = ref 0 in
         let write_shard () =
           let shard = List.length !text_paths in
           let path = text_path shard in
           (* An entry's prose is as long as its documentation, without
              bound, so a part holds as many entries as fit. *)
           emit_parts ~path
             ~before:(Printf.sprintf "(window.gradedSearchText||={})[%d]=(" shard)
             ~continued:(Printf.sprintf "window.gradedSearchText[%d].push(..." shard) ~after:");\n"
             (List.rev_map (fun (statement, prose) ->
                  encode ~max_bytes:max_int (Array [String statement; String prose])) !pending);
           text_paths := path :: !text_paths;
           pending := [];
           filled := 0 in
         each_text (fun ((statement, prose) as text) ->
             Array.iteri (fun which text -> List.sort_uniq String.compare (tokens text) |> List.iter (fun token ->
                 let shard = key token in
                 note shard token which !entry;
                 let first = first token in
                 if wordy (List.hd (characters first)) then note first "" which !entry))
               [|statement; prose|];
             incr entry;
             pending := text :: !pending;
             incr filled;
             if !filled = entries_per_text then write_shard ());
         if !filled > 0 then write_shard ();
         let text_paths = List.rev !text_paths in
         flush_spool spool;
         let keys = Hashtbl.fold (fun shard () keys -> shard :: keys) shards [] |> List.sort String.compare in
         let term_paths = List.map (fun shard ->
             let terms = read_spool (Filename.concat directory (hex shard ^ ".bin")) in
             let members = Hashtbl.fold (fun term lists found -> (term, lists) :: found) terms []
               |> List.sort (fun (left, _) (right, _) -> String.compare left right) in
             let path = term_path shard in
             emit_parts ~path
               ~before:("(window.gradedSearchTerms||={})[" ^ encode (String shard) ^ "]=(Object.fromEntries(")
               ~continued:("Object.assign(window.gradedSearchTerms[" ^ encode (String shard) ^ "],Object.fromEntries(")
               ~after:"));\n"
               (List.map (fun (term, lists) ->
                    encode ~max_bytes:Site_content.part_bytes
                      (Array [String term; Array [postings (List.rev lists.(0)); postings (List.rev lists.(1))]]))
                   members);
             path) keys in
         term_paths, text_paths, keys) in
  (* The rows of the entries, one for each declaration and theory, are the
     index's bulk, and are written in as many parts as they take, as the
     shards are. *)
  emit_parts ~path:entries_path
    ~before:"window.gradedSearchEntries=(" ~continued:"window.gradedSearchEntries=window.gradedSearchEntries.concat("
    ~after:");\n" (List.map (fun row -> encode ~max_bytes:Site_content.part_bytes row) names);
  let index = Object ["words", Array (List.rev !spelled);
                      "theories", Array (Array.to_list (Array.map (fun theory -> String theory) theories));
                      "terms", Array (List.map (fun shard -> String shard) keys);
                      "text", integer entries_per_text] in
  emit index_path ("window.gradedSearch=" ^ encode ~max_bytes:index_bytes index ^ ";\n" ^ Grades.search_table ());
  index_path :: entries_path :: term_paths @ text_paths
