[@@@warning "+4"]

(** Theories' frozen pages kept between runs; see the interface. *)
open Graded

type fragment = {
  pages : Page_content.t list;
  cards : (string * string) list;
  search : Documentation_snapshot.search_entry list;
  texts : (string * string) list;
  rows : ((string * string * int) * Tag_page.row) list;
  contribution : Entity_card.contribution;
}

(* {2 Encoding}

   Every integer is eight bytes, little-endian; a string is its length and
   its bytes; a list its length and its items; an option a byte, then its
   value if it has one. A fragment is written to its entry and read from
   it as it is encoded and decoded, never held whole as bytes: a giant
   theory's pages are large enough that each copy counts. *)

let format = "graded-page-fragment 3"

(* Written to a sink: an entry's channel, or a key's buffer. *)
module Write = struct
  let int output value =
    let bytes = Bytes.create 8 in
    Bytes.set_int64_le bytes 0 (Int64.of_int value);
    output (Bytes.unsafe_to_string bytes)
  let string output text = int output (String.length text); output text
  let list item output items = int output (List.length items); List.iter (item output) items
  let option item output = function
    | None -> output "\000"
    | Some value -> output "\001"; item output value
  let pair first second output (left, right) = first output left; second output right
  let html output value = string output (Html.to_string value)
end

exception Malformed

module Read = struct
  (* What remains of the payload bounds everything read from it. *)
  type t = { channel : In_channel.t; mutable remaining : int }

  let take input length =
    if length > input.remaining then raise Malformed;
    input.remaining <- input.remaining - length;
    match In_channel.really_input_string input.channel length with
    | Some text -> text
    | None -> raise Malformed

  let int input =
    let value = String.get_int64_le (take input 8) 0 in
    if Int64.compare value 0L < 0 || Int64.compare value (Int64.of_int max_int) > 0 then raise Malformed;
    Int64.to_int value

  let string input = take input (int input)

  (* Every item takes at least a byte, so a count beyond what remains is
     refused before anything is allocated for it. *)
  let list item input =
    let count = int input in
    if count > input.remaining then raise Malformed;
    List.init count (fun _ -> item input)

  let option item input =
    match take input 1 with
    | "\000" -> None
    | "\001" -> Some (item input)
    | _ -> raise Malformed

  let pair first second input = let left = first input in let right = second input in left, right

  (* What this program wrote, read back from an entry whose digest checks. *)
  let html input = Html.trusted (string input)
end

let write_page channel (page : Page_content.t) =
  Write.(string channel page.path; string channel page.title; string channel page.description;
         option html channel page.outline; list html channel page.trail; option string channel page.theory;
         html channel page.body_html)

let read_page input : Page_content.t =
  let path = Read.string input in
  let title = Read.string input in
  let description = Read.string input in
  let outline = Read.(option html) input in
  let trail = Read.(list html) input in
  let theory = Read.(option string) input in
  let body_html = Read.html input in
  {path; title; description; outline; trail; theory; body_html}

let write_entry channel (entry : Documentation_snapshot.search_entry) =
  Write.(string channel entry.kind; string channel entry.keyword; string channel entry.theory; string channel entry.name;
         string channel entry.href; list string channel entry.tags; list string channel entry.grades)

let read_entry input : Documentation_snapshot.search_entry =
  let kind = Read.string input in
  let keyword = Read.string input in
  let theory = Read.string input in
  let name = Read.string input in
  let href = Read.string input in
  let tags = Read.(list string) input in
  let grades = Read.(list string) input in
  {kind; keyword; theory; name; href; tags; grades}

let write_entity channel (entity : Documentation.entity) =
  Write.(string channel (Documentation.kind_name entity.kind); string channel (Ident.to_string entity.name))

let read_entity input : Documentation.entity =
  let kind = Read.string input in
  let name = Read.string input in
  match Documentation.kind_of_name kind with
  | Some kind when name <> "" && List.for_all Ident.valid (String.split_on_char '.' name) ->
      {kind; name = Ident.of_string name}
  | Some _ | None -> raise Malformed

let range = Write.(pair string (pair int int))
let read_range input = let uri, (start, stop) = Read.(pair string (pair int int)) input in uri, start, stop

let encode channel fragment =
  let channel = Out_channel.output_string channel in
  Write.(list write_page channel fragment.pages;
         list (pair string string) channel fragment.cards;
         list write_entry channel fragment.search;
         list (pair string string) channel fragment.texts;
         list (pair (fun channel (key, theory, line) -> string channel key; string channel theory; int channel line)
                 (fun channel (row : Tag_page.row) -> html channel row.head; html channel row.body))
           channel fragment.rows;
         list write_entity channel fragment.contribution.cited;
         list (pair (fun channel (uri, start, stop) -> range channel (uri, (start, stop))) html)
           channel fragment.contribution.notations)

(* The fragment encoded in the [length] bytes of [channel] from where it is. *)
let decode channel length =
  let input = {Read.channel; remaining = length} in
  let pages = Read.list read_page input in
  let cards = Read.(list (pair string string)) input in
  let search = Read.list read_entry input in
  let texts = Read.(list (pair string string)) input in
  let rows = Read.(list (pair (fun input -> let key = string input in let theory = string input in key, theory, int input)
                           (fun input -> let head = html input in {Tag_page.head; body = html input}))) input in
  let cited = Read.list read_entity input in
  let notations = Read.(list (pair read_range html)) input in
  if input.remaining <> 0 then raise Malformed;
  {pages; cards; search; texts; rows; contribution = {cited; notations}}

(* {2 The store} *)

module Names = Set.Make (String)

type usage = {
  reused : string list;
  written : string list;
  damaged : string list;
  unwritten : string list;
}

type t = {
  directory : string;
  identity : string;
  lock : Mutex.t;
  mutable used : Names.t;  (** The entries this run read or wrote, by file name. *)
  mutable usage : usage;
}

let suffix = ".page"
let partial = ".partial-"

(* An entry holds a theory's pages and source listing, each bounded by what
   a page buffer holds: no theory's fragment comes near this. *)
let max_entry_bytes = 1 lsl 30

let create ~identity directory =
  match User_cache.private_directory ~what:"the cache of written pages" directory with
  | Error reason -> Error reason
  | Ok () -> Ok {directory; identity; lock = Mutex.create (); used = Names.empty;
                 usage = {reused = []; written = []; damaged = []; unwritten = []}}
  | exception Unix.Unix_error (error, _, _) ->
      Error (Printf.sprintf "%s: the cache of written pages cannot be made: %s" directory (Unix.error_message error))

let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let key cache ~name ~source ~registry ~imports =
  let contents = Buffer.create 4096 in
  let buffer = Buffer.add_string contents in
  Write.(string buffer format; string buffer cache.identity; string buffer (Theory_name.to_string name);
         string buffer (Source.uri source); string buffer (digest (Source.text source));
         list (fun buffer (set : Tag_registry.set) ->
             string buffer set.name; string buffer set.list; string buffer set.title;
             string buffer (match set.key_kind with Wikidata -> "wikidata" | Catalogue -> "catalogue" | Ordinal -> "ordinal" | Keyless -> "none");
             string buffer set.link) buffer registry;
         list (pair string string) buffer
           (List.sort compare (List.map (fun (import, key) -> Theory_name.to_string import, key) imports)));
  digest (Buffer.contents contents)

let file key = key ^ suffix

let path cache key = Filename.concat cache.directory (file key)

let note cache ~theory key update =
  Mutex.protect cache.lock (fun () ->
      cache.used <- Names.add (file key) cache.used;
      cache.usage <- update cache.usage (Theory_name.to_string theory))

(* An entry is its header, its payload, then the digest of its payload,
   which is known only once the payload is written. *)
let header key = format ^ "\n" ^ key ^ "\n"

let digest_length = String.length (digest "")

(* The payload of an intact entry, which only this user can have written. *)
let read cache key =
  let path = path cache key in
  match Unix.lstat path with
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> `Missing
  | stat when stat.st_kind <> Unix.S_REG || stat.st_uid <> Unix.getuid () || stat.st_perm land 0o022 <> 0
              || stat.st_size > max_entry_bytes -> `Damaged
  | stat ->
      let header = header key in
      let payload = stat.st_size - String.length header - digest_length in
      if payload < 0 then `Damaged
      else match In_channel.with_open_bin path (fun channel ->
          if In_channel.really_input_string channel (String.length header) <> Some header then `Damaged
          else
            let found = Digest.BLAKE256.to_hex (Digest.BLAKE256.channel channel payload) in
            if In_channel.really_input_string channel digest_length <> Some found then `Damaged
            else begin
              In_channel.seek channel (Int64.of_int (String.length header));
              match decode channel payload with
              | fragment -> `Found fragment
              | exception Malformed -> `Damaged
            end) with
        | result -> result
        | exception (Sys_error _ | End_of_file) -> `Damaged

let find cache ~theory key =
  match read cache key with
  | `Found fragment ->
      (* Zero times mean now: the entry is in use, whatever its age. *)
      (try Unix.utimes (path cache key) 0. 0. with Unix.Unix_error _ -> ());
      note cache ~theory key (fun usage name -> {usage with reused = name :: usage.reused});
      Some fragment
  | `Damaged ->
      note cache ~theory key (fun usage name -> {usage with damaged = name :: usage.damaged});
      None
  | `Missing -> None

let add cache ~theory key fragment =
  let written = match
      let temporary = Filename.temp_file ~temp_dir:cache.directory (partial ^ string_of_int (Unix.getpid ()) ^ "-") "" in
      let header = header key in
      match
        Out_channel.with_open_gen [Open_wronly; Open_trunc; Open_binary] 0o600 temporary (fun channel ->
            Out_channel.output_string channel header;
            encode channel fragment);
        (* The payload's digest is read back from the file, a block at a time. *)
        let payload = In_channel.with_open_bin temporary (fun channel ->
            In_channel.seek channel (Int64.of_int (String.length header));
            Digest.BLAKE256.to_hex (Digest.BLAKE256.channel channel (-1))) in
        Out_channel.with_open_gen [Open_wronly; Open_append; Open_binary] 0o600 temporary (fun channel ->
            Out_channel.output_string channel payload)
      with
      | () -> Unix.rename temporary (path cache key)
      | exception error -> (try Sys.remove temporary with Sys_error _ -> ()); raise error
    with
    | () -> true
    | exception (Sys_error _ | Unix.Unix_error _) -> false in
  note cache ~theory key (fun usage name ->
      if written then {usage with written = name :: usage.written} else {usage with unwritten = name :: usage.unwritten})

let usage cache =
  let sorted = List.sort_uniq String.compare in
  let {reused; written; damaged; unwritten} = Mutex.protect cache.lock (fun () -> cache.usage) in
  {reused = sorted reused; written = sorted written; damaged = sorted damaged; unwritten = sorted unwritten}

let default_limit = 4 * 1024 * 1024 * 1024

let retention_seconds = 30. *. 24. *. 60. *. 60.

let forget_unused ?(limit = default_limit) cache =
  let used = Mutex.protect cache.lock (fun () -> cache.used) in
  let now = Unix.gettimeofday () in
  let remove path = try Sys.remove path with Sys_error _ -> () in
  let entries = match Sys.readdir cache.directory with
    | names -> Array.to_list names
    | exception Sys_error _ -> [] in
  let stats = List.filter_map (fun name ->
      let path = Filename.concat cache.directory name in
      match Unix.lstat path with
      | stat when stat.st_kind = Unix.S_REG -> Some (name, path, stat)
      | _ -> None
      | exception Unix.Unix_error _ -> None) entries in
  List.iter (fun (name, path, (stat : Unix.stats)) ->
      if String.starts_with ~prefix:partial name && stat.st_mtime < now -. 86_400. then remove path) stats;
  let pages = List.filter (fun (name, _, _) -> Filename.check_suffix name suffix) stats in
  let total = ref (List.fold_left (fun total (_, _, (stat : Unix.stats)) -> total + stat.st_size) 0 pages) in
  let unused = List.filter (fun (name, _, _) -> not (Names.mem name used)) pages
               |> List.sort (fun (_, _, (left : Unix.stats)) (_, _, (right : Unix.stats)) ->
                   Float.compare left.st_mtime right.st_mtime) in
  List.iter (fun (_, path, (stat : Unix.stats)) ->
      if stat.st_mtime < now -. retention_seconds || !total > limit then begin
        remove path;
        total := !total - stat.st_size
      end) unused
