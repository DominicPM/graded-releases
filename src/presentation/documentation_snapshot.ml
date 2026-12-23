[@@@warning "+4"]

(** Theory-free documentation snapshot; see the interface. *)

type theory = {
  name : string;
  path : string;
  source_path : string;
  results : int;
}
module Bodies = struct
  type body = { offset : int; length : int; digest : string }
  type writer = { path : string; channel : out_channel; lock : Mutex.t; mutable position : int }

  let create path =
    {path; channel = open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 path;
     lock = Mutex.create (); position = 0}

  let add writer text =
    let length = String.length text and digest = Digest.string text in
    Mutex.protect writer.lock (fun () ->
        let offset = writer.position in
        output_string writer.channel text;
        writer.position <- offset + length;
        {offset; length; digest})

  let length body = body.length
  let path writer = writer.path
  let flush writer = Mutex.protect writer.lock (fun () -> flush writer.channel)
  let close writer = close_out writer.channel
  let abandon writer = close_out_noerr writer.channel

  (* One channel for each read: renderers read from several domains at once. *)
  let read path body =
    let corrupt reason =
      Publication_error.fail (Printf.sprintf "%s: the documentation body at byte %d %s" path body.offset reason) in
    let text = In_channel.with_open_bin path (fun channel ->
        In_channel.seek channel (Int64.of_int body.offset);
        try really_input_string channel body.length with End_of_file -> corrupt "is truncated") in
    if Digest.string text <> body.digest then corrupt "does not match its digest";
    text
end

module Inserts = struct
  let opening = "<!--graded-insert:"

  let marker index =
    if index < 0 then invalid_arg "Documentation_snapshot.Inserts.marker: a negative index";
    Html.(markup "<!--graded-insert:" ++ int index ++ markup "-->")

  (* Each insert as its decimal index and byte length, a colon after each,
     then its bytes. *)
  let encode inserts =
    let buffer = Buffer.create 1024 in
    List.iter (fun (index, html) ->
        if index < 0 then invalid_arg "Documentation_snapshot.Inserts.encode: a negative index";
        let html = Html.to_string html in
        Printf.bprintf buffer "%d:%d:%s" index (String.length html) html) inserts;
    Buffer.contents buffer

  let decode encoded =
    let table = Hashtbl.create 16 in
    let malformed () = Publication_error.fail "documentation snapshot: malformed page inserts" in
    let number from =
      match String.index_from_opt encoded from ':' with
      | None -> malformed ()
      | Some colon -> match int_of_string_opt (String.sub encoded from (colon - from)) with
        | Some value when value >= 0 && String.for_all (function '0'..'9' -> true | _ -> false)
                                          (String.sub encoded from (colon - from)) -> value, colon + 1
        | Some _ | None -> malformed () in
    let rec read from =
      if from < String.length encoded then begin
        let index, from = number from in
        let length, from = number from in
        if length > String.length encoded - from || Hashtbl.mem table index then malformed ();
        Hashtbl.add table index (String.sub encoded from length);
        read (from + length)
      end in
    read 0;
    table

  let fill encoded body =
    let inserts = decode encoded in
    let buffer = Buffer.create (String.length body + String.length encoded) in
    let length = String.length body and opening_length = String.length opening in
    let rec scan from =
      match String.index_from_opt body from '<' with
      | None -> Buffer.add_substring buffer body from (length - from)
      | Some at ->
          Buffer.add_substring buffer body from (at - from);
          if at + opening_length <= length && String.sub body at opening_length = opening then begin
            let digits = at + opening_length in
            let close = ref digits in
            while !close < length && body.[!close] >= '0' && body.[!close] <= '9' do incr close done;
            if !close = digits || !close + 3 > length || String.sub body !close 3 <> "-->" then
              Publication_error.fail "documentation snapshot: a malformed insert marker";
            Option.iter (Buffer.add_string buffer)
              (Hashtbl.find_opt inserts (int_of_string (String.sub body digits (!close - digits))));
            scan (!close + 3)
          end else (Buffer.add_char buffer '<'; scan (at + 1)) in
    scan 0;
    Buffer.contents buffer
end

(* Fields framed as their decimal byte length, a colon, then their bytes. *)
module Framed = struct
  let add buffer text = Printf.bprintf buffer "%d:%s" (String.length text) text

  let read what encoded from =
    let malformed () = Publication_error.fail ("documentation snapshot: malformed " ^ what) in
    match String.index_from_opt encoded from ':' with
    | None -> malformed ()
    | Some colon ->
        let digits = String.sub encoded from (colon - from) in
        match int_of_string_opt digits with
        | Some length when digits <> "" && String.for_all (function '0'..'9' -> true | _ -> false) digits
                           && length <= String.length encoded - colon - 1 ->
            String.sub encoded (colon + 1) length, colon + 1 + length
        | Some _ | None -> malformed ()

  let add_list buffer texts = add buffer (string_of_int (List.length texts)); List.iter (add buffer) texts

  let read_list what encoded from =
    let count, from = read what encoded from in
    let count = match int_of_string_opt count with
      | Some count when count >= 0 -> count
      | Some _ | None -> Publication_error.fail ("documentation snapshot: malformed " ^ what) in
    let rec items count from found =
      if count = 0 then List.rev found, from
      else let item, from = read what encoded from in items (count - 1) from (item :: found) in
    items count from []

  (* Every item until the end, each read by [item]. *)
  let read_all item encoded =
    let rec read from found =
      if from = String.length encoded then List.rev found
      else let value, from = item encoded from in read from (value :: found) in
    read 0 []
end

type search_entry = {
  kind : string;
  keyword : string;
  theory : string;
  name : string;
  href : string;
  tags : string list;
  grades : string list;
}
type search = { theory : string; count : int; rows : Bodies.body; texts : Bodies.body }

(* A theory's rows, without the theory each names, which is the search's. *)
let encode_rows (rows : search_entry list) =
  let buffer = Buffer.create 4096 in
  List.iter (fun (row : search_entry) ->
      List.iter (Framed.add buffer) [row.kind; row.keyword; row.name; row.href];
      Framed.add_list buffer row.tags;
      Framed.add_list buffer row.grades) rows;
  Buffer.contents buffer

let decode_rows theory encoded =
  let what = "search rows" in
  Framed.read_all (fun encoded from ->
      let kind, from = Framed.read what encoded from in
      let keyword, from = Framed.read what encoded from in
      let name, from = Framed.read what encoded from in
      let href, from = Framed.read what encoded from in
      let tags, from = Framed.read_list what encoded from in
      let grades, from = Framed.read_list what encoded from in
      {kind; keyword; theory; name; href; tags; grades}, from) encoded

let encode_texts texts =
  let buffer = Buffer.create 4096 in
  List.iter (fun (statement, prose) -> Framed.add buffer statement; Framed.add buffer prose) texts;
  Buffer.contents buffer

let decode_texts encoded =
  let what = "search texts" in
  Framed.read_all (fun encoded from ->
      let statement, from = Framed.read what encoded from in
      let prose, from = Framed.read what encoded from in
      (statement, prose), from) encoded

let search_of store ~theory rows texts =
  List.iter (fun (row : search_entry) ->
      if row.theory <> theory then
        invalid_arg (Printf.sprintf "Documentation_snapshot.search_of: a row of %s among those of %s" row.theory theory))
    rows;
  if List.compare_lengths rows texts <> 0 then
    invalid_arg "Documentation_snapshot.search_of: the texts are not one for each row";
  {theory; count = List.length rows; rows = Bodies.add store (encode_rows rows); texts = Bodies.add store (encode_texts texts)}

let counted bodies what (body : Bodies.body) count items =
  if List.length items <> count then
    Publication_error.fail (Printf.sprintf "%s: the search %s at byte %d are not one for each row" bodies what body.offset);
  items

let search_rows bodies search =
  counted bodies "rows" search.rows search.count (decode_rows search.theory (Bodies.read bodies search.rows))

let search_texts bodies search =
  counted bodies "texts" search.texts search.count (decode_texts (Bodies.read bodies search.texts))

type page = {
  path : string;
  title : string;
  description : string;
  body : Bodies.body;
  inserts : Bodies.body option;
  outline : Bodies.body option;
  trail_html : string list;
  theory : string option;
}

let page_body bodies (page : page) =
  let body = Bodies.read bodies page.body in
  match page.inserts with
  | Some inserts -> Inserts.fill (Bodies.read bodies inserts) body
  | None -> body

type asset = { path : string; body : Bodies.body }
type picture_occurrence = { page : string; ordinal : int; source_uri : string; fence_line : int; alt : string }
type picture = { key : string; tex : string; occurrences : picture_occurrence list }
type misgraded = { names : string list; stated : string list; proved : string list }
type producer_report = {
  unresolved : string list;
  misgraded : misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}
type t = {
  title : string;
  diagnostic_source : string;
  source_fingerprint : string;
  documentation_fingerprint : string;
  bodies : string;
  roots : string list;
  theories : theory list;
  search : search list;
  pages : page list;
  assets : asset list;
  pictures : picture list;
  indexed_declarations : int;
  producer_report : producer_report;
}

let invalid message = invalid_arg ("documentation snapshot: " ^ message)

let safe_path what path =
  let components = String.split_on_char '/' path in
  if path = "" || not (Filename.is_relative path) || String.contains path '\\'
     || String.contains path '\000'
     || List.exists (fun component -> component = "" || component = "." || component = "..") components
  then invalid ("unsafe " ^ what ^ " " ^ path)

(* Validation as a snapshot's parts arrive: everything but its pages and
   search rows first, then each page and each theory's rows, which a reader
   streams past without keeping, and last what refers to the pages. What is
   kept meanwhile is a set of names: the theories, and every output path. *)
module Validation = struct
  type state = {
    theories : (string, unit) Hashtbl.t;
    outputs : (string, unit) Hashtbl.t;  (** Every asset and page path so far. *)
    pages : (string, unit) Hashtbl.t;
  }

  let add_unique what table value =
    if Hashtbl.mem table value then invalid ("duplicate " ^ what ^ " " ^ value);
    Hashtbl.add table value ()

  let internal state what name = if not (Hashtbl.mem state.theories name) then invalid ("unknown " ^ what ^ " " ^ name)

  let start ~diagnostic_source ~bodies ~source_fingerprint ~documentation_fingerprint ~roots ~(theories : theory list)
      ~(assets : asset list) ~(pictures : picture list) ~indexed_declarations =
    if diagnostic_source = "" || String.contains diagnostic_source '\000' then invalid "invalid diagnostic source";
    if bodies = "" then invalid "missing body store";
    let fingerprint what value =
      if String.length value <> 64 || not (String.for_all (function '0'..'9' | 'a'..'f' -> true | _ -> false) value)
      then invalid ("invalid " ^ what ^ " fingerprint") in
    fingerprint "source" source_fingerprint;
    fingerprint "documentation" documentation_fingerprint;
    let state = {theories = Hashtbl.create (List.length theories); outputs = Hashtbl.create 1024;
                 pages = Hashtbl.create 1024} in
    List.iter (fun (theory : theory) -> add_unique "theory" state.theories theory.name) theories;
    List.iter (fun (theory : theory) ->
        safe_path "theory output path" theory.path;
        safe_path "source output path" theory.source_path) theories;
    List.iter (fun (asset : asset) ->
        safe_path "asset output path" asset.path;
        add_unique "output path" state.outputs asset.path) assets;
    let keys = Hashtbl.create (List.length pictures) in
    List.iter (fun (picture : picture) -> add_unique "picture key" keys picture.key) pictures;
    if indexed_declarations < 0 then invalid "impossible indexed declaration count";
    List.iter (internal state "root theory") roots;
    List.iter (fun (theory : theory) ->
        if theory.results < 0 then invalid ("negative declaration count for " ^ theory.name)) theories;
    state

  let page state (page : page) =
    safe_path "page output path" page.path;
    add_unique "output path" state.outputs page.path;
    Hashtbl.add state.pages page.path ();
    Option.iter (internal state "page theory") page.theory

  let search state (search : search) =
    internal state "search theory" search.theory;
    if search.count < 0 then invalid ("negative search row count for " ^ search.theory)

  let finish state ~(theories : theory list) ~(pictures : picture list) =
    if not (Hashtbl.mem state.pages "index.html") then invalid "missing library front page index.html";
    List.iter (fun (theory : theory) ->
        if not (Hashtbl.mem state.pages theory.path) then invalid ("missing theory page " ^ theory.path);
        if not (Hashtbl.mem state.pages theory.source_path) then invalid ("missing source page " ^ theory.source_path))
      theories;
    let occurrences = Hashtbl.create 64 in
    List.iter (fun (picture : picture) ->
        if picture.key <> Digest.to_hex (Digest.string picture.tex) then invalid ("invalid picture digest " ^ picture.key);
        List.iter (fun (occurrence : picture_occurrence) ->
            if not (Hashtbl.mem state.pages occurrence.page) then invalid ("unknown picture page " ^ occurrence.page);
            if occurrence.ordinal < 0 then invalid ("invalid picture ordinal for " ^ picture.key);
            let place = occurrence.page ^ "\000" ^ string_of_int occurrence.ordinal in
            if Hashtbl.mem occurrences place then invalid ("duplicate picture occurrence on " ^ occurrence.page);
            Hashtbl.add occurrences place ();
            if occurrence.source_uri = "" then invalid ("empty picture source URI for " ^ picture.key);
            if occurrence.fence_line < 1 then invalid ("invalid picture fence line for " ^ picture.key))
          picture.occurrences) pictures
end

let validate snapshot =
  let state = Validation.start ~diagnostic_source:snapshot.diagnostic_source ~bodies:snapshot.bodies
      ~source_fingerprint:snapshot.source_fingerprint ~documentation_fingerprint:snapshot.documentation_fingerprint
      ~roots:snapshot.roots ~theories:snapshot.theories ~assets:snapshot.assets ~pictures:snapshot.pictures
      ~indexed_declarations:snapshot.indexed_declarations in
  List.iter (Validation.page state) snapshot.pages;
  List.iter (Validation.search state) snapshot.search;
  Validation.finish state ~theories:snapshot.theories ~pictures:snapshot.pictures

module Codec = struct
  type limits = { max_bytes : int; max_string_bytes : int; max_items : int }

  let default_limits = {
    max_bytes = 4 * 1024 * 1024 * 1024;
    max_string_bytes = 64 * 1024 * 1024;
    max_items = 20_000_000;
  }

  exception Error of { offset : int; message : string }

  let magic = "GRADED-DOCUMENTATION-SNAPSHOT\n"
  let footer = "\nEND-GRADED-DOCUMENTATION-SNAPSHOT\n"
  let version = 9

  let check_limits limits =
    if limits.max_bytes < String.length magic + String.length footer + 4
       || limits.max_string_bytes < 0 || limits.max_items < 0 then
      invalid_arg "documentation snapshot: invalid codec limits"

  type writer = { channel : out_channel; limits : limits; mutable offset : int; mutable items : int }

  let writing writer length =
    if length < 0 || writer.offset > writer.limits.max_bytes - length then
      invalid "encoded data exceeds the byte limit";
    writer.offset <- writer.offset + length

  let output writer text = writing writer (String.length text); output_string writer.channel text
  let byte writer value = writing writer 1; output_byte writer.channel value

  let int writer value =
    if value < 0 || Int64.of_int value > 0xffff_ffffL then invalid "integer is outside the codec range";
    writing writer 4;
    output_byte writer.channel ((value lsr 24) land 0xff);
    output_byte writer.channel ((value lsr 16) land 0xff);
    output_byte writer.channel ((value lsr 8) land 0xff);
    output_byte writer.channel (value land 0xff)

  let string writer value =
    let length = String.length value in
    if length > writer.limits.max_string_bytes then invalid "string exceeds the codec limit";
    int writer length;
    output writer value

  (* A byte offset in a body store, which may exceed the 32-bit range. *)
  let long writer value =
    if value < 0 then invalid "negative body offset";
    int writer (value lsr 32);
    int writer (value land 0xffff_ffff)

  let option write writer = function None -> byte writer 0 | Some value -> byte writer 1; write writer value

  let list write writer values =
    let length = List.length values in
    if length > writer.limits.max_items - writer.items then invalid "item count exceeds the codec limit";
    writer.items <- writer.items + length;
    int writer length;
    List.iter (write writer) values

  let theory writer (value : theory) =
    string writer value.name;
    string writer value.path;
    string writer value.source_path;
    int writer value.results

  let body writer (value : Bodies.body) =
    long writer value.offset;
    long writer value.length;
    string writer value.digest

  let search writer (value : search) =
    string writer value.theory;
    int writer value.count;
    body writer value.rows;
    body writer value.texts

  let page writer (value : page) =
    string writer value.path;
    string writer value.title;
    string writer value.description;
    body writer value.body;
    option body writer value.inserts;
    option body writer value.outline;
    list string writer value.trail_html;
    option string writer value.theory

  let asset writer (value : asset) = string writer value.path; body writer value.body

  let picture_occurrence writer (value : picture_occurrence) =
    string writer value.page;
    int writer value.ordinal;
    string writer value.source_uri;
    int writer value.fence_line;
    string writer value.alt

  let picture writer (value : picture) =
    string writer value.key;
    string writer value.tex;
    list picture_occurrence writer value.occurrences

  let pair write_a write_b writer (a, b) = write_a writer a; write_b writer b
  let triple write_a write_b write_c writer (a, b, c) = write_a writer a; write_b writer b; write_c writer c

  let misgraded writer (value : misgraded) =
    list string writer value.names;
    list string writer value.stated;
    list string writer value.proved

  let producer_report writer (value : producer_report) =
    list string writer value.unresolved;
    list misgraded writer value.misgraded;
    list string writer value.unattributed;
    list (pair string int) writer value.tag_counts;
    list (pair string string) writer value.unknown_tags;
    list (triple string string string) writer value.invalid_tags

  (* What every page needs comes first; the pages, then each theory's search
     rows, follow, so that a reader can stream them past. *)
  let snapshot writer (value : t) =
    output writer magic;
    int writer version;
    string writer value.title;
    string writer value.diagnostic_source;
    string writer value.source_fingerprint;
    string writer value.documentation_fingerprint;
    (* The store is a sibling of the snapshot, wherever the two are read. *)
    string writer (Filename.basename value.bodies);
    list string writer value.roots;
    list theory writer value.theories;
    list asset writer value.assets;
    list picture writer value.pictures;
    int writer value.indexed_declarations;
    producer_report writer value.producer_report;
    list page writer value.pages;
    list search writer value.search;
    output writer footer

  let temporary path =
    let directory = Filename.dirname path and base = Filename.basename path in
    let rec choose attempt =
      let candidate = Filename.concat directory (Printf.sprintf ".%s.snapshot-%d-%d" base (Unix.getpid ()) attempt) in
      if Sys.file_exists candidate then choose (attempt + 1) else candidate in
    choose 0

  let write_file ?(limits = default_limits) path value =
    check_limits limits;
    validate value;
    let staging = temporary path in
    let channel = open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 staging in
    let installed = ref false in
    Fun.protect ~finally:(fun () ->
        close_out_noerr channel;
        if not !installed then try Sys.remove staging with Sys_error _ -> ()) (fun () ->
        let writer = {channel; limits; offset = 0; items = 0} in
        snapshot writer value;
        close_out channel;
        let digest = Digest.file staging in
        let channel = open_out_gen [Open_wronly; Open_append; Open_binary] 0o600 staging in
        output_string channel digest;
        close_out channel;
        Unix.rename staging path;
        installed := true)

  type reader = {
    channel : in_channel;
    limits : limits;
    length : int;
    mutable offset : int;
    mutable items : int;
  }

  let fail reader message = raise (Error {offset = reader.offset; message})

  let input reader length =
    if length < 0 || reader.offset > reader.length - length then fail reader "truncated snapshot";
    let value = really_input_string reader.channel length in
    reader.offset <- reader.offset + length;
    value

  let read_byte reader =
    if reader.offset >= reader.length then fail reader "truncated snapshot";
    let value = input_byte reader.channel in
    reader.offset <- reader.offset + 1;
    value

  let read_int reader =
    let a = read_byte reader and b = read_byte reader and c = read_byte reader and d = read_byte reader in
    let value = Int64.logor (Int64.shift_left (Int64.of_int a) 24)
        (Int64.logor (Int64.shift_left (Int64.of_int b) 16)
           (Int64.logor (Int64.shift_left (Int64.of_int c) 8) (Int64.of_int d))) in
    if value > Int64.of_int max_int then fail reader "integer exceeds the host range";
    Int64.to_int value

  let read_long reader =
    let high = read_int reader in
    let low = read_int reader in
    if high > max_int lsr 32 then fail reader "offset exceeds the host range";
    (high lsl 32) lor low

  let read_string reader =
    let length = read_int reader in
    if length > reader.limits.max_string_bytes then fail reader "string exceeds the codec limit";
    input reader length

  let read_option read reader = match read_byte reader with
    | 0 -> None | 1 -> Some (read reader) | _ -> fail reader "invalid option tag"

  let read_count reader =
    let length = read_int reader in
    if length > reader.limits.max_items - reader.items then fail reader "item count exceeds the codec limit";
    reader.items <- reader.items + length;
    length

  let read_list read reader = List.init (read_count reader) (fun _ -> read reader)

  let read_theory reader =
    let name = read_string reader in
    let path = read_string reader in
    let source_path = read_string reader in
    let results = read_int reader in
    {name; path; source_path; results}

  let read_body reader : Bodies.body =
    let offset = read_long reader in
    let length = read_long reader in
    let digest = read_string reader in
    {offset; length; digest}

  let read_search reader =
    let theory = read_string reader in
    let count = read_int reader in
    let rows = read_body reader in
    let texts = read_body reader in
    {theory; count; rows; texts}

  let read_page reader =
    let path = read_string reader in
    let title = read_string reader in
    let description = read_string reader in
    let body = read_body reader in
    let inserts = read_option read_body reader in
    let outline = read_option read_body reader in
    let trail_html = read_list read_string reader in
    let theory = read_option read_string reader in
    {path; title; description; body; inserts; outline; trail_html; theory}

  let read_asset reader =
    let path = read_string reader in
    let body = read_body reader in
    {path; body}

  let read_picture_occurrence reader =
    let page = read_string reader in
    let ordinal = read_int reader in
    let source_uri = read_string reader in
    let fence_line = read_int reader in
    let alt = read_string reader in
    {page; ordinal; source_uri; fence_line; alt}

  let read_picture reader =
    let key = read_string reader in
    let tex = read_string reader in
    let occurrences = read_list read_picture_occurrence reader in
    {key; tex; occurrences}

  let read_pair read_a read_b reader =
    let a = read_a reader in
    let b = read_b reader in
    a, b

  let read_triple read_a read_b read_c reader =
    let a = read_a reader in
    let b = read_b reader in
    let c = read_c reader in
    a, b, c

  let read_misgraded reader =
    let names = read_list read_string reader in
    let stated = read_list read_string reader in
    let proved = read_list read_string reader in
    {names; stated; proved}

  let read_producer_report reader =
    let unresolved = read_list read_string reader in
    let misgraded = read_list read_misgraded reader in
    let unattributed = read_list read_string reader in
    let tag_counts = read_list (read_pair read_string read_int) reader in
    let unknown_tags = read_list (read_pair read_string read_string) reader in
    let invalid_tags = read_list (read_triple read_string read_string read_string) reader in
    {unresolved; misgraded; unattributed; tag_counts; unknown_tags; invalid_tags}
end

module Reader = struct
  type file = {
    channel : in_channel;
    lock : Mutex.t;
    limits : Codec.limits;
    length : int;  (** Of the encoding, without its digest. *)
    pages_at : int;
    page_count : int;
    search_at : int;
    search_count : int;
  }

  type t = {
    title : string;
    diagnostic_source : string;
    source_fingerprint : string;
    documentation_fingerprint : string;
    bodies : string;
    roots : string list;
    theories : theory list;
    assets : asset list;
    pictures : picture list;
    indexed_declarations : int;
    producer_report : producer_report;
    page_paths : string list;
    file : file;
  }

  (* [count] items read one at a time from [offset], each where the last
     ended, under the lock, so that several sequences, and several domains
     forcing one, can share the channel. *)
  let items file read ~offset ~count =
    let rec from offset remaining () =
      if remaining = 0 then Seq.Nil
      else
        let item, next = Mutex.protect file.lock (fun () ->
            let reader = {Codec.channel = file.channel; limits = file.limits; length = file.length; offset; items = 0} in
            match seek_in file.channel offset; read reader with
            | item -> item, reader.offset
            | exception End_of_file -> Codec.fail reader "truncated snapshot"
            | exception Sys_error message -> Codec.fail reader message) in
        Seq.Cons (item, from next (remaining - 1)) in
    from offset count

  let pages snapshot =
    items snapshot.file Codec.read_page ~offset:snapshot.file.pages_at ~count:snapshot.file.page_count

  let searches snapshot =
    items snapshot.file Codec.read_search ~offset:snapshot.file.search_at ~count:snapshot.file.search_count

  (* Read, check and validate a snapshot, keeping of its pages only their
     paths and of its search rows nothing; record where each part begins. *)
  let opened ~path ~channel ~limits ~length =
    let reader = {Codec.channel; limits; length; offset = 0; items = 0} in
    let open Codec in
    if input reader (String.length magic) <> magic then fail reader "invalid header";
    let found = read_int reader in
    if found <> version then fail reader (Printf.sprintf "unsupported version %d" found);
    let title = read_string reader in
    let diagnostic_source = read_string reader in
    let source_fingerprint = read_string reader in
    let documentation_fingerprint = read_string reader in
    let bodies = Filename.concat (Filename.dirname path) (read_string reader) in
    let roots = read_list read_string reader in
    let theories = read_list read_theory reader in
    let assets = read_list read_asset reader in
    let pictures = read_list read_picture reader in
    let indexed_declarations = read_int reader in
    let producer_report = read_producer_report reader in
    let validated check = try check () with Invalid_argument message -> fail reader message in
    let state = validated (fun () ->
        Validation.start ~diagnostic_source ~bodies ~source_fingerprint ~documentation_fingerprint ~roots ~theories
          ~assets ~pictures ~indexed_declarations) in
    let page_count = read_count reader in
    let pages_at = reader.offset in
    let page_paths = List.init page_count (fun _ ->
        let page = read_page reader in
        validated (fun () -> Validation.page state page);
        page.path) in
    let search_count = read_count reader in
    let search_at = reader.offset in
    for _ = 1 to search_count do
      let search = read_search reader in
      validated (fun () -> Validation.search state search)
    done;
    if input reader (String.length footer) <> footer then fail reader "invalid footer";
    if reader.offset <> reader.length then fail reader "trailing data";
    validated (fun () -> Validation.finish state ~theories ~pictures);
    {title; diagnostic_source; source_fingerprint; documentation_fingerprint; bodies; roots; theories; assets;
     pictures; indexed_declarations; producer_report; page_paths;
     file = {channel; lock = Mutex.create (); limits; length; pages_at; page_count; search_at; search_count}}

  let with_file ?(limits = Codec.default_limits) path f =
    Codec.check_limits limits;
    let error message = raise (Codec.Error {offset = 0; message}) in
    let stat = Unix.LargeFile.stat path in
    if stat.st_kind <> Unix.S_REG then error "snapshot is not a regular file";
    if stat.st_size > Int64.of_int limits.max_bytes then error "snapshot exceeds the byte limit";
    if stat.st_size > Int64.of_int max_int then error "snapshot exceeds the host range";
    let digest_bytes = 16 and length = Int64.to_int stat.st_size in
    if length < digest_bytes then error "truncated snapshot";
    let length = length - digest_bytes in
    In_channel.with_open_bin path (fun channel ->
        let computed = Digest.channel channel length in
        if really_input_string channel digest_bytes <> computed then error "snapshot does not match its digest";
        seek_in channel 0;
        let snapshot = match opened ~path ~channel ~limits ~length with
          | snapshot -> snapshot
          | exception End_of_file -> error "truncated snapshot"
          | exception Sys_error message -> error message in
        f snapshot)
end
