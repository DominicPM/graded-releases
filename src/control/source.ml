[@@@warning "+4"]

(** Source snapshots carry their identity and never consult mutable buffers. *)
type t = { identity : int; uri : string; version : int; text : string; lines : int array }

type position = { line : int; character : int }

type range = { source : t; start : int; stop : int }

(** [line_starts text f] calls [f] with where each line after the first
    begins: after a line feed, or after a carriage return no line feed
    follows. CRLF is one line ending and a lone carriage return is one, as
    the lexer and LSP have them. *)
let line_starts text f =
  let length = String.length text in
  for index = 0 to length - 1 do
    match text.[index] with
    | '\n' -> f (index + 1)
    | '\r' when index + 1 = length || text.[index + 1] <> '\n' -> f (index + 1)
    | _ -> ()
  done

(** Validate UTF-8, then count and fill the line index directly. Keeping a
    newline list and its reversed copy made dense input require several
    times the final array's storage before a snapshot even existed. *)
let scan text =
  (match Text.invalid_offset text with
   | None -> ()
   | Some i ->
       let line = ref 1 and start = ref 0 in
       line_starts text (fun first -> if first <= i then (incr line; start := first));
       Refusal.refuse (Printf.sprintf "invalid UTF-8 at byte %d (line %d, byte column %d)"
                         i !line (i - !start + 1)));
  let count = ref 1 in
  line_starts text (fun _ -> incr count);
  let lines = Array.make !count 0 in
  let index = ref 1 in
  line_starts text (fun first -> lines.(!index) <- first; incr index);
  lines

let identities = Atomic.make 0

let make ~uri ~version text =
  { identity = Atomic.fetch_and_add identities 1; uri; version; text; lines = scan text }

let identity source = source.identity

let uri source = source.uri

let version source = source.version

let text source = source.text

let retained_bytes source =
  let word_bytes = Sys.word_size / 8 in
  (* A string owns a header and enough words for its bytes plus the padding
     byte. The snapshot is a five-field record; the line array has a header. *)
  let string_bytes text = (2 + String.length text / word_bytes) * word_bytes in
  6 * word_bytes + string_bytes source.uri + string_bytes source.text
    + (1 + Array.length source.lines) * word_bytes

let boundary source i =
  if i < 0 || i > String.length source.text
     || (i < String.length source.text && Char.code source.text.[i] land 0xC0 = 0x80) then
    invalid_arg "Source: offset is not a UTF-8 character boundary"

let range source start stop =
  boundary source start;
  boundary source stop;
  if start > stop then invalid_arg "Source.range: reversed interval";
  { source; start; stop }

let whole source = range source 0 (String.length source.text)

let slice range = String.sub range.source.text range.start (range.stop - range.start)

(** Text access shared by snapshots and the editing buffer of {!change}. *)
type view = {
  length : int;
  count : int;
  start_of : int -> int;
  byte : int -> char;
  decode : int -> Uchar.utf_decode;
}

let snapshot source = {
  length = String.length source.text;
  count = Array.length source.lines;
  start_of = (fun n -> source.lines.(n));
  byte = String.get source.text;
  decode = String.get_utf_8_uchar source.text;
}

let view_line_end view n =
  if n < 0 || n >= view.count then invalid_arg "Source: nonexistent line";
  let start = view.start_of n in
  let stop = if n + 1 = view.count then view.length else view.start_of (n + 1) - 1 in
  if stop > start && view.byte (stop - 1) = '\r' then stop - 1 else stop

let line_end source n = view_line_end (snapshot source) n

let line source n =
  let stop = line_end source n in
  String.sub source.text source.lines.(n) (stop - source.lines.(n))

let units decoded = Text.utf16_units (Uchar.utf_decode_uchar decoded)

(* At most eight long lines per domain, each with at most roughly 65536
   checkpoints. Weak keys never retain an old source snapshot. The stride
   grows for very long lines so the cache stays bounded. Entries extend only
   as far as a requested location, avoiding a full scan for an early query. *)
type checkpoints = {
  owner : t Weak.t;
  line : int;
  stop : int;
  stride : int;
  mutable points : (int * int) array;
  mutable count : int;
  mutable byte : int;
  mutable column : int;
  mutable last : int;
}

let position_cache : checkpoints list ref Domain.DLS.key = Domain.DLS.new_key (fun () -> ref [])

let checkpoints source line stop =
  let cache = Domain.DLS.get position_cache in
  match List.find_opt (fun entry -> entry.line = line &&
      (match Weak.get entry.owner 0 with Some owner -> owner == source | None -> false)) !cache with
  | Some entry -> entry
  | None ->
      let start = source.lines.(line) in
      let stride = max 256 ((stop - start + 65535) / 65536) in
      let owner = Weak.create 1 in
      Weak.set owner 0 (Some source);
      let entry = {owner; line; stop; stride; points = Array.make 16 (start, 0);
                   count = 1; byte = start; column = 0; last = start} in
      cache := entry :: List.filteri (fun index _ -> index < 7) !cache;
      entry

(* Extend to the requested byte or UTF-16 column; each step consumes a whole
   scalar, so a checkpoint never splits a UTF-8 character or surrogate pair. *)
let extend source entry ~by_byte target =
  while entry.byte < entry.stop && (if by_byte then entry.byte else entry.column) < target do
    if entry.byte - entry.last >= entry.stride then (
      if entry.count = Array.length entry.points then (
        let points = Array.make (2 * entry.count) (0, 0) in
        Array.blit entry.points 0 points 0 entry.count;
        entry.points <- points);
      entry.points.(entry.count) <- entry.byte, entry.column;
      entry.count <- entry.count + 1;
      entry.last <- entry.byte);
    let decoded = String.get_utf_8_uchar source.text entry.byte in
    entry.byte <- entry.byte + Uchar.utf_decode_length decoded;
    entry.column <- entry.column + units decoded
  done

(* The latest checkpoint not beyond a byte or a UTF-16 column. *)
let checkpoint_by source entry ~by_byte target =
  extend source entry ~by_byte target;
  let rec find low high =
    if low + 1 >= high then entry.points.(low)
    else let middle = low + (high - low) / 2 in
      if (if by_byte then fst entry.points.(middle) else snd entry.points.(middle)) <= target
      then find middle high else find low middle in
  find 0 entry.count

let position source byte =
  boundary source byte;
  let rec search lo hi =
    if lo + 1 >= hi then lo
    else let mid = (lo + hi) / 2 in
      if source.lines.(mid) <= byte then search mid hi else search lo mid in
  let line = search 0 (Array.length source.lines) in
  let line_stop = line_end source line in
  let stop = min byte line_stop in
  let rec column i acc =
    if i >= stop then acc
    else let decoded = String.get_utf_8_uchar source.text i in
      column (i + Uchar.utf_decode_length decoded) (acc + units decoded) in
  let start, initial =
    if stop - source.lines.(line) < 1024 then source.lines.(line), 0
    else checkpoint_by source (checkpoints source line line_stop) ~by_byte:true stop in
  { line; character = column start initial }

(** A column past the end of its line denotes the line end, as LSP requires. *)
let view_offset ?from view (position : position) =
  let stop = view_line_end view position.line in
  if position.character < 0 then invalid_arg "Source.offset: negative column";
  let rec seek i column =
    if column = position.character then i
    else if column > position.character then invalid_arg "Source.offset: position inside a surrogate pair"
    else if i >= stop then i
    else let decoded = view.decode i in
      seek (i + Uchar.utf_decode_length decoded) (column + units decoded) in
  let byte, column = Option.value ~default:(view.start_of position.line, 0) from in
  seek byte column

let offset source (position : position) =
  let view = snapshot source in
  let stop = view_line_end view position.line in
  if position.character < 0 then invalid_arg "Source.offset: negative column";
  let start = source.lines.(position.line) in
  let byte, column =
    if stop - start < 1024 || position.character < 1024 then start, 0
    else checkpoint_by source (checkpoints source position.line stop) ~by_byte:false position.character in
  view_offset ~from:(byte, column) view position

(* The text is compared last, and not at all for one snapshot, so a range
   is ordered in time independent of the length of its text unless two
   different snapshots of one URI and version agree on its extent. *)
let compare_range left right =
  let order = String.compare left.source.uri right.source.uri in
  if order <> 0 then order else
  let order = Int.compare left.source.version right.source.version in
  if order <> 0 then order else
  let order = Int.compare left.start right.start in
  if order <> 0 then order else
  let order = Int.compare left.stop right.stop in
  if order <> 0 then order
  else if left.source == right.source then 0
  else String.compare left.source.text right.source.text

let equal_range left right =
  left.start = right.start && left.stop = right.stop
  && (left.source == right.source || left.source.identity = right.source.identity)

let same_extent left right =
  left.start = right.start && left.stop = right.stop && left.source.uri = right.source.uri
  && (left.source.text == right.source.text
      || let rec same index =
           index = left.stop || (left.source.text.[index] = right.source.text.[index] && same (index + 1)) in
         same left.start)

type change =
  | Replace_all of string
  | Replace of { start : position; stop : position; text : string }

(** A gap buffer over the text and over the line-start table. Text bytes
    before the gap are at their offsets, and those after it are displaced by
    the gap's width. Line starts before the line gap are absolute; those after
    it are stored without the pending displacement [shift]. Moving either gap
    costs its distance, so an edit costs its own size, the distance from the
    previous edit and the lines it removes or inserts. *)
type buffer = {
  mutable bytes : Bytes.t;
  mutable gap_start : int;
  mutable gap_stop : int;
  mutable starts : int array;
  mutable line_gap_start : int;
  mutable line_gap_stop : int;
  mutable shift : int;
}

let text_length buffer = Bytes.length buffer.bytes - (buffer.gap_stop - buffer.gap_start)

let line_count buffer = Array.length buffer.starts - (buffer.line_gap_stop - buffer.line_gap_start)

let start_of buffer n =
  if n < buffer.line_gap_start then buffer.starts.(n)
  else buffer.starts.(n - buffer.line_gap_start + buffer.line_gap_stop) + buffer.shift

let physical buffer i = if i < buffer.gap_start then i else i + buffer.gap_stop - buffer.gap_start

let view_of buffer =
  let byte i = Bytes.get buffer.bytes (physical buffer i) in
  let decode i =
    if i >= buffer.gap_start || i + 4 <= buffer.gap_start then
      Bytes.get_utf_8_uchar buffer.bytes (physical buffer i)
    else (
      (* The character may straddle the gap: decode a contiguous copy. *)
      let length = min 4 (text_length buffer - i) in
      Bytes.get_utf_8_uchar (Bytes.init length (fun k -> byte (i + k))) 0) in
  {length = text_length buffer; count = line_count buffer; start_of = start_of buffer; byte; decode}

let buffer_of source =
  let length = String.length source.text and count = Array.length source.lines in
  let spare = 4096 in
  let bytes = Bytes.create (length + spare) in
  Bytes.blit_string source.text 0 bytes 0 length;
  let starts = Array.make (count + 64) 0 in
  Array.blit source.lines 0 starts 0 count;
  {bytes; gap_start = length; gap_stop = length + spare;
   starts; line_gap_start = count; line_gap_stop = count + 64; shift = 0}

let move_gap buffer offset =
  if offset < buffer.gap_start then (
    let distance = buffer.gap_start - offset in
    Bytes.blit buffer.bytes offset buffer.bytes (buffer.gap_stop - distance) distance;
    buffer.gap_start <- offset;
    buffer.gap_stop <- buffer.gap_stop - distance)
  else if offset > buffer.gap_start then (
    let distance = offset - buffer.gap_start in
    Bytes.blit buffer.bytes buffer.gap_stop buffer.bytes buffer.gap_start distance;
    buffer.gap_start <- offset;
    buffer.gap_stop <- buffer.gap_stop + distance)

let reserve buffer size =
  let width = buffer.gap_stop - buffer.gap_start in
  if width < size then (
    let length = text_length buffer in
    let capacity = max (2 * Bytes.length buffer.bytes) (length + size + 4096) in
    let bytes = Bytes.create capacity in
    let after = Bytes.length buffer.bytes - buffer.gap_stop in
    Bytes.blit buffer.bytes 0 bytes 0 buffer.gap_start;
    Bytes.blit buffer.bytes buffer.gap_stop bytes (capacity - after) after;
    buffer.bytes <- bytes;
    buffer.gap_stop <- capacity - after)

(** Place the line gap after the first [n] lines. *)
let move_line_gap buffer n =
  while buffer.line_gap_start > n do
    buffer.line_gap_start <- buffer.line_gap_start - 1;
    buffer.line_gap_stop <- buffer.line_gap_stop - 1;
    buffer.starts.(buffer.line_gap_stop) <- buffer.starts.(buffer.line_gap_start) - buffer.shift
  done;
  while buffer.line_gap_start < n do
    buffer.starts.(buffer.line_gap_start) <- buffer.starts.(buffer.line_gap_stop) + buffer.shift;
    buffer.line_gap_start <- buffer.line_gap_start + 1;
    buffer.line_gap_stop <- buffer.line_gap_stop + 1
  done

let add_line buffer start =
  if buffer.line_gap_start = buffer.line_gap_stop then (
    let capacity = 2 * Array.length buffer.starts + 64 in
    let starts = Array.make capacity 0 in
    let after = Array.length buffer.starts - buffer.line_gap_stop in
    Array.blit buffer.starts 0 starts 0 buffer.line_gap_start;
    Array.blit buffer.starts buffer.line_gap_stop starts (capacity - after) after;
    buffer.starts <- starts;
    buffer.line_gap_stop <- capacity - after);
  buffer.starts.(buffer.line_gap_start) <- start;
  buffer.line_gap_start <- buffer.line_gap_start + 1

(** Replace bytes [first, last), which lie on character boundaries, with
    [text], whose [lines] array gives relative line starts, including zero. *)
let replace buffer first last text lines =
  move_gap buffer first;
  buffer.gap_stop <- buffer.gap_stop + (last - first);
  reserve buffer (String.length text);
  Bytes.blit_string text 0 buffer.bytes buffer.gap_start (String.length text);
  buffer.gap_start <- buffer.gap_start + String.length text;
  (* Line [n] contains [first]; lines starting inside the removed bytes go. *)
  let rec search lo hi =
    if lo + 1 >= hi then lo
    else let mid = (lo + hi) / 2 in
      if start_of buffer mid <= first then search mid hi else search lo mid in
  let n = search 0 (line_count buffer) in
  move_line_gap buffer (n + 1);
  while buffer.line_gap_stop < Array.length buffer.starts
        && buffer.starts.(buffer.line_gap_stop) + buffer.shift <= last do
    buffer.line_gap_stop <- buffer.line_gap_stop + 1
  done;
  buffer.shift <- buffer.shift + String.length text - (last - first);
  for index = 1 to Array.length lines - 1 do
    add_line buffer (first + lines.(index))
  done

let finish buffer ~uri ~version =
  let length = text_length buffer in
  let text = Bytes.create length in
  Bytes.blit buffer.bytes 0 text 0 buffer.gap_start;
  Bytes.blit buffer.bytes buffer.gap_stop text buffer.gap_start (length - buffer.gap_start);
  {identity = Atomic.fetch_and_add identities 1; uri; version; text = Bytes.unsafe_to_string text; lines = Array.init (line_count buffer) (start_of buffer)}

let change ?(max_bytes = max_int) source ~version changes =
  if version <= source.version then invalid_arg "Source.change: version must increase";
  if max_bytes < 0 then invalid_arg "Source.change: negative byte limit";
  let check_size size =
    if size > max_bytes then invalid_arg "Source.change: document byte limit exceeded" in
  check_size (String.length source.text);
  (* A whole replacement starts a fresh snapshot; ranged edits share one
     editing buffer, materialised once at the end. *)
  let state = List.fold_left (fun state change ->
      match change, state with
      | Replace_all text, _ ->
          check_size (String.length text);
          `Snapshot (make ~uri:source.uri ~version text)
      | Replace {start; stop; text}, (`Snapshot _ | `Buffer _) ->
          let buffer = match state with `Snapshot snapshot -> buffer_of snapshot | `Buffer buffer -> buffer in
          let view = view_of buffer in
          let first = view_offset view start and last = view_offset view stop in
          if first > last then invalid_arg "Source.change: reversed edit range";
          if String.length text > max_bytes - (view.length - (last - first)) then
            invalid_arg "Source.change: document byte limit exceeded";
          (* Whether a carriage return ends a line depends on the byte after
             it, so the edit is widened over a carriage return just before
             it and a line feed just after it: an edit can join them into one
             CRLF ending or part them into two. *)
          let before = first > 0 && view.byte (first - 1) = '\r' in
          let after = last < view.length && view.byte last = '\n' in
          let text = (if before then "\r" else "") ^ text ^ (if after then "\n" else "") in
          let first = if before then first - 1 else first and last = if after then last + 1 else last in
          replace buffer first last text (scan text);
          `Buffer buffer)
      (`Snapshot {source with version}) changes in
  match state with
  | `Snapshot snapshot -> snapshot
  | `Buffer buffer -> finish buffer ~uri:source.uri ~version

(* Idle workers must not pin the last request through recomputable caches. *)
let () = Domain_cache.register (fun () ->
    Domain.DLS.set position_cache (ref []))
