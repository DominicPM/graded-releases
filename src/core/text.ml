[@@@warning "+4"]

(** UTF-8 text helpers; see the interface. *)

let invalid_offset text =
  let rec loop offset =
    if offset >= String.length text then None
    else
      let decoded = String.get_utf_8_uchar text offset in
      if Uchar.utf_decode_is_valid decoded then loop (offset + Uchar.utf_decode_length decoded)
      else Some offset in
  loop 0

let repair text =
  if String.is_valid_utf_8 text then text
  else
    let buffer = Buffer.create (String.length text) in
    let rec loop offset =
      if offset < String.length text then (
        let decoded = String.get_utf_8_uchar text offset in
        Buffer.add_utf_8_uchar buffer
          (if Uchar.utf_decode_is_valid decoded then Uchar.utf_decode_uchar decoded else Uchar.rep);
        loop (offset + Uchar.utf_decode_length decoded)) in
    loop 0;
    Buffer.contents buffer

(* A byte that does not begin a character. *)
let continuation byte = Char.code byte land 0xC0 = 0x80

let code_points text =
  let count = ref 0 in
  String.iter (fun byte -> if not (continuation byte) then incr count) text;
  !count

let utf16_units character = if Uchar.to_int character > 0xFFFF then 2 else 1

let utf16_length ?(start = 0) ?stop text =
  let stop = Option.value ~default:(String.length text) stop in
  if start < 0 || stop > String.length text || start > stop then invalid_arg "Text.utf16_length: bad interval";
  let units = ref 0 in
  for i = start to stop - 1 do
    (* A lead byte of four-byte UTF-8 begins a character beyond U+FFFF. *)
    let byte = Char.code text.[i] in
    if byte land 0xC0 <> 0x80 then units := !units + (if byte >= 0xF0 then 2 else 1)
  done;
  !units

let prefix ~bytes text =
  if bytes < 0 then invalid_arg "Text.prefix: negative length";
  if String.length text <= bytes then text
  else
    (* The byte after the cut begins the first character left out. *)
    let stop = ref bytes in
    while !stop > 0 && continuation text.[!stop] do decr stop done;
    String.sub text 0 !stop

let truncate ~bytes text =
  if String.length text <= bytes then text else prefix ~bytes text ^ "…"

(* Knuth–Morris–Pratt. [border.(k)] is the length of the longest proper
   border of the pattern's first [k] bytes. [scan] calls [found] with the
   offset of each occurrence at or after [from], overlapping ones included,
   until [found] returns [false]. *)
let borders pattern =
  let n = String.length pattern in
  let border = Array.make (n + 1) 0 in
  let k = ref 0 in
  for i = 1 to n - 1 do
    while !k > 0 && pattern.[i] <> pattern.[!k] do k := border.(!k) done;
    if pattern.[i] = pattern.[!k] then incr k;
    border.(i + 1) <- !k
  done;
  border

let scan ~from text pattern found =
  let n = String.length pattern in
  let border = borders pattern in
  let matched = ref 0 and i = ref from and continue = ref true in
  while !continue && !i < String.length text do
    let c = text.[!i] in
    while !matched > 0 && c <> pattern.[!matched] do matched := border.(!matched) done;
    if c = pattern.[!matched] then incr matched;
    if !matched = n then (
      continue := found (!i + 1 - n);
      matched := border.(n));
    incr i
  done

let find ?(from = 0) text pattern =
  if from < 0 || from > String.length text then invalid_arg "Text.find: offset outside the text";
  if pattern = "" then Some from
  else
    let result = ref None in
    scan ~from text pattern (fun offset -> result := Some offset; false);
    !result

let contains text pattern = Option.is_some (find text pattern)

let occurrences text pattern =
  if pattern = "" then invalid_arg "Text.occurrences: empty pattern";
  let found = ref [] in
  scan ~from:0 text pattern (fun offset -> found := offset :: !found; true);
  List.rev !found

(* The code points of valid text; an ill-formed sequence counts as one
   replacement character, so that distances are defined for any string. *)
let characters text =
  let rec loop offset acc =
    if offset >= String.length text then Array.of_list (List.rev acc)
    else
      let decoded = String.get_utf_8_uchar text offset in
      loop (offset + Uchar.utf_decode_length decoded) (Uchar.utf_decode_uchar decoded :: acc) in
  loop 0 []

let distance a b =
  let a = characters a and b = characters b in
  let rows = Array.length a and columns = Array.length b in
  let d = Array.make_matrix (rows + 1) (columns + 1) 0 in
  for row = 0 to rows do d.(row).(0) <- row done;
  for column = 0 to columns do d.(0).(column) <- column done;
  for row = 1 to rows do
    for column = 1 to columns do
      let cost = if Uchar.equal a.(row - 1) b.(column - 1) then 0 else 1 in
      d.(row).(column) <- min (d.(row - 1).(column - 1) + cost) (1 + min d.(row - 1).(column) d.(row).(column - 1));
      if row > 1 && column > 1 && Uchar.equal a.(row - 1) b.(column - 2) && Uchar.equal a.(row - 2) b.(column - 1) then
        d.(row).(column) <- min d.(row).(column) (d.(row - 2).(column - 2) + 1)
    done
  done;
  d.(rows).(columns)

let nearest written candidates =
  let length = code_points written in
  let limit = max 1 (length / 3) in
  List.sort_uniq String.compare candidates
  |> List.filter_map (fun candidate ->
      if candidate = written || abs (code_points candidate - length) > limit then None
      else let d = distance written candidate in if d <= limit then Some (d, candidate) else None)
  |> List.sort compare |> List.filteri (fun index _ -> index < 3) |> List.map snd
