[@@@warning "+4"]

(** Edit distances are computed over code points rather than bytes. *)

let code_points ?(poll = fun () -> ()) text =
  let rec decode index acc =
    if index >= String.length text then Array.of_list (List.rev acc)
    else (
      poll ();
      Work_budget.step ();
      let decoded = String.get_utf_8_uchar text index in
      decode (index + Uchar.utf_decode_length decoded) (Uchar.to_int (Uchar.utf_decode_uchar decoded) :: acc)) in
  decode 0 []

let length ?poll text = Array.length (code_points ?poll text)

(* Only three rows are needed, including the row before the preceding one
   for adjacent transpositions. Each row holds the shorter name. *)
let distance_points step a b =
  let a, b = if Array.length a < Array.length b then b, a else a, b in
  let rows = Array.length a and columns = Array.length b in
  let before = ref (Array.make (columns + 1) 0)
  and previous = ref (Array.init (columns + 1) Fun.id)
  and current = ref (Array.make (columns + 1) 0) in
  for row = 1 to rows do
    step ();
    (!current).(0) <- row;
    for column = 1 to columns do
      step ();
      let cost = if a.(row - 1) = b.(column - 1) then 0 else 1 in
      (!current).(column) <- min ((!previous).(column - 1) + cost)
          (1 + min (!previous).(column) (!current).(column - 1));
      if row > 1 && column > 1 && a.(row - 1) = b.(column - 2) && a.(row - 2) = b.(column - 1) then
        (!current).(column) <- min (!current).(column) ((!before).(column - 2) + 1)
    done;
    let reusable = !before in
    before := !previous;
    previous := !current;
    current := reusable
  done;
  (!previous).(columns)

let distance ?(poll = fun () -> ()) a b =
  distance_points (fun () -> poll (); Work_budget.step ())
    (code_points ~poll a) (code_points ~poll b)

exception Suggestion_limit

let suggestion_bytes = 1024

let suggestion_work = 100_000

let nearest ?(poll = fun () -> ()) written candidates =
  if String.length written > suggestion_bytes then [] else
  let remaining = ref suggestion_work in
  let step () =
    poll ();
    Work_budget.step ();
    if !remaining = 0 then raise Suggestion_limit;
    decr remaining in
  let written_points = code_points ~poll:step written in
  let written_length = Array.length written_points in
  let limit = max 1 (written_length / 3) in
  (* A code point is at most four bytes, so a candidate whose length in
     bytes is further than that from the written name's is too far to read,
     and those of the nearest lengths are measured first: an exhausted
     allowance leaves out the least likely, not the last alphabetically. *)
  let bytes = String.length written in
  let gap candidate = abs (String.length candidate - bytes) in
  let plausible = List.filter (fun candidate ->
      candidate <> written && String.length candidate <= suggestion_bytes && gap candidate <= 4 * limit) candidates in
  let found = ref [] in
  (try List.sort_uniq String.compare plausible
       |> List.stable_sort (fun left right -> Int.compare (gap left) (gap right))
       |> List.iter (fun candidate ->
           step ();
           let points = code_points ~poll:step candidate in
           if abs (Array.length points - written_length) <= limit then
             let d = distance_points step written_points points in
             if d <= limit then found := (d, candidate) :: !found)
   with Suggestion_limit -> ());
  !found
  |> List.sort compare |> List.filteri (fun index _ -> index < 3) |> List.map snd
