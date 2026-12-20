(* Greedy filling of long lines. *)

let length text =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) text;
  !n

let items ~first ~indent ~width ~separator ~last parts =
  let buffer = Buffer.create 256 in
  Buffer.add_string buffer first;
  let column =
    match String.rindex_opt first '\n' with
    | Some i -> ref (length (String.sub first (i + 1) (String.length first - i - 1)))
    | None -> ref (length first)
  in
  let count = List.length parts in
  List.iteri
    (fun i part ->
      let piece = part ^ if i < count - 1 then separator else last in
      if i > 0 then
        if !column + 1 + length piece > width then (
          Buffer.add_char buffer '\n';
          Buffer.add_string buffer indent;
          column := length indent)
        else (
          Buffer.add_char buffer ' ';
          incr column);
      Buffer.add_string buffer piece;
      column := !column + length piece)
    parts;
  if parts = [] then Buffer.add_string buffer last;
  Buffer.contents buffer
