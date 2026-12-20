(* Documentation comments, wrapped at 80 columns. *)

let length = Layout.length

(* The words of a text: its runs between spaces, except that a space inside an
   inline code span does not end a word, so that a span is never wrapped. *)
let words text =
  let words = ref [] and current = Buffer.create 32 and fence = ref 0 in
  let flush () =
    if Buffer.length current > 0 then words := Buffer.contents current :: !words;
    Buffer.clear current
  in
  let n = String.length text in
  let i = ref 0 in
  while !i < n do
    (match text.[!i] with
    | '`' ->
        let j = ref !i in
        while !j < n && text.[!j] = '`' do incr j done;
        let run = !j - !i in
        Buffer.add_string current (String.sub text !i run);
        if !fence = 0 then fence := run else if !fence = run then fence := 0;
        i := !j - 1
    | ' ' when !fence = 0 -> flush ()
    | c -> Buffer.add_char current c);
    incr i
  done;
  flush ();
  List.rev !words

let doc ~indent text =
  let width = 76 - length indent in
  let words = words text in
  let lines, current =
    List.fold_left
      (fun (lines, current) word ->
        if current = "" then (lines, word)
        else if length current + 1 + length word > width then (current :: lines, word)
        else (lines, current ^ " " ^ word))
      ([], "") words
  in
  let lines = List.rev (if current = "" then lines else current :: lines) in
  String.concat "" (List.map (fun line -> indent ^ "/// " ^ line ^ "\n") lines)

let paragraphs ~indent texts = String.concat (indent ^ "///\n") (List.map (doc ~indent) texts)

let code text =
  (* The longest run of backquotes inside the text. *)
  let longest = ref 0 and run = ref 0 in
  String.iter
    (fun c ->
      if c = '`' then (
        incr run;
        longest := max !longest !run)
      else run := 0)
    text;
  let fence = String.make (!longest + 1) '`' in
  let pad = if text <> "" && (text.[0] = '`' || text.[String.length text - 1] = '`') then " " else "" in
  fence ^ pad ^ text ^ pad ^ fence
