[@@@warning "+4"]

(* Where a document is placed: its indentation, column and margin. *)
module Places = Map.Make (struct
    type t = int * int * int
    let compare (indent, column, margin) (indent', column', margin') =
      match Int.compare column column' with
      | 0 -> (match Int.compare indent indent' with 0 -> Int.compare margin margin' | order -> order)
      | order -> order
  end)

type t =
  | Empty
  | Text of string * int
  | Overhang of string * int
  | Closer of string * int  (** Overhangs only after the group being fitted. *)
  | Reserve of int
  | Break of string * int
  | Hard
  | Cat of t * t * bool
  | Nest of int * t * bool
  | Group of t * bool
  | Strict of t * bool  (** A group whose fit counts overhanging text. *)
  | Align of t * bool
  | Alternative of t * t * bool  (** Broken, flat, and whether the flat form has a hard break. *)
  | Room of (int -> t)
  | Narrow of int * t
  | Slack of int * t  (** Flat when it fits this many columns past the margin. *)
  | Choose of choice
(* A layout chosen by measurement where it is placed. The same document may
   be measured many times at one place while enclosing choices measure their
   candidates, so each place's layout is kept. *)
and choice = {layout : indent:int -> column:int -> margin:int -> t;
              mutable chosen : t Places.t}

let rec hard = function
  | Hard -> true
  | Cat (_, _, hard) | Nest (_, _, hard) | Group (_, hard) | Strict (_, hard) | Align (_, hard)
  | Alternative (_, _, hard) -> hard
  | Narrow (_, document) | Slack (_, document) -> hard document
  | Empty | Text _ | Overhang _ | Closer _ | Reserve _ | Break _ | Room _ | Choose _ -> false

let width text =
  let count = ref 0 in
  String.iter (fun character -> if Char.code character land 0xC0 <> 0x80 then incr count) text;
  !count

let empty = Empty
let text value =
  if String.contains value '\n' then invalid_arg "Pretty.text: newline";
  if value = "" then Empty else Text (value, width value)
(* Only empty documents vanish. *)
let[@warning "-4"] ( ^^ ) left right = match left, right with
  | Empty, other | other, Empty -> other
  | _ -> Cat (left, right, hard left || hard right)
let concat documents = List.fold_left ( ^^ ) Empty documents
let separate separator = function
  | [] -> Empty
  | first :: rest -> List.fold_left (fun document next -> document ^^ separator ^^ next) first rest
let overhang value =
  if String.contains value '\n' then invalid_arg "Pretty.overhang: newline";
  Overhang (value, width value)
let closer value =
  if String.contains value '\n' then invalid_arg "Pretty.closer: newline";
  Closer (value, width value)
(* Only a group keeps the closer inside. *)
let[@warning "-4"] rec closed_by closing = function
  | Group (document, hard) -> Group (document ^^ closer closing, hard)
  | Strict (document, hard) -> Strict (document ^^ closer closing, hard)
  | Align (document, hard) -> Align (closed_by closing document, hard)
  | Nest (indent, document, hard) -> Nest (indent, closed_by closing document, hard)
  | Slack (columns, document) -> Slack (columns, closed_by closing document)
  | document -> document ^^ closer closing
let reserve columns = if columns < 0 then invalid_arg "Pretty.reserve" else Reserve columns
let break value =
  if String.contains value '\n' then invalid_arg "Pretty.break: newline";
  Break (value, width value)
let space = break " "
let cut = break ""
let hardline = Hard
let blank_line = Cat (Hard, Hard, true)
let[@warning "-4"] nest indent = function Empty -> Empty | document -> Nest (indent, document, hard document)
let[@warning "-4"] group = function Empty -> Empty | document -> Group (document, hard document)
let[@warning "-4"] strict_group = function Empty -> Empty | document -> Strict (document, hard document)
let[@warning "-4"] align = function Empty -> Empty | document -> Align (document, hard document)
let if_broken broken flat = Alternative (broken, flat, hard flat)
let room layout = Room layout
(* Only an empty document stays empty. *)
let[@warning "-4"] narrow columns = function
  | Empty -> Empty
  | document -> if columns < 0 then invalid_arg "Pretty.narrow" else Narrow (columns, document)
(* No slack is no different from the document itself. *)
let[@warning "-4"] slack columns = function
  | Empty -> Empty
  | document -> if columns < 0 then invalid_arg "Pretty.slack" else if columns = 0 then document else Slack (columns, document)
let choose layout = Choose {layout; chosen = Places.empty}
let place choice ~indent ~column ~margin =
  let key = indent, column, margin in
  match Places.find_opt key choice.chosen with
  | Some document -> document
  | None -> let document = choice.layout ~indent ~column ~margin in
      choice.chosen <- Places.add key document choice.chosen; document
let fill = function
  | [] -> Empty
  | first :: rest -> List.fold_left (fun document word -> document ^^ group (space ^^ word)) first rest
let lines value = separate hardline (List.map text (String.split_on_char '\n' value))

let flat_width document =
  let rec measure = function
    | Empty -> Some 0
    | Text (_, width) | Overhang (_, width) | Closer (_, width) | Reserve width | Break (_, width) -> Some width
    | Hard -> None
    | Cat (left, right, _) -> Option.bind (measure left) (fun left -> Option.map (( + ) left) (measure right))
    | Nest (_, document, _) | Group (document, _) | Strict (document, _) | Align (document, _)
    | Alternative (_, document, _)
    | Narrow (_, document) | Slack (_, document) -> measure document
    | Room layout -> measure (layout max_int)
    | Choose choice -> measure (place choice ~indent:0 ~column:0 ~margin:max_int) in
  measure document

type mode = Flat | Broken

(* Whether the first commands, then the pending ones in their own modes, reach
   a line break before any text overruns its margin. A pending group that has
   not been decided may still break, so its first break ends the line. A
   choice is measured as it would be placed; one that is placed broken does
   not fit on one line. *)
let fits ?(strict = false) column (indent, margin, first) pending =
  (* [own] while the group's own commands are measured, before the pending ones. *)
  let own = ref true in
  let rec go column commands pending =
    match commands with
    | [] -> (match pending with
        | [] -> true
        | command :: pending -> own := false; go column [command] pending)
    | (indent, margin, mode, document) :: commands ->
        let advance width = let column = column + width in column <= margin && go column commands pending in
        match document with
        | Empty -> go column commands pending
        | Text (_, width) -> advance width
        | Overhang (_, width) ->
            if strict then advance width else column <= margin && go (column + width) commands pending
        | Closer (_, width) -> if strict || !own then advance width else go (column + width) commands pending
        | Reserve width -> if mode = Flat then advance width else go column commands pending
        | Break (_, width) -> if mode = Flat then advance width else true
        | Hard -> true
        | Cat (left, right, _) -> go column ((indent, margin, mode, left) :: (indent, margin, mode, right) :: commands) pending
        | Nest (extra, document, _) -> go column ((indent + extra, margin, mode, document) :: commands) pending
        | Align (document, _) -> go column ((column, margin, mode, document) :: commands) pending
        | Group (document, hard) | Strict (document, hard) ->
            go column ((indent, margin, (if hard then Broken else mode), document) :: commands) pending
        | Alternative (broken, flat, _) ->
            go column ((indent, margin, mode, if mode = Broken then broken else flat) :: commands) pending
        | Room layout -> go column ((indent, margin, mode, layout (margin - indent)) :: commands) pending
        | Narrow (columns, document) -> go column ((indent, margin - columns, mode, document) :: commands) pending
        | Slack (_, document) -> go column ((indent, margin, mode, document) :: commands) pending
        | Choose choice ->
            let document = place choice ~indent ~column ~margin in
            not (mode = Flat && hard document) && go column ((indent, margin, mode, document) :: commands) pending in
  go column [indent, margin, Flat, first] pending

let render ~width document =
  let buffer = Buffer.create 4096 in
  let column = ref 0 and indentation = ref None in
  let emit value length =
    if value <> "" then begin
      Option.iter (fun indent -> Buffer.add_string buffer (String.make indent ' ')) !indentation;
      indentation := None;
      Buffer.add_string buffer value;
      column := !column + length
    end in
  let newline indent =
    let length = ref (Buffer.length buffer) in
    while !length > 0 && Buffer.nth buffer (!length - 1) = ' ' do decr length done;
    Buffer.truncate buffer !length;
    Buffer.add_char buffer '\n';
    indentation := Some indent;
    column := indent in
  let rec loop = function
    | [] -> ()
    | (indent, margin, mode, document) :: rest ->
        match document with
        | Empty | Reserve _ -> loop rest
        | Text (value, length) | Overhang (value, length) | Closer (value, length) -> emit value length; loop rest
        | Break (value, length) ->
            if mode = Flat then emit value length else newline indent;
            loop rest
        | Hard -> newline indent; loop rest
        | Cat (left, right, _) -> loop ((indent, margin, mode, left) :: (indent, margin, mode, right) :: rest)
        | Nest (extra, document, _) -> loop ((indent + extra, margin, mode, document) :: rest)
        | Align (document, _) -> loop ((!column, margin, mode, document) :: rest)
        | Group (document, hard) ->
            let mode = if mode = Flat || (not hard && fits !column (indent, margin, document) rest) then Flat else Broken in
            loop ((indent, margin, mode, document) :: rest)
        | Strict (document, hard) ->
            let mode = if mode = Flat || (not hard && fits ~strict:true !column (indent, margin, document) rest) then Flat
              else Broken in
            loop ((indent, margin, mode, document) :: rest)
        | Alternative (broken, flat, _) -> loop ((indent, margin, mode, if mode = Broken then broken else flat) :: rest)
        | Room layout -> loop ((indent, margin, mode, layout (margin - indent)) :: rest)
        | Narrow (columns, document) -> loop ((indent, margin - columns, mode, document) :: rest)
        (* Only the decision to print it on one line has the slack, and the
           choices within the line it is then printed on. *)
        | Slack (columns, document) ->
            if mode = Flat then loop ((indent, margin, mode, document) :: rest)
            else if not (hard document) && fits !column (indent, margin + columns, document) rest then
              loop ((indent, margin + columns, Flat, document) :: rest)
            else loop ((indent, margin, mode, document) :: rest)
        | Choose choice -> loop ((indent, margin, mode, place choice ~indent ~column:!column ~margin) :: rest) in
  loop [0, width, Broken, document];
  Buffer.contents buffer

let layout_lines ~indent ~column ~margin document =
  String.split_on_char '\n' (render ~width:margin (nest indent (text (String.make column ' ') ^^ document)))
