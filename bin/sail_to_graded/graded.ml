type associativity = Left | Right | Neither

type operator = { symbol : string; precedence : int; associativity : associativity }

type pattern =
  | Variable of string
  | Wildcard
  | Tuple_pattern of pattern list
  | Constructor_pattern of string * pattern list
  | List_nil_pattern
  | List_cons_pattern of pattern * pattern
  | Literal_pattern of string
  | Alternatives of pattern list

type term =
  | Name of string
  | Library of string
  | Literal of string
  | Apply of term * term list
  | Infix of operator * term * term
  | Prefix of string * int * term
  | Tuple of term list
  | List of term list
  | If of term * term * term
  | Let of pattern * term * term
  | Bind of pattern * term * term
  | Sequence of term * term
  | Case of term * (pattern * term) list
  | Ascription of term * string
  | Subrange of term * term * term
  | Subrange_update of term * term * term * term
  | Bit_read of term * term
  | Bit_update of term * term * term
  | Update of term * term * term
  | Lambda of pattern list * term
  | Interval of term * term * bool

let rec pattern_names = function
  | Variable x -> [x]
  | Wildcard | Literal_pattern _ | List_nil_pattern -> []
  | List_cons_pattern (head, tail) -> pattern_names head @ pattern_names tail
  | Tuple_pattern parts | Constructor_pattern (_, parts) -> List.concat_map pattern_names parts
  | Alternatives choices -> (match choices with first :: _ -> pattern_names first | [] -> [])

(* The names a term uses outside its own binders. *)
let rec free_names term =
  let go = free_names in
  let without p names = List.filter (fun n -> not (List.mem n (pattern_names p))) names in
  match term with
  | Name x -> [x]
  | Library _ | Literal _ -> []
  | Apply (f, arguments) -> List.concat_map go (f :: arguments)
  | Infix (_, l, r) | Sequence (l, r) -> go l @ go r
  | Prefix (_, _, t) | Ascription (t, _) -> go t
  | Tuple parts | List parts -> List.concat_map go parts
  | If (a, b, c) | Subrange (a, b, c) | Bit_update (a, b, c) | Update (a, b, c) -> go a @ go b @ go c
  | Bit_read (a, b) -> go a @ go b
  | Subrange_update (a, b, c, d) -> List.concat_map go [a; b; c; d]
  | Interval (low, high, _) -> go low @ go high
  | Let (p, v, body) | Bind (p, v, body) -> go v @ without p (go body)
  | Case (scrutinee, arms) -> go scrutinee @ List.concat_map (fun (p, body) -> without p (go body)) arms
  | Lambda (parameters, body) -> List.fold_left (fun names p -> without p names) (go body) parameters

(* The precedences are those of the library's notation declarations, which
   tests/sail/test_sail_tables.ml checks this table against. *)
let operator symbol precedence associativity = { symbol; precedence; associativity }

let plus = operator "+" 8 Left

let minus = operator "-" 8 Left

let times = operator "⋅" 9 Left

let power = operator "^" 10 Right

let divide = operator "div" 9 Left

let fraction = operator "/" 9 Left

let modulo = operator "mod" 9 Left

let equal = operator "==" 6 Neither

let unequal = operator "≠?" 6 Neither

let less = operator "<?" 6 Neither

let less_equal = operator "≤?" 6 Neither

let conjunction = operator "&&" 4 Right

let disjunction = operator "||" 3 Right

let bit_and = operator "AND" 8 Left

let bit_or = operator "OR" 7 Left

let bit_xor = operator "XOR" 7 Left

let shift_left = operator "<<" 9 Left

let shift_right = operator ">>" 9 Left

let arithmetic_shift_right = operator ">>>" 9 Left

let concatenation = operator "∥" 8 Right

let list_append = operator "++" 7 Right

let composition = operator "∘" 9 Right

let sequencing = operator "≫" 7 Left

let atomic = 1001

let application = 1000

let rec pattern = function
  | Variable name -> name
  | Wildcard -> "_"
  | Literal_pattern text -> text
  | Tuple_pattern parts -> "(" ^ String.concat ", " (List.map pattern parts) ^ ")"
  | Constructor_pattern (name, []) -> name
  | List_nil_pattern -> Library.name "list nil"
  | List_cons_pattern (head, tail) when Library.has "list cons notation" ->
      argument_pattern head ^ " " ^ Library.name "list cons notation" ^ " " ^ argument_pattern tail
  | List_cons_pattern (head, tail) ->
      String.concat " " [Library.name "list cons"; argument_pattern head; argument_pattern tail]
  | Constructor_pattern (name, arguments) ->
      String.concat " " (name :: List.map argument_pattern arguments)
  | Alternatives [single] -> pattern single
  | Alternatives choices -> "(" ^ String.concat " | " (List.map pattern choices) ^ ")"

and argument_pattern = function
  | (Constructor_pattern (_, _ :: _) | List_cons_pattern _) as whole -> "(" ^ pattern whole ^ ")"
  | other -> pattern other

let precedence = function
  | Apply (Library role, _) when Option.is_some (Library.template role) -> atomic
  | Name _ | Library _ | Literal _ | Tuple _ | List _ | Ascription _ | Subrange _ | Subrange_update _ | Bit_read _ | Bit_update _
  | Update _ | Interval _ -> atomic
  | Apply _ -> application
  | Infix (op, _, _) -> op.precedence
  | Prefix (_, level, _) -> level
  | Sequence _ -> sequencing.precedence
  | If _ | Let _ | Bind _ | Case _ | Lambda _ -> 0

(* The levels of the two operands of an infix operator. An operand that is
   itself an infix of a different operator at the same precedence is
   parenthesised too, so that mixtures such as [a + b AND c] are never
   left to the reader's knowledge of the table, and so is any other infix
   operand of a bitwise operator, as in [(x >> m) OR (x << n)]. *)
let operand_levels op =
  match op.associativity with
  | Left -> (op.precedence, op.precedence + 1)
  | Right -> (op.precedence + 1, op.precedence)
  | Neither -> (op.precedence + 1, op.precedence + 1)

let operand_level op side operand =
  let left, right = operand_levels op in
  let level = if side = `Left then left else right in
  let bitwise = List.mem op.symbol [bit_and.symbol; bit_or.symbol; bit_xor.symbol] in
  match operand with
  | Infix (inner, _, _) when bitwise && inner.symbol <> op.symbol -> atomic
  | Infix (inner, _, _) when inner.precedence = op.precedence && inner.symbol <> op.symbol -> op.precedence + 1
  | _ -> level

(* The computation a [let ... ←] binds is an application or simpler. *)
let bound_level = sequencing.precedence + 1

(* The rest of a sequence [a ≫ b]. A [let], conditional or further
   sequence there extends to the end of the whole, and [≫] is
   associative, so a sequence of statements is written one statement to a
   line without brackets. *)
let rest_level = function
  | Sequence _ | Let _ | Bind _ | If _ | Case _ -> 0
  | _ -> sequencing.precedence + 1

(* A term whose last part extends as far to the right as it can, so that
   it is bracketed before a further [≫]. *)
let rec open_ended = function
  | Sequence (_, rest) -> open_ended rest
  | Let _ | Bind _ | If _ | Case _ | Lambda _ -> true
  | _ -> false

let first_level first = if open_ended first then atomic else sequencing.precedence

(* The pieces of the notation template of a role applied to [arguments],
   which must fill its slots. *)
let template_pieces role arguments =
  let pieces = Option.get (Library.template role) in
  if List.length pieces <> List.length arguments + 1 then
    failwith (Printf.sprintf "the role %s is written with the notation template %s of %d argument slots, \
                              but is applied to %d arguments"
                role (Library.text role) (List.length pieces - 1) (List.length arguments));
  pieces

(* The width of a text in characters: its UTF-8 code points, each of
   which the library's fonts show one column wide. *)
let length text =
  let count = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr count) text;
  !count

let line_width = 100

let fill_words ?(width = line_width) ~first ~margin words =
  let lines = ref [] and current = ref first and empty = ref true in
  List.iter (fun word ->
    if (not !empty) && length !current + 1 + length word > width then begin
      lines := !current :: !lines;
      current := margin;
      empty := true
    end;
    current := !current ^ (if !empty then "" else " ") ^ word;
    empty := false) words;
  List.rev (!current :: !lines)

(* The type [t] split after its outermost arrows and class constraint,
   outside brackets: [a → (b → c) → d] is [a →], [(b → c) →] and [d]. *)
let arrow_pieces t =
  let n = String.length t in
  let pieces = ref [] and start = ref 0 and depth = ref 0 and i = ref 0 in
  let at k text = k + String.length text <= n && String.sub t k (String.length text) = text in
  while !i < n do
    (match t.[!i] with
     | '(' | '[' -> incr depth
     | ')' | ']' -> decr depth
     | _ -> ());
    (match List.find_opt (at !i) [" → "; " ⇒ "] with
     | Some arrow when !depth = 0 ->
         let finish = !i + String.length arrow - 1 in
         pieces := String.sub t !start (finish - !start) :: !pieces;
         start := finish + 1;
         i := finish + 1
     | _ -> incr i)
  done;
  List.rev (String.sub t !start (n - !start) :: !pieces)

let declaration_head ?(width = line_width) keyword name t =
  let head = keyword ^ " " ^ name ^ " :" in
  if length head + 1 + length t + length " where" <= width then head ^ " " ^ t ^ " where\n"
  else
    let pieces = arrow_pieces t in
    let last = List.length pieces - 1 in
    let words = List.mapi (fun index piece -> if index = last then piece ^ " where" else piece) pieces in
    String.concat "\n" (head :: fill_words ~width ~first:"    " ~margin:"    " words) ^ "\n"

(* One-line text written into a buffer, which gives up as soon as the
   text is wider than [limit] columns, so that whether a large term fits
   on a line is decided after reading no more of it than the line holds.
   Writing into one buffer also keeps the text of a long term linear in
   its length, where joining the texts of its parts would copy each
   statement of a long sequence once for every statement before it. *)
exception Too_wide

type writer = { buffer : Buffer.t; limit : int; mutable columns : int }

let emit w text =
  w.columns <- w.columns + length text;
  if w.columns > w.limit then raise Too_wide;
  Buffer.add_string w.buffer text

let rec write ?(level = 0) w term =
  if precedence term < level then (emit w "("; write_body w term; emit w ")") else write_body w term

and write_body w term =
  let each separator write_one parts =
    List.iteri (fun i part -> if i > 0 then emit w separator; write_one part) parts in
  match term with
  | Name name -> emit w name
  | Library role -> emit w (Library.name role)
  | Literal text -> emit w text
  | Apply (Library role, arguments) when Option.is_some (Library.template role) ->
      let pieces = template_pieces role arguments in
      emit w (List.hd pieces);
      List.iter2 (fun argument piece -> write w argument; emit w piece) arguments (List.tl pieces)
  | Apply (head, arguments) ->
      write ~level:application w head;
      List.iter (fun a -> emit w " "; write ~level:atomic w a) arguments
  | Infix (op, left, right) ->
      write ~level:(operand_level op `Left left) w left;
      emit w (" " ^ op.symbol ^ " ");
      write ~level:(operand_level op `Right right) w right
  | Prefix (symbol, level, operand) -> emit w (symbol ^ " "); write ~level w operand
  | Tuple parts -> emit w "("; each ", " (write w) parts; emit w ")"
  | List parts -> emit w "["; each "; " (write w) parts; emit w "]"
  | If (condition, yes, no) ->
      emit w "if "; write w condition; emit w " then "; write w yes; emit w " else "; write w no
  | Let (bound, value, body) ->
      emit w ("let " ^ pattern bound ^ " = "); write ~level:1 w value; emit w " in "; write w body
  | Bind (bound, value, body) ->
      emit w ("let " ^ pattern bound ^ " ← "); write ~level:bound_level w value; emit w " in "; write w body
  | Sequence (first, rest) ->
      write ~level:(first_level first) w first; emit w " ≫ "; write ~level:(rest_level rest) w rest
  | Case (scrutinee, arms) ->
      emit w "case "; write w scrutinee; emit w " of ";
      each " | " (fun (p, body) -> emit w (pattern p ^ " ⇒ "); write ~level:1 w body) arms
  | Ascription (inner, typ) -> emit w "("; write w inner; emit w (" : " ^ typ ^ ")")
  | Subrange (word, high, low) ->
      write ~level:atomic w word; emit w "["; write w high; emit w " : "; write w low; emit w "]"
  | Subrange_update (word, high, low, value) ->
      write ~level:atomic w word; emit w "["; write w high; emit w " : "; write w low; emit w " := "; write w value;
      emit w "]"
  | Bit_read (word, index) -> write ~level:atomic w word; emit w "["; write w index; emit w "]"
  | Bit_update (word, index, value) ->
      write ~level:atomic w word; emit w "["; write w index; emit w " := "; write w value; emit w "]"
  | Update (f, index, value) ->
      write ~level:atomic w f; emit w "("; write w index; emit w " := "; write w value; emit w ")"
  | Lambda (parameters, body) ->
      emit w ("λ" ^ String.concat " " (List.map argument_pattern parameters) ^ ". "); write w body
  | Interval (low, high, closed) ->
      emit w "["; write w low; emit w (if closed then " .. " else " ..< "); write w high; emit w "]"

let flat_within limit ?level term =
  let w = { buffer = Buffer.create 128; limit; columns = 0 } in
  match write ?level w term with
  | () -> if w.columns <= limit then Some (Buffer.contents w.buffer) else None
  | exception Too_wide -> None

let flat ?level term = Option.get (flat_within max_int ?level term)

let spaces n = String.make n ' '

(* Append [suffix] to the last of [lines]. *)
let close lines suffix =
  match List.rev lines with
  | [] -> [suffix]
  | last :: earlier -> List.rev ((last ^ suffix) :: earlier)

let rec layout ?(width = line_width) ?(level = 0) ~column term =
  match flat_within (width - column) ~level term with
  | Some text -> [text]
  | None when precedence term < level ->
      closed ~width ~column ~suffix:")" (fun width -> open_with "(" (layout_body ~width ~column:(column + 1) term))
  | None -> layout_body ~width ~column term

and open_with prefix = function
  | [] -> [prefix]
  | first :: rest -> (prefix ^ first) :: rest

(* The lines [lay width] of a term that starts at [column] and ends in
   [suffix], which counts in the fit of its last line: a term whose last
   line fills the width is laid out again in the width that is left. *)
and closed ~width ~column ~suffix lay =
  let lines = lay width in
  match List.rev lines with
  | last :: earlier ->
      let used = length last + (if earlier = [] then column else 0) in
      if used <= width && used + length suffix > width then close (lay (width - length suffix)) suffix
      else close lines suffix
  | [] -> close lines suffix

(* A term that does not fit on its line, broken at its outermost
   construct. *)
and layout_body ~width ~column term =
  let indent = spaces column in
  match term with
  | Let (bound, value, body) | Bind (bound, value, body) ->
      let arrow, level = match term with Bind _ -> (" ←", bound_level) | _ -> (" =", 1) in
      let head = "let " ^ pattern bound ^ arrow in
      let binding =
        match flat_within (width - column - length head - 4) ~level value with
        | Some text -> [head ^ " " ^ text ^ " in"]
        | None -> (
            match value with
            | If _ | Case _ | Let _ | Bind _ | Sequence _ ->
                (* A compound value goes on the lines below, two columns in. *)
                head :: closed ~width ~column:0 ~suffix:" in" (fun width -> indented ~width ~level ~column:(column + 2) value)
            | _ when column + length head + 1 > width / 3 ->
                (* So does a value that does not fit after a binding
                   ending past a third of the line, which would otherwise
                   be broken against the right margin, as a loop's is
                   after the tuple of the variables it carries. *)
                head :: closed ~width ~column:0 ~suffix:" in" (fun width -> indented ~width ~level ~column:(column + 2) value)
            | _ ->
                closed ~width ~column ~suffix:" in" (fun width ->
                  open_with (head ^ " ") (layout ~width ~level ~column:(column + length head + 1) value))) in
      binding @ indented ~width ~column body
  | Sequence (first, rest) ->
      let first_lines = closed ~width ~column ~suffix:" ≫" (fun width -> layout ~width ~level:(first_level first) ~column first) in
      first_lines @ indented ~width ~level:(rest_level rest) ~column rest
  | If (condition, yes, no) ->
      (* A test is laid out with the [then] that closes it in the width. *)
      let test column = closed ~width ~column ~suffix:" then" (fun width -> layout ~width ~column condition) in
      let opening = open_with "if " (test (column + 3)) in
      let branch t = indented ~width ~column:(column + 2) t in
      let rec otherwise = function
        | If (condition, yes, no) ->
            let test = closed ~width ~column:(column + 8) ~suffix:" then" (fun width ->
                layout ~width ~column:(column + 8) condition) in
            open_with (indent ^ "else if ") test @ branch yes @ otherwise no
        | final -> (indent ^ "else") :: branch final in
      opening @ branch yes @ otherwise no
  | Case (scrutinee, arms) ->
      let head = close (open_with "case " (layout ~width ~column:(column + 5) scrutinee)) " of" in
      let count = List.length arms in
      let literal_choices = List.for_all (function Literal_pattern _, _ | Wildcard, _ -> true | _ -> false) arms in
      let rec returns_value = function
        | Bind (_, _, body) | Let (_, _, body) -> returns_value body
        | Apply (Library "pure", [_]) -> true
        | _ -> false in
      let arm index (p, body) =
        let start = pattern p ^ " ⇒ " in
        (* A final default of a scalar dispatch may leave its binding open:
           it ends in a value, with no branch separator after it. *)
        let level = match p, body with
          | Wildcard, (Bind _ | Let _) when index + 1 = count && literal_choices && returns_value body -> 0
          | _ -> 1 in
        let lines =
          if Option.is_some (flat_within (width - column - 2 - length start) ~level body)
             || column + 2 + length start <= width / 2
          then open_with (spaces (column + 2) ^ start) (layout ~width ~level ~column:(column + 2 + length start) body)
          else
            (* A long pattern goes on lines of its own, its body on the
               lines below, two columns further in. *)
            close (pattern_lines ~width ~column:(column + 2) p) " ⇒"
            @ indented ~width ~level ~column:(column + 4) body in
        if index + 1 < count then close lines " |" else lines in
      head @ List.concat (List.mapi arm arms)
  | Apply (Library role, arguments) when Option.is_some (Library.template role) ->
      (* A notation template broken over lines: each argument after the
         first on a line of its own, in line with the first, the text that
         follows an argument closing its line. *)
      let pieces = template_pieces role arguments in
      let opening = List.hd pieces in
      let inner = column + length opening in
      let count = List.length arguments in
      let rec trailing text =
        let n = String.length text in
        if n > 0 && text.[n - 1] = ' ' then trailing (String.sub text 0 (n - 1)) else text in
      let part index (argument, piece) =
        let suffix = if index + 1 < count then trailing piece else piece in
        let lines = closed ~width ~column:inner ~suffix (fun width -> layout ~width ~column:inner argument) in
        open_with (if index = 0 then opening else spaces inner) lines in
      List.concat (List.mapi part (List.combine arguments (List.tl pieces)))
  | Apply (head, arguments) ->
      let first = flat ~level:application head in
      fill ~width ~column first (List.map (fun a -> (a, atomic)) arguments)
  | Infix (op, _, _) ->
      (* A chain of one associative operator is broken after each
         occurrence, its later operands two columns in. *)
      let rec operands = function
        | Infix (inner, l, r) when inner.symbol = op.symbol && op.associativity = Right -> l :: operands r
        | other -> [other] in
      let rec left_operands = function
        | Infix (inner, l, r) when inner.symbol = op.symbol && op.associativity = Left -> left_operands l @ [r]
        | other -> [other] in
      let parts = match op.associativity with Right -> operands term | Left -> left_operands term | Neither ->
        (match term with Infix (_, l, r) -> [l; r] | _ -> [term]) in
      let count = List.length parts in
      let level index part =
        match op.associativity with
        | Right -> if index + 1 < count then operand_level op `Left part else operand_level op `Right part
        | Left -> if index = 0 then operand_level op `Left part else operand_level op `Right part
        | Neither -> operand_level op `Left part in
      let piece index part =
        let start = if index = 0 then column else column + 2 in
        let lines = layout ~width ~level:(level index part) ~column:start part in
        let lines = if index = 0 then lines else open_with (spaces start) lines in
        if index + 1 < count then close lines (" " ^ op.symbol) else lines in
      List.concat (List.mapi piece parts)
  | Tuple parts ->
      let count = List.length parts in
      closed ~width ~column ~suffix:")" (fun width ->
        let part index t =
          let lines = layout ~width ~column:(column + 1) t in
          let lines = if index = 0 then lines else open_with (spaces (column + 1)) lines in
          if index + 1 < count then close lines "," else lines in
        open_with "(" (List.concat (List.mapi part parts)))
  | List parts ->
      let inner = column + 1 in
      let rec rows earlier line used = function
        | [] -> List.rev (line :: earlier)
        | item :: rest ->
            let separator = if line = "[" then "" else " " in
            let suffix = if rest = [] then "]" else ";" in
            let item_width = width - length suffix in
            match flat_within (item_width - used - length separator) item with
            | Some text ->
                let line = line ^ separator ^ text ^ suffix in
                rows earlier line (used + length separator + length text + length suffix) rest
            | None ->
                let lines = close (indented ~width:item_width ~column:inner item) suffix in
                let earlier = line :: earlier in
                match List.rev lines with
                | last :: first -> rows (first @ earlier) last (length last) rest
                | [] -> rows earlier (spaces inner) inner rest in
      rows [] "[" inner parts
  | Ascription (inner, typ) ->
      closed ~width ~column ~suffix:(" : " ^ typ ^ ")") (fun width -> open_with "(" (layout ~width ~column:(column + 1) inner))
  | Prefix (symbol, level, operand) ->
      open_with (symbol ^ " ") (layout ~width ~level ~column:(column + length symbol + 1) operand)
  | Lambda (parameters, body) ->
      let head = "λ" ^ String.concat " " (List.map argument_pattern parameters) ^ "." in
      head :: indented ~width ~column:(column + 2) body
  | Subrange_update (word, high, low, value) ->
      updating ~width ~column (flat ~level:atomic word ^ "[" ^ flat high ^ " : " ^ flat low ^ " :=") "]" value
  | Bit_update (word, index, value) ->
      updating ~width ~column (flat ~level:atomic word ^ "[" ^ flat index ^ " :=") "]" value
  | Update (f, index, value) -> updating ~width ~column (flat ~level:atomic f ^ "(" ^ flat index ^ " :=") ")" value
  | Name _ | Library _ | Literal _ | Subrange _ | Bit_read _ | Interval _ -> [flat term]

(* An update [x[i := v]] that does not fit on its line, broken after its
   [:=]: the value follows on the same line when that starts within the
   first third of the line, as a binding's value does, and otherwise goes
   on the lines below, two columns in; the closing bracket ends it. *)
and updating ~width ~column head closer value =
  if column + length head + 1 <= width / 3 then
    closed ~width ~column ~suffix:closer (fun width ->
      open_with (head ^ " ") (layout ~width ~column:(column + length head + 1) value))
  else head :: closed ~width ~column:0 ~suffix:closer (fun width -> indented ~width ~column:(column + 2) value)

(* A pattern on lines of its own, starting at [column]: alternatives that
   do not fit are continued on further lines inside their parenthesis. *)
and pattern_lines ~width ~column p =
  match p with
  | Alternatives (_ :: _ :: _ as choices) when column + length (pattern p) > width ->
      let inner = column + 1 in
      let rec go lines current = function
        | [] -> List.rev (current :: lines)
        | choice :: rest ->
            let text = pattern choice in
            let last = rest = [] in
            let piece = if last then text ^ ")" else text ^ " |" in
            if length current + 1 + length piece <= width then go lines (current ^ " " ^ piece) rest
            else go (current :: lines) (spaces inner ^ piece) rest in
      (match choices with
       | first :: rest -> go [] (spaces column ^ "(" ^ pattern first ^ " |") rest
       | [] -> [])
  | _ -> [spaces column ^ pattern p]

(* A term on lines of its own, starting at [column]. *)
and indented ~width ?(level = 0) ~column term =
  (* Parentheses keep deeply nested terms unambiguous. Restart indentation
     when the nesting reaches the margin so it does not grow with each
     decoder alternative. *)
  let column = if column >= width then max 0 (width / 2) else column in
  open_with (spaces column) (layout ~width ~level ~column term)

(* An application broken over lines: as many arguments as fit on each
   line, later lines two columns further in than the head. *)
and fill ~width ~column first arguments =
  let inner = column + 2 in
  let rec go lines current current_column = function
    | [] -> List.rev (current :: lines)
    | (argument, level) :: rest ->
        (match flat_within (width - current_column - 1) ~level argument with
         | Some text -> go lines (current ^ " " ^ text) (current_column + 1 + length text) rest
         | None ->
             (match flat_within (width - inner) ~level argument with
              | Some text -> go (current :: lines) (spaces inner ^ text) (inner + length text) rest
              | None ->
                  let broken = open_with (spaces inner) (layout ~width ~level ~column:inner argument) in
                  (match List.rev broken with
                   | last :: earlier -> go (List.rev_append (List.rev earlier) (current :: lines)) last (length last) rest
                   | [] -> go lines current current_column rest))) in
  go [] first (column + length first) arguments

let libraries term =
  let rec go found = function
    | Library role -> role :: found
    | Name _ | Literal _ -> found
    | Apply (f, arguments) -> List.fold_left go (go found f) arguments
    | Sequence (l, r) -> go (go ("sequence" :: found) l) r
    | Bind (_, l, r) -> go (go ("bind" :: found) l) r
    | Infix (_, l, r) | Let (_, l, r) -> go (go found l) r
    | Interval (l, r, closed) -> go (go ((if closed then "closed interval" else "interval") :: found) l) r
    | Prefix (_, _, t) | Ascription (t, _) | Lambda (_, t) -> go found t
    | Tuple ts | List ts -> List.fold_left go found ts
    | If (c, y, n) -> go (go (go ("conditional" :: found) c) y) n
    | Subrange (c, y, n) | Bit_update (c, y, n) | Update (c, y, n) -> go (go (go found c) y) n
    | Subrange_update (a, b, c, d) -> List.fold_left go found [a; b; c; d]
    | Bit_read (a, b) -> go (go found a) b
    | Case (scrutinee, arms) -> List.fold_left (fun found (_, t) -> go found t) (go found scrutinee) arms in
  List.sort_uniq compare (go [] term)


let iter_references ~name ~ascription term =
  let rec visit = function
    | Name symbol -> name symbol
    | Library _ | Literal _ -> ()
    | Apply (f, arguments) -> visit f; List.iter visit arguments
    | Infix (_, left, right) | Let (_, left, right) | Bind (_, left, right)
    | Sequence (left, right) | Interval (left, right, _) | Bit_read (left, right) ->
        visit left; visit right
    | Prefix (_, _, term) | Lambda (_, term) -> visit term
    | Ascription (term, typ) -> ascription typ; visit term
    | Tuple items | List items -> List.iter visit items
    | If (condition, yes, no) | Subrange (condition, yes, no)
    | Bit_update (condition, yes, no) | Update (condition, yes, no) ->
        visit condition; visit yes; visit no
    | Subrange_update (word, high, low, update) -> visit word; visit high; visit low; visit update
    | Case (scrutinee, arms) -> visit scrutinee; List.iter (fun (_, term) -> visit term) arms in
  visit term
