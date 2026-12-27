[@@@warning "+4"]

(** Notation availability hints; see the interface. *)

let written (occurrence : Parser.occurrence) = match occurrence.kind with
  | Application _ | Lambda _ | Notated _ | Qualified _ -> true
  | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ | Parentheses _ -> false

let attempts = 256

let within (outer : Source.range) (inner : Source.range) =
  Source.identity outer.source = Source.identity inner.source && outer.start <= inner.start && inner.stop <= outer.stop

(* Whether text written in the term's place reads there as the term: the
   whole source so rewritten reads, and reads it as the term wherever it
   does. *)
let reads (written : Parser.written) text =
  match Lazy.force written.elaborated with
  | None -> false
  | Some term -> match written.rewritten text with
    | [] -> false
    | terms -> List.for_all (Dictionary.equal_up_to_coherence written.syntax term) terms

(* The display as written in the term's place, parenthesised if only so
   does it read there as the term. *)
let in_place (written : Parser.written) candidates = List.find_opt (reads written) candidates

(* Whether the text is one group, its first parenthesis closed by its last,
   as [(a ∧ b)] is and [(a) ∧ (b)] is not. *)
let parenthesised text =
  let last = String.length text - 1 in
  let rec closes depth i =
    if i > last then false
    else match text.[i] with
      | '(' -> closes (depth + 1) (i + 1)
      | ')' -> if depth = 1 then i = last else closes (depth - 1) (i + 1)
      | _ -> closes depth (i + 1) in
  last >= 1 && text.[0] = '(' && closes 0 0

(* The display's spellings to try in the term's place: the grouping the
   source gave it first, so that a hint changes the notation only and
   leaves to the parenthesis hints whether the parentheses are needed. *)
let groupings (written : Parser.written) display =
  let parenthesised = parenthesised (Source.slice written.place) in
  if parenthesised then ["(" ^ display ^ ")"; display] else [display; "(" ^ display ^ ")"]

(* A display with the variables that stand for abbreviations spelled as the
   source spells those. The display is lexed with the spellings of the
   notation it was read under, as the source was, so that a literal of the
   notation is one token there. *)
let spelled (written : Parser.written) abbreviations display =
  if abbreviations = [] then display else
  let symbols = Math_syntax.lexicon_symbols (Math_syntax.lexicon written.syntax.notation) in
  let source = Source.make ~uri:"memory:///display.grd" ~version:0 display in
  let written, last = Array.fold_left (fun (written, from) (token : Lexer.token) ->
      match List.assoc_opt (Lexer.spelling token) abbreviations with
      | Some spelling ->
          written ^ String.sub display from (token.range.start - from) ^ spelling, token.range.stop
      | None -> written, from) ("", 0) (Lexer.scan ~symbols (Source.whole source)) in
  written ^ String.sub display last (String.length display - last)

let information place code message =
  Diagnostic.information ~code ~phase:Diagnostic.Elaboration place message

let line_limit = 120

let blank = function ' ' | '\t' | '\n' | '\r' -> true | _ -> false

let breaks text = String.exists (function '\n' | '\r' -> true | _ -> false) text

(* Characters, not bytes, as the style advice counts a line. *)
let characters line = String.fold_left (fun count c -> if Char.code c land 0xC0 = 0x80 then count else count + 1) 0 line

let indentation line =
  let rec count i = if i < String.length line && line.[i] = ' ' then count (i + 1) else i in
  count 0

(* The tokens of a text, lexed with the spellings of the notation the term
   was read under; [None] where it does not lex. *)
let tokens (written : Parser.written) range =
  let symbols = Math_syntax.lexicon_symbols (Math_syntax.lexicon written.syntax.notation) in
  match Lexer.scan ~symbols range with
  | tokens -> Some tokens
  | exception Lexer.Error _ -> None

(* The display written with the line breaks of the term's own text, where
   that spans lines: the tokens the term and the display share at each end
   are kept as written, with the blanks between them, and only those
   between are replaced by the display's, keeping a line break written on
   either side of them. So a bounded quantifier written for
   [∀x. a ≤ x ⇒] at the end of a line ends that line, and the term's later
   lines stay as they were. *)
let with_lines (written : Parser.written) display =
  let source_text = Source.slice written.place in
  if not (breaks source_text) then display else
  let shown = Source.make ~uri:"memory:///display.grd" ~version:0 display in
  match tokens written written.place, tokens written (Source.whole shown) with
  | Some old, Some fresh when Array.length old > 0 && Array.length fresh > 0 ->
      let same i j = String.equal (Lexer.spelling old.(i)) (Lexer.spelling fresh.(j)) in
      let olds = Array.length old and freshes = Array.length fresh in
      let rec prefix k = if k < olds && k < freshes && same k k then prefix (k + 1) else k in
      let p = prefix 0 in
      let rec suffix k =
        if k < olds - p && k < freshes - p && same (olds - 1 - k) (freshes - 1 - k) then suffix (k + 1) else k in
      let s = suffix 0 in
      let offset = written.place.start in
      (* Offsets within the term's text and within the display. *)
      let old_start = if p > 0 then old.(p - 1).range.stop - offset else 0
      and old_stop = if s > 0 then old.(olds - s).range.start - offset else String.length source_text
      and fresh_start = if p > 0 then fresh.(p - 1).range.stop else 0
      and fresh_stop = if s > 0 then fresh.(freshes - s).range.start else String.length display in
      (* A span as its leading blanks, its core and its trailing blanks; a
         span of blanks alone leads with them. *)
      let split text =
        let n = String.length text in
        let rec lead i = if i < n && blank text.[i] then lead (i + 1) else i in
        let rec trail i = if i > 0 && blank text.[i - 1] then trail (i - 1) else i in
        let l = lead 0 in
        if l = n then text, "", "" else
        let t = trail n in
        String.sub text 0 l, String.sub text l (t - l), String.sub text t (n - t) in
      let old_lead, _, old_trail = split (String.sub source_text old_start (old_stop - old_start))
      and fresh_lead, fresh_core, fresh_trail = split (String.sub display fresh_start (fresh_stop - fresh_start)) in
      let middle =
        if fresh_core = "" then (if breaks old_trail then old_trail else if breaks old_lead then old_lead else fresh_lead)
        else (if breaks old_lead then old_lead else fresh_lead) ^ fresh_core
             ^ (if breaks old_trail then old_trail else fresh_trail) in
      String.sub source_text 0 old_start ^ middle
      ^ String.sub source_text old_stop (String.length source_text - old_stop)
  | _ -> display

(* The source from the start of the first line of [range] to the end of
   its last, with [text] written in place of the range: the text before the
   range on its first line, [text] and the text after it on its last. *)
let lines_with (range : Source.range) text =
  let source = Source.text range.source in
  let rec back i = if i > 0 && source.[i - 1] <> '\n' then back (i - 1) else i in
  let rec forth i = if i < String.length source && source.[i] <> '\n' then forth (i + 1) else i in
  let first = back range.start and last = forth range.stop in
  String.sub source first (range.start - first), text, String.sub source range.stop (last - range.stop)

(* The longest line, in characters, that [text] in place of [range] writes. *)
let longest_with range text =
  let before, text, after = lines_with range text in
  List.fold_left (fun longest line -> max longest (characters line)) 0 (String.split_on_char '\n' (before ^ text ^ after))

(* The most characters a line written in place of [range] may have: the
   limit, or the longest line already there. *)
let allowed (range : Source.range) = max line_limit (longest_with range (Source.slice range))

(* [text] in the term's place broken at blanks within it, so that no line
   it writes is over the line limit: a line of the term's first broken
   continues at the indentation of the term's next line where that is
   deeper, and otherwise four columns deeper; a continuation line broken
   continues at its own indentation. A line already as long where the
   range is sets the limit instead. [None] where no blank so breaks it. *)
let wrapped (range : Source.range) text =
  let before, _, after = lines_with range text in
  let limit = allowed range in
  let rec wrap text rounds =
    let whole = before ^ text ^ after in
    let lines = String.split_on_char '\n' whole in
    match List.find_index (fun line -> characters line > limit) lines with
    | None -> Some text
    | Some _ when rounds = 0 -> None
    | Some index ->
        let line_start = List.fold_left (fun start line -> start + String.length line + 1) 0 (List.filteri (fun i _ -> i < index) lines) in
        let line = List.nth lines index in
        let own = indentation line in
        let indent = if index > 0 then own else match List.nth_opt lines 1 with
          | Some next when indentation next > own && String.trim next <> "" -> indentation next
          | Some _ | None -> own + 4 in
        let low = max (String.length before) (line_start + own + 1)
        and high = String.length before + String.length text in
        let line_end = line_start + String.length line in
        (* Whether what a break at [i] moves to the next line is more than
           one word, as an operator left alone on a line is not. *)
        let several i = String.contains (String.trim (String.sub whole (i + 1) (line_end - i - 1))) ' ' in
        (* The last blank of the text on that line at which the line fits,
           moving more than one word if a blank can. *)
        let rec candidate ~moving i =
          if i < low then None
          else if i < high && whole.[i] = ' ' && i > 0 && not (blank whole.[i - 1])
                  && characters (String.sub whole line_start (i - line_start)) <= line_limit && moving i then Some i
          else candidate ~moving (i - 1) in
        let last = min (high - 1) (line_end - 1) in
        match Option.fold ~none:(candidate ~moving:(fun _ -> true) last) ~some:Option.some
                (candidate ~moving:several last) with
        | None -> None
        | Some at ->
            let rec stop i = if i < high && whole.[i] = ' ' then stop (i + 1) else i in
            let resume = stop at in
            let local = at - String.length before and resumed = resume - String.length before in
            wrap (String.sub text 0 local ^ "\n" ^ String.make indent ' '
                  ^ String.sub text resumed (String.length text - resumed)) (rounds - 1) in
  wrap text 16

(* The text a fix writes for the display in the term's place: the display
   with the term's line breaks ({!with_lines}), broken further where a line
   it writes would be over the limit ({!wrapped}), and read again in place
   where that changed its line breaks, since a step's word that begins a
   line begins a step. [None] where no such text reads as the term or
   keeps within the limit. *)
let fix_text (written : Parser.written) display =
  let candidate = with_lines written display in
  let fits text = longest_with written.place text <= allowed written.place in
  let read text = String.equal text display || reads written text in
  if fits candidate && read candidate then Some candidate
  else
    match wrapped written.place candidate with
    | Some text when read text -> Some text
    | Some _ | None -> None

(* A hint whose fix writes [text] in the term's place, with the term's own
   line breaks and within the line limit ({!fix_text}); a hint whose text
   would not keep within it has no fix. *)
let replaced (written : Parser.written) text hint =
  match fix_text written text with
  | Some replacement ->
      {hint with Diagnostic.suggestions = [{title = "Write " ^ text; edits = [{range = written.place; replacement}]}]}
  | None -> hint

let application_hint constant (written : Parser.written) =
  Option.bind (Lazy.force written.displayed) (fun (term, abbreviations) ->
      Option.bind (Printer.available_notation (Printer.options written.syntax) written.namespace term)
        (fun ((notation : Mixfix.t), display) ->
           Option.map (fun text ->
               replaced written text (information written.place Diagnostic.Notation_available
                 (Printf.sprintf "write %s with the notation %s rather than applying %s by name"
                    (Syntax_error.quoted text) (Ident.to_string notation.name) (Ident.basename (Ident.of_string constant)))))
             (in_place written (groupings written (spelled written abbreviations display)))))

(* The lambda as written, within no parentheses and its blanks collapsed,
   where it is short. *)
let lambda_text (written : Parser.written) =
  let collapse text = String.split_on_char ' ' (String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) text)
    |> List.filter (( <> ) "") |> String.concat " " in
  let rec unwrapped text =
    if String.length text >= 2 && text.[0] = '(' && text.[String.length text - 1] = ')'
    then unwrapped (collapse (String.sub text 1 (String.length text - 2))) else text in
  let text = unwrapped (collapse (Source.slice written.place)) in
  if String.length text <= 60 then Some text else None

let lambda_hint (written : Parser.written) =
  Option.bind (Lazy.force written.displayed) (fun (term, abbreviations) ->
      Option.bind (Printer.available_section (Printer.options written.syntax) written.namespace term)
        (fun display ->
           Option.map (fun text ->
               replaced written text (information written.place Diagnostic.Notation_available
                 (Printf.sprintf "write %s as a placeholder section rather than %s" (Syntax_error.quoted text)
                    (match lambda_text written with
                     | Some lambda -> "the lambda " ^ Syntax_error.quoted lambda
                     | None -> "a lambda"))))
             (in_place written [spelled written abbreviations display])))

(* Whether the term a lambda elaborated to is one the display writes as a
   section, which only is then displayed and read again. *)
let sectioned (written : Parser.written) =
  match Lazy.force written.displayed with
  | Some (term, _) -> Printer.prints_as_section (Printer.options written.syntax) written.namespace term
  | None -> false

(* A term written with one notation that the display writes with another,
   which writes more of its constants, where the display reads in its place
   as the same term. The fix replaces the term's text with the display,
   within the parentheses the source gave it where it read so. *)
let notated_hint (written_with : Mixfix.t) (written : Parser.written) =
  Option.bind (Lazy.force written.displayed) (fun (term, abbreviations) ->
      Option.bind (Printer.available_notation (Printer.options written.syntax) written.namespace term)
        (fun ((notation : Mixfix.t), display) ->
           if Mixfix.template_constants notation <= Mixfix.template_constants written_with then None
           else
             Option.map (fun text ->
                 replaced written text (information written.place Diagnostic.Notation_available
                     (Printf.sprintf "write %s with the notation %s, which writes more of the term than %s"
                        (Syntax_error.quoted text) (Ident.to_string notation.name)
                        (Ident.to_string written_with.name))))
               (in_place written (groupings written (spelled written abbreviations display)))))

(* A constant written with a qualified name that a shorter spelling, which
   the scope resolves to the same constant and which is no literal of the
   notation in scope, writes where it reads in the name's place as the
   same term: binders and local names that would capture it, and
   ambiguity, fail that reading. *)
let qualified_hint constant (written : Parser.written) =
  let syntax = written.syntax in
  let exists key = Term_alias.mem key syntax.aliases || Option.is_some (Kernel.constant_type_opt syntax.signature key) in
  let notation = Notation.in_scope written.namespace syntax.notation in
  let as_written = Source.slice written.place in
  match Ident.of_string_opt constant with
  | None -> None
  | Some name ->
      let short = Ident.to_string (Namespace.shorten written.namespace ~exists name) in
      if String.length short >= String.length as_written || Notation.is_literal notation short then None
      else
        Option.map (fun text ->
            replaced written text (information written.place Diagnostic.Name_shorter
              (Printf.sprintf "write %s, which names the same constant here, rather than %s"
                 (Syntax_error.quoted text) (Syntax_error.quoted as_written))))
          (in_place written [short])

(* A fact cited by a qualified name that a shorter spelling, which the
   citation resolves to the same fact and no local fact takes, writes. *)
let fact_hint (place : Source.range) shorter =
  Option.map (fun short ->
      let as_written = Source.slice place in
      {(information place Diagnostic.Name_shorter
          (Printf.sprintf "write %s, which names the same fact here, rather than %s"
             (Syntax_error.quoted short) (Syntax_error.quoted as_written)))
       with suggestions = [{title = "Write " ^ short; edits = [{range = place; replacement = short}]}]}) (shorter ())

type candidate = Applied of string * Parser.written | Abstracted of Parser.written | Notated of Mixfix.t * Parser.written
  | Named of string * Parser.written | Cited of Source.range * (unit -> string option)

let candidate_hint = function
  | Applied (constant, written) -> application_hint constant written
  | Abstracted written -> lambda_hint written
  | Notated (notation, written) -> notated_hint notation written
  | Named (constant, written) -> qualified_hint constant written
  | Cited (place, shorter) -> fact_hint place shorter

let hints occurrences =
  (* The applications of one spine begin where its head does; the widest is
     the whole spine. A lambda is one term, whichever way it is read. *)
  let widest = Hashtbl.create 16 in
  let note (occurrence : Parser.occurrence) candidate =
    let key = Source.identity occurrence.range.source, occurrence.range.start,
              (match candidate with Applied _ -> 0 | Abstracted _ -> 1 | Notated _ -> 2 | Named _ | Cited _ -> 3) in
    match Hashtbl.find_opt widest key, candidate with
    | Some ((range : Source.range), Cited (place, earlier)), Cited (_, later) when range.stop = occurrence.range.stop ->
        (* A fact cited again, as a method's arguments are on each goal, is
           written shorter only by a spelling every citation allows, since
           each goal may have local facts of its own. *)
        let agreed () = match earlier (), later () with
          | Some short, Some other when String.equal short other -> Some short
          | (Some _ | None), _ -> None in
        Hashtbl.replace widest key (range, Cited (place, agreed))
    | Some ((range : Source.range), (Applied _ | Abstracted _ | Notated _ | Named _ | Cited _)),
      (Applied _ | Abstracted _ | Notated _ | Named _ | Cited _) when occurrence.range.stop <= range.stop -> ()
    | (Some _ | None), (Applied _ | Abstracted _ | Notated _ | Named _ | Cited _) ->
        Hashtbl.replace widest key (occurrence.range, candidate) in
  List.iter (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
      | Application (constant, written) -> note occurrence (Applied (constant, written))
      | Lambda written -> note occurrence (Abstracted written)
      | Notated (notation, written) -> note occurrence (Notated (notation, written))
      | Qualified (constant, Constant_name written) -> note occurrence (Named (constant, written))
      | Qualified (_, Fact_name shorter) -> note occurrence (Cited (occurrence.range, shorter))
      | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ | Parentheses _ -> ()) occurrences;
  let size (range : Source.range) = range.stop - range.start in
  let candidates = Hashtbl.fold (fun _ candidate found -> candidate :: found) widest []
    |> List.sort (fun ((left : Source.range), _) ((right : Source.range), _) ->
        compare (- size left, left.start) (- size right, right.start)) in
  (* A display charges no search, so a hint costs the command nothing it
     could have proved with. *)
  Work_budget.uncharged @@ fun () ->
  let rec consider hinted remaining = function
    | [] -> hinted
    | _ when remaining = 0 -> hinted
    | (range, candidate) :: rest ->
        if List.exists (fun (diagnostic : Diagnostic.t) -> within diagnostic.primary range) hinted
        then consider hinted remaining rest
        else match candidate with
          | Abstracted written when not (sectioned written) -> consider hinted remaining rest
          | Applied _ | Abstracted _ | Notated _ | Named _ | Cited _ ->
              match candidate_hint candidate with
              | Some diagnostic -> consider (diagnostic :: hinted) (remaining - 1) rest
              | None -> consider hinted (remaining - 1) rest in
  consider [] attempts candidates
  |> List.sort (fun (left : Diagnostic.t) (right : Diagnostic.t) -> compare left.primary.start right.primary.start)
