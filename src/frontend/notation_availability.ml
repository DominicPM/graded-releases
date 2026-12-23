[@@@warning "+4"]

(** Notation availability hints; see the interface. *)

let written (occurrence : Parser.occurrence) = match occurrence.kind with
  | Application _ | Lambda _ | Notated _ | Qualified _ -> true
  | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ | Parentheses _ -> false

let attempts = 256

let within (outer : Source.range) (inner : Source.range) =
  Source.identity outer.source = Source.identity inner.source && outer.start <= inner.start && inner.stop <= outer.stop

(* The display as written in the term's place, parenthesised if only so
   does it read there as the term: the whole source so rewritten reads, and
   reads it as the term wherever it does. *)
let in_place (written : Parser.written) candidates =
  Option.bind (Lazy.force written.elaborated) (fun term ->
      let reads text = match written.rewritten text with
        | [] -> false
        | terms -> List.for_all (Dictionary.equal_up_to_coherence written.syntax term) terms in
      List.find_opt reads candidates)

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

(* A hint whose fix writes [text] in the term's place. *)
let replaced (written : Parser.written) text hint =
  {hint with Diagnostic.suggestions = [{title = "Write " ^ text; edits = [{range = written.place; replacement = text}]}]}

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

type candidate = Applied of string * Parser.written | Abstracted of Parser.written | Notated of Mixfix.t * Parser.written
  | Named of string * Parser.written

let candidate_hint = function
  | Applied (constant, written) -> application_hint constant written
  | Abstracted written -> lambda_hint written
  | Notated (notation, written) -> notated_hint notation written
  | Named (constant, written) -> qualified_hint constant written

let hints occurrences =
  (* The applications of one spine begin where its head does; the widest is
     the whole spine. A lambda is one term, whichever way it is read. *)
  let widest = Hashtbl.create 16 in
  let note (occurrence : Parser.occurrence) candidate =
    let key = Source.identity occurrence.range.source, occurrence.range.start,
              (match candidate with Applied _ -> 0 | Abstracted _ -> 1 | Notated _ -> 2 | Named _ -> 3) in
    match Hashtbl.find_opt widest key with
    | Some ((range : Source.range), _) when occurrence.range.stop <= range.stop -> ()
    | Some _ | None -> Hashtbl.replace widest key (occurrence.range, candidate) in
  List.iter (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
      | Application (constant, written) -> note occurrence (Applied (constant, written))
      | Lambda written -> note occurrence (Abstracted written)
      | Notated (notation, written) -> note occurrence (Notated (notation, written))
      | Qualified (constant, written) -> note occurrence (Named (constant, written))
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
          | Applied _ | Abstracted _ | Notated _ | Named _ ->
              match candidate_hint candidate with
              | Some diagnostic -> consider (diagnostic :: hinted) (remaining - 1) rest
              | None -> consider hinted (remaining - 1) rest in
  consider [] attempts candidates
  |> List.sort (fun (left : Diagnostic.t) (right : Diagnostic.t) -> compare left.primary.start right.primary.start)
