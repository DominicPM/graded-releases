(** Human-readable types, terms, grades, contexts and theorems.

    The public display APIs retain mathematical notation and readable type
    annotations, with labelled previews where notation cannot be recovered
    unambiguously. Explicit machine syntax is available only through the
    separately selected [Round_trip] API. *)

[@@@warning "+4"]

open Kernel

module Names = Set.Make (String)

type options = { context : Syntax_context.t; print_types : bool; expand_aliases : bool; unicode : bool; fixed : term list; margin : int }

(* Rendering policy belongs to an API boundary, not a caller-controlled
   option: human printers cannot opt into the machine escape grammar. *)
type settings = {
  context : Syntax_context.t; print_types : bool; expand_aliases : bool;
  unicode : bool; fixed : term list; margin : int; human : bool;
}

let options context : options = { context; print_types = false; expand_aliases = false; unicode = true; fixed = []; margin = 78 }

let settings ~human (options : options) : settings =
  { context = options.context; print_types = options.print_types; expand_aliases = options.expand_aliases;
    unicode = options.unicode; fixed = options.fixed; margin = options.margin; human }

let human_name name =
  if List.for_all Ident.valid (String.split_on_char '.' name) then name else Lexer.quote name

let format options pp value =
  let buffer = Buffer.create 128 in
  let formatter = Format.formatter_of_buffer buffer in
  Format.pp_set_margin formatter options.margin;
  Format.pp_set_max_indent formatter (max 2 (options.margin - 2));
  pp formatter value;
  Format.pp_print_flush formatter ();
  Buffer.contents buffer

(* Failure reports are observations, not serializations. Stop rendering before
   an unrecoverable notation expands a constructor tree or its typed kernel
   syntax into megabytes. The separately selected machine printer has no such limit. *)
exception Display_limit of string

let diagnostic_bytes = 4096

let diagnostic_format options pp value =
  let buffer = Buffer.create 128 in
  let output text start length =
    let room = diagnostic_bytes - Buffer.length buffer in
    if length <= room then Buffer.add_substring buffer text start length
    else (
      Buffer.add_string buffer (Text.prefix ~bytes:room (String.sub text start length));
      raise (Display_limit (Buffer.contents buffer ^ "…"))) in
  let formatter = Format.make_formatter output (fun () -> ()) in
  Format.pp_set_margin formatter options.margin;
  Format.pp_set_max_indent formatter (max 2 (options.margin - 2));
  pp formatter value;
  Format.pp_print_flush formatter ();
  Buffer.contents buffer

(** Precedences, loosest first: binders at 0, then the precedences the
    notation declares, application at {!Mixfix.application_precedence} and
    atoms above it. *)
let app_prec = Mixfix.application_precedence

let atom_prec = Mixfix.atom_precedence

(** The fixed core's spelling of abstraction in the current mode. *)
let lambda options = if options.unicode then "λ" else "\\"

let rec pp_exact_type fmt ty =
  Work_budget.step ();
  match ty with
  | Type_variable name -> Format.fprintf fmt "@@tv(%s)" (Lexer.quote name)
  | Type_application ({name = name; _}, args, _) ->
      Format.fprintf fmt "@@ty(%s" (Lexer.quote name);
      List.iter (fun ty -> Format.fprintf fmt ", %a" pp_exact_type ty) args;
      Format.pp_print_string fmt ")"


(** Conservative lexical test; unusual names use the explicit grammar. *)
let ordinary_name = Ident.valid

(** Constant names are displayed as the parser reads them back: a short
    name that is also a literal of the notation in scope, as [T] is, would be
    read as that notation, so such a constant keeps its qualified name. *)
let constant_display ?(avoid = []) literal scope exists name =
  let short = Namespace.display ~avoid scope ~exists name in
  if literal short then Namespace.display ~avoid:(short :: avoid) scope ~exists name else short

(** Whether a displayed spelling reads back as this kernel name. *)
let reads_as scope exists displayed name =
  match Ident.of_string_opt displayed, Ident.of_string_opt name with
  | Some displayed, Some name -> Namespace.resolves_to scope ~exists displayed name
  | None, _ | _, None -> false

let readable_constant ?(avoid = []) literal scope exists name =
  let displayed = constant_display ~avoid literal scope exists name in
  not (literal displayed) && reads_as scope exists displayed name

let has_type options name = Type_alias.mem name options.context.type_aliases ||
  Option.is_some (type_arity_opt options.context.signature name)

let has_constant options name = Term_alias.mem name options.context.aliases ||
  Option.is_some (constant_type_opt options.context.signature name)

let readable_name scope exists name = reads_as scope exists (Namespace.display scope ~exists name) name


(** The spelling of a literal in the display's character set. *)
let spell options texts = Mixfix.spelling ~unicode:options.unicode texts

let spelled_literal options item = Option.map (spell options) (Mixfix.literal_spellings item)

(* The constant a template holds by capture, which is the only way a captured
   template names one. *)
let[@warning "-4"] captured_constant = function
  | Mixfix.Captured {value = Kernel.Constant (constant, declared); _} -> Some (constant, declared)
  | _ -> None

(** Whether a spelling is a symbol rather than a word. *)
let symbolic_spelling text =
  not (String.exists (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) text)

(** Whether a character belongs to a word: an underscore, or a Latin letter
    or digit in any of the styles mathematics writes one, accented, script,
    double-struck, bold or fullwidth, or as a modifier, superscript or
    subscript, as in [𝓝], [ℝ] or the [ᶠ] of [∀ᶠ]. Greek letters are not
    among them: they are written as symbols, as the binders [λ] and [Σ]
    are. *)
let word_character code =
  List.exists (fun (low, high) -> low <= code && code <= high) [
    0x30, 0x39; 0x41, 0x5A; 0x5F, 0x5F; 0x61, 0x7A;
    (* Superscript digits and ordinal indicators, accented letters and
       the extended, phonetic and modifier Latin letters. *)
    0xAA, 0xAA; 0xB2, 0xB3; 0xB9, 0xBA; 0xC0, 0xD6; 0xD8, 0xF6; 0xF8, 0x2B8; 0x2E0, 0x2E4;
    0x1D00, 0x1D25; 0x1D2B, 0x1D5C; 0x1D62, 0x1D65; 0x1D6B, 0x1DBE; 0x1E00, 0x1EFF;
    (* Superscript and subscript letters and digits. *)
    0x2070, 0x2071; 0x2074, 0x2079; 0x207F, 0x2089; 0x2090, 0x209C;
    (* Letterlike symbols that are Latin letters, as [ℝ] and [ℓ]. *)
    0x2102, 0x2102; 0x2107, 0x2107; 0x210A, 0x2113; 0x2115, 0x2115; 0x2119, 0x211D;
    0x2124, 0x2124; 0x2128, 0x2128; 0x212A, 0x212D; 0x212F, 0x2131; 0x2133, 0x2134;
    0x2139, 0x2139; 0x2145, 0x2149;
    (* Mathematical alphanumeric Latin letters and digits, and fullwidth
       ones. *)
    0x1D400, 0x1D6A5; 0x1D7CE, 0x1D7FF; 0xFF10, 0xFF19; 0xFF21, 0xFF3A; 0xFF41, 0xFF5A ]

(** The code point a spelling ends in, passing over the combining marks
    written on it: the [R] of [R̂]. *)
let last_character text =
  let rec start index =
    if index > 0 && Char.code text.[index] land 0xC0 = 0x80 then start (index - 1) else index in
  let rec base last =
    let index = start last in
    if index > 0 && Ident.mark text index > 0 then base (index - 1) else index in
  Uchar.to_int (Uchar.utf_decode_uchar (String.get_utf_8_uchar text (base (String.length text - 1))))

(** The code point a spelling begins with. *)
let first_character text = Uchar.to_int (Uchar.utf_decode_uchar (String.get_utf_8_uchar text 0))

(** Whether a spelling is a mark written against the operand before it: a
    prime, as the [′] of [f′(t)], or a superscript or modifier, as the [⁺]
    of [a⁺], the [˘] of [R˘] or the [⁻¹] of [x⁻¹]. *)
let postfix_mark text =
  text <> "" && symbolic_spelling text &&
  let code = first_character text in
  List.exists (fun (low, high) -> low <= code && code <= high) [
    (* Superscript digits, modifier letters and spacing modifiers. *)
    0xB2, 0xB3; 0xB9, 0xB9; 0x2B0, 0x2FF;
    (* Phonetic modifier letters, as [ᵀ] and [ᶜ]. *)
    0x1D2C, 0x1D6A; 0x1D9B, 0x1DBF;
    (* Primes, and superscripts and subscripts. *)
    0x2032, 0x2037; 0x2057, 0x2057; 0x2070, 0x209C ]

(* The beginning of what [print] writes of [item], at least [bytes] of it
   where it writes that much: enough to tell whether it stands apart from a
   literal written against it ({!Math_syntax.begins_apart}). Writing only
   the beginning keeps a nesting of glued operands, as in [a#(b#(c#d))],
   from writing each operand out again at every level above it. *)
let leading_text ~bytes print item =
  let buffer = Buffer.create bytes in
  let exception Enough in
  let output text start length =
    Buffer.add_substring buffer text start length;
    if Buffer.length buffer >= bytes then raise_notrace Enough in
  let formatter = Format.make_formatter output ignore in
  (try print formatter item; Format.pp_print_flush formatter () with Enough -> ());
  Buffer.contents buffer

(** Print a notation's items, spaced as mathematics is written: a symbol
    opening the pattern, as in [∀x] or [¬p], and a literal ending in an
    opening bracket, as in [f n =O[n → L] g n], are followed by no space,
    and closing punctuation, a literal beginning with a closing bracket, a
    symbol closing the pattern, as in [R˘] or [n!], and the first literal
    after a symbol heading the pattern that begins with that symbol, as in
    [|x|_[p]], and a square bracket literal after a symbol literal, as in
    [x ∼[P] y], are preceded by none, unless the lexer would read the
    bracket and the symbol as one token.
    So is a bracket
    opening a suffix to the first operand, as in [f(x := y)] or [R[A]], and
    a mark written against an operand anywhere in the pattern, as the prime
    of [f′(t) = c] and the [⁺] of [lim x → a⁺. f x = l], together with the
    brackets that follow such a mark, as in [f′[S](t)]. In a notation that
    is an atom opening with an operand ([~operand_atom]), a symbol after
    that operand and before a bracket is such a mark, as the [^] of
    [T^[k](x)] is. A
    symbol ending in a word, as [𝓝 l] or [∀ᶠ n] does, or in a bracket that
    closes a group it opens, as [𝓝[>] a] does like [𝓝[S] a], stands apart
    from the operand that follows, as a function stands apart from its
    argument, but not from the brackets of its own pattern, as in [𝓑(c; r)],
    [d(x, y)] or [W[n](a)]; a lone closing bracket opens, as in [\]a, b\[].
    A literal the notation glues to the item before it is written against
    the operand after it too, as the [#] of [e#m] and the [@] of [p@ℓ] are,
    unless the lexer would read the two together. An item after one of
    [element_heads], the slots of a list production's earlier elements,
    heads the next element as the first item of a pattern does, so the [~]
    of a further labelled argument is written against its label, as in
    [f ~a ~b:x].
    A long line breaks after a literal, as after an operator or a binder's
    dot, and never before one. *)
let pp_items ?(breaks = []) ?(glued = []) ?(element_heads = []) ?(operand_atom = false) options print fmt pattern =
  let brackets = ["(", ")"; "[", "]"; "{", "}"; "⟨", "⟩"; "⟪", "⟫"; "⦃", "⦄"; "⌈", "⌉"; "⌊", "⌋"] in
  let opening = List.map fst brackets
  and closing = List.map snd brackets @ ["."; ","; ";"] in
  (* Whether a spelling ends in a bracket closing a group opened in it. *)
  let closes_group text =
    let starts index bracket =
      index + String.length bracket <= String.length text && String.sub text index (String.length bracket) = bracket in
    let rec scan index pending matched =
      if index >= String.length text then matched
      else match List.find_opt (fun (left, _) -> starts index left) brackets with
        | Some (left, right) -> scan (index + String.length left) (right :: pending) false
        | None -> match List.find_opt (starts index) closing, pending with
          | Some right, expected :: rest when right = expected -> scan (index + String.length right) rest true
          | _ -> scan (index + Uchar.utf_decode_length (String.get_utf_8_uchar text index)) pending false in
    scan 0 [] false in
  let stands_apart left = word_character (last_character left) || closes_group left in
  (* A spelling ending in an opening bracket, as [=O[] or [ℤ_[] does, is
     followed by no space, and one beginning with a closing bracket is
     preceded by none, as a bracket alone is. *)
  let ends_opening text = List.exists (fun bracket -> String.ends_with ~suffix:bracket text) opening in
  let begins_closing text = List.exists (fun (_, bracket) -> String.starts_with ~prefix:bracket text) brackets in
  let text = spelled_literal options in
  (* The positions of the brackets that open the groups a symbol heading the
     pattern, or a mark written against an operand, is written with, as the
     ( of d(x, y), the [ and ( of W[n](a) or the ( of f′(t): each follows
     the symbol or the group before it, as a function's own brackets do. *)
  let items = Array.of_list (List.map text pattern) in
  let opens_bracket index = index < Array.length items &&
    (match items.(index) with Some spelling -> List.mem spelling opening | None -> false) in
  let marked index = index > 0 && items.(index - 1) = None &&
    (match items.(index) with
     | Some spelling ->
         postfix_mark spelling
         || (operand_atom && index = 1 && symbolic_spelling spelling && opens_bracket 2
             && Math_syntax.lexes_apart options.context.notation spelling (Option.get items.(2)))
     | None -> false) in
  let head_brackets =
    let rec matching index left right depth =
      if index >= Array.length items then None
      else match items.(index) with
        | Some spelling when spelling = right -> if depth = 0 then Some index else matching (index + 1) left right (depth - 1)
        | Some spelling when spelling = left -> matching (index + 1) left right (depth + 1)
        | _ -> matching (index + 1) left right depth in
    let rec groups index =
      if index >= Array.length items then []
      else match items.(index) with
        | Some left when List.mem left opening ->
            (match matching (index + 1) left (List.assoc left brackets) 0 with
             | Some close -> index :: groups (close + 1)
             | None -> [])
        | _ -> [] in
    let marks = List.concat (List.init (Array.length items) (fun index ->
        if marked index then groups (index + 1) else [])) in
    match Array.to_list items with
    | Some head :: _ when not (List.mem head opening || List.mem head closing) -> groups 1 @ marks
    | _ -> marks in
  (* A literal is written against the item before it where the notation is
     written so: a square bracket after a symbol, as in x ∼[F] y, unless the
     lexer would read the two together as another token; and the first
     literal after a symbol heading the pattern, when it begins with that
     symbol, as |_[ closes the | of |x|_[p], wherever the pattern goes on
     from there. *)
  let continues index left right =
    match left with
    | Some left ->
        right = "[" && symbolic_spelling left && not (stands_apart left)
        && Math_syntax.lexes_apart options.context.notation left right
    | None ->
        match items.(0) with
        | Some head when symbolic_spelling head && not (List.mem head opening) ->
            String.starts_with ~prefix:head right
            && List.for_all Option.is_none (Array.to_list (Array.sub items 1 (index - 1)))
        | _ -> false in
  Format.pp_open_hovbox fmt 2;
  List.iteri (fun index item ->
      (if index > 0 then
         let previous = text (List.nth pattern (index - 1)) in
         (* A break the notation declares is a space: a pattern
            ["EXISTS" / "(" q:0 ")"] prints [EXISTS (q)], where a heading
            word's bracket is otherwise written against it, as in [conv(S)]. *)
         let glued = match previous, text item with
           | _ when List.mem index glued -> true
           | _ when List.mem index breaks -> false
           (* A dot between two quoted strings qualifies one by the other,
              as ["d"."name"] does, and is written against both. *)
           | Some ".", None when index >= 2 && Option.is_some (Mixfix.text_slot item)
                                 && Option.is_some (Mixfix.text_slot (List.nth pattern (index - 2))) -> true
           | _, Some right when List.mem right closing || begins_closing right -> true
           | Some left, _ when ends_opening left -> true
           | _ when List.mem index head_brackets -> true
           | _ when marked index -> true
           | Some left, None when index = 1 && symbolic_spelling left && not (stands_apart left) -> true
           | Some left, None when List.mem (index - 2) element_heads && symbolic_spelling left
                                 && not (stands_apart left || List.mem left closing) -> true
           | Some left, None when List.mem (index - 1) glued && not (ends_opening left) ->
               Math_syntax.begins_apart options.context.notation left (leading_text ~bytes:64 print item)
           | None, Some right when index = List.length pattern - 1 && symbolic_spelling right -> true
           | left, Some right when continues index left right -> true
           | None, Some right when index = 1 && List.mem right opening -> true
           | _ -> false in
         (* A line may break where the notation says, or else after a
            literal, never before one. *)
         if not glued then
           if breaks <> [] then (if List.mem index breaks then Format.pp_print_space fmt () else Format.pp_print_char fmt ' ')
           else match text item with
             | Some _ -> Format.pp_print_char fmt ' '
             | None -> Format.pp_print_space fmt ());
      match text item with Some spelling -> Format.pp_print_string fmt spelling | None -> print fmt item) pattern;
  Format.pp_close_box fmt ()

(** How general a notation's captured constants are: the number of type
    variables they leave to instantiate. Of two notations matching a term,
    the less general is the more specific, as [⇔] is of [=] at [prop]. *)
let generality notation =
  List.length (List.concat_map term_type_variables (Mixfix.captures notation))

(** Prefer a notation matching the requested character set, with canonical
    names breaking ties independently of declaration or import order: in
    Unicode, one that prints a Unicode symbol, and in ASCII, one whose every
    literal has an ASCII spelling. *)
let compute_printable_notations options scope =
  let literals notation = List.filter_map Mixfix.spelled_item notation.Mixfix.pattern in
  let suits notation =
    if options.unicode then
      List.exists (fun texts -> String.exists (fun c -> Char.code c >= 128) (spell options texts)) (literals notation)
    else List.for_all Mixfix.ascii (literals notation) in
  List.stable_sort (fun left right -> Bool.compare (suits right) (suits left))
    (List.filter (fun notation -> notation.Mixfix.mode <> Input)
       (Notation.mixfixes (Notation.in_scope scope options.context.notation)))

(** Every subterm of a display consults the printable notations several
    times, so they are computed once per table, scope and character set and
    kept in a small domain-local cache compared by identity, as
    {!Notation.in_scope} keeps its tables. *)
let same_table_scope (table, scope, unicode) (table', scope', unicode') =
  table == table' && scope == scope' && Bool.equal unicode unicode'

let printable_cache : (Notation.t * Namespace.t * bool, Mixfix.t list) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:same_table_scope

let printable_notations options scope =
  Identity_cache.find_or_compute printable_cache (options.context.notation, scope, options.unicode)
    (fun () -> compute_printable_notations options scope)

(** Group the printable notations by template head in one pass. Positions
    preserve their original order when a head's candidates are merged with
    the headless ones; those merges are cached only for heads actually used. *)
type head_index = {
  headed : (string, (int * Mixfix.t) list) Hashtbl.t;
  headless : (int * Mixfix.t) list;
  fallback : Mixfix.t list;
  merged : (string, Mixfix.t list) Hashtbl.t;
}

let head_cache : (Mixfix.t list, head_index) Identity_cache.t = Identity_cache.create ~capacity:8 ~same:(==)

let head_index printable =
  Identity_cache.find_or_compute head_cache printable (fun () ->
      let headed = Hashtbl.create 64 and headless = ref [] in
      let position = ref (List.length printable) in
      List.iter (fun notation ->
          Work_budget.step ();
          decr position;
          let entry = !position, notation in
          match Mixfix.template_head notation with
          | None -> headless := entry :: !headless
          | Some name ->
              Hashtbl.replace headed name (entry :: Option.value ~default:[] (Hashtbl.find_opt headed name))) (List.rev printable);
      let headless = !headless in
      {headed; headless; fallback = List.map snd headless; merged = Hashtbl.create 64})

(** The printable notations whose spelling is shared, in the same shape, by
    another printable notation with a different head, as [⊕] is when one
    notation means [∧] by it and another [pick]: a display that uses such a
    spelling reads back only by its operands' types. They are computed once
    per table, scope and character set, like the printable notations. *)
let shared_spellings_cache : (Notation.t * Namespace.t * bool, (string, unit) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:same_table_scope

let shares_spelling options scope =
  let shared = Identity_cache.find_or_compute shared_spellings_cache (options.context.notation, scope, options.unicode) (fun () ->
        (* A pattern without a literal, as a numeral's is, spells nothing. *)
        let shape notation =
          let items = List.map (spelled_literal options) notation.Mixfix.pattern in
          if List.exists Option.is_some items then Some items else None in
        let heads = Hashtbl.create 64 in
        let printable = List.filter_map (fun notation -> Option.map (fun key -> notation, key) (shape notation))
            (printable_notations options scope) in
        List.iter (fun (notation, key) ->
            Hashtbl.replace heads key (Mixfix.template_head notation :: Option.value ~default:[] (Hashtbl.find_opt heads key))) printable;
        let shared = Hashtbl.create 8 in
        List.iter (fun (notation, key) ->
            let head = Mixfix.template_head notation in
            if List.exists (fun other -> other <> head) (Hashtbl.find heads key) then
              Hashtbl.replace shared (Ident.to_string notation.Mixfix.name) ()) printable;
        shared) in
  fun notation -> Hashtbl.mem shared (Ident.to_string notation.Mixfix.name)

(** The printable notations whose templates could match a term: those headed
    by its head constant and the headless ones. *)
let notations_for options scope tm =
  let index = head_index (printable_notations options scope) in
  let candidates name = match Hashtbl.find_opt index.merged name with
    | Some candidates -> candidates
    | None ->
        (match Hashtbl.find_opt index.headed name with
         | None -> index.fallback
         | Some headed ->
             let rec merge result headed headless =
               Work_budget.step ();
               match headed, headless with
               | [], [] -> List.rev result
               | (_, notation) :: rest, [] -> merge (notation :: result) rest []
               | [], (_, notation) :: rest -> merge (notation :: result) [] rest
               | ((left, a) :: rest as all), ((right, b) :: others as every) ->
                   if left < right then merge (a :: result) rest every else merge (b :: result) all others in
             let candidates = merge [] headed index.headless in
             Hashtbl.add index.merged name candidates;
             candidates) in
  match Syntax.as_constant (fst (Syntax.strip_applications tm)) with
  | Some (name, _) -> candidates name
  | None -> index.fallback

let bind_slot equal slot value bindings =
  match List.assoc_opt slot bindings with
  | None -> Some ((slot, value) :: bindings)
  | Some previous when equal previous value -> Some bindings
  | Some _ -> None

(** What a slot of a type notation is printed from: a type, or the digits of
    a numeral. *)
type type_slot = Slot_type of simple_type | Slot_digits of string

(** Inverting a constructor template always descends to strict subtypes.
    Identity templates are deliberately excluded to prevent printing loops.
    A binary numeral template inverts on a chain of its digit constructors,
    of any length, that ends in its base. *)
let type_notation options scope ty =
  let same left right = match left, right with
    | Slot_type left, Slot_type right -> type_equal left right
    | Slot_digits left, Slot_digits right -> String.equal left right
    | Slot_type _, Slot_digits _ | Slot_digits _, Slot_type _ -> false in
  let rec match_ bindings template ty =
    Work_budget.step ();
    match template, ty with
    | Mixfix.Type_parameter slot, ty -> bind_slot same slot (Slot_type ty) bindings
    | Type_constructor (name, arguments), Type_application (constructor, types, _)
        when constructor.name = name && List.length arguments = List.length types ->
        List.fold_left2 (fun bindings argument ty ->
            Option.bind bindings (fun bindings -> match_ bindings argument ty)) (Some bindings) arguments types
    | Type_binary (base, double, successor, slot), ty ->
        let split ty = Work_budget.step ();
          match ty with Type_application (constructor, types, _) -> Some (constructor.name, types) | Type_variable _ -> None in
        (match Mixfix.type_numeral ~split ~base ~double ~successor ty with
         | Some digits -> bind_slot same slot (Slot_digits digits) bindings
         | None -> None)
    | Type_constructor _, (Type_application _ | Type_variable _) -> None in
  List.filter_map (fun notation -> match Mixfix.type_template notation with
      | Some ((Type_constructor _ | Type_binary _) as template) ->
          Option.map (fun bindings -> notation, bindings) (match_ [] template ty)
      | Some (Type_parameter _) | None -> None) (printable_notations options scope)
  |> List.stable_sort (fun (left, _) (right, _) -> compare (Notation.proximity scope left) (Notation.proximity scope right))
  |> function best :: _ -> Some best | [] -> None

(** Print declared type syntax at its chosen precedence, arrows at 0, and
    constructor application at {!Mixfix.application_precedence}. *)
let type_alias options scope ty =
  let split = function Type_application (constructor, arguments, _) -> Some (constructor.name, arguments) | Type_variable _ -> None in
  (* Matching is cheaper than resolving the alias's name, which is done
     only for an alias that matches. *)
  (if options.expand_aliases then [] else Type_alias.printable scope options.context.type_aliases) |> List.find_map (fun entry ->
      match Type_alias.match_arguments ~split ~equal:type_equal entry ty with
      | None -> None
      | Some arguments ->
          if readable_name scope (has_type options) (Ident.to_string entry.Type_alias.name) then Some (entry, arguments)
          else None)

let rec pp_type_prec options scope level fmt ty =
  Work_budget.step ();
  let alias = type_alias options scope ty in
  let notation = type_notation options scope ty in
  (* A compound alias such as a state transformer must beat the generic
     arrow notation; an equally specific mathematical notation still wins. *)
  let notation = match alias, notation with
    | Some (entry, _), Some (declaration, _)
      when Option.fold ~none:false ~some:(fun template -> Type_alias.specificity entry > Mixfix.type_specificity template)
          (Mixfix.type_template declaration) -> None
    | _ -> notation in
  match notation with
  | Some (notation, bindings) ->
      let parenthesised = level > notation.precedence in
      if parenthesised then Format.pp_print_string fmt "(";
      pp_items ~breaks:notation.breaks ~glued:notation.glued options (fun fmt -> function
           | Mixfix.Argument (slot, precedence) ->
               (match List.assoc slot bindings with
                | Slot_type ty -> pp_type_prec options scope precedence fmt ty
                | Slot_digits _ -> Internal_error.violated "a type notation's argument slot holds digits")
           | Numeral slot ->
               (match List.assoc slot bindings with
                | Slot_digits digits -> Format.pp_print_string fmt digits
                | Slot_type _ -> Internal_error.violated "a type notation's numeral slot holds a type")
           | Literal _ | Binder _ | Binders _ | Sequence _ | Character _ | Text _ | Category _ ->
               Internal_error.violated "a type notation has only argument and numeral slots") fmt notation.pattern;
      if parenthesised then Format.pp_print_string fmt ")"
  | None -> match alias with
  | Some (entry, arguments) ->
      let parenthesised = arguments <> [] && level > app_prec in
      if parenthesised then Format.pp_print_string fmt "(";
      Format.pp_print_string fmt (Namespace.display scope ~exists:(has_type options) (Ident.to_string entry.name));
      List.iter (fun ty -> Format.fprintf fmt " %a" (pp_type_prec options scope atom_prec) ty) arguments;
      if parenthesised then Format.pp_print_string fmt ")"
  | None -> match ty with
  | Type_variable s when Lexer.type_variable s -> Format.pp_print_string fmt s
  (* A name that denotes a type in scope is written in the explicit form. *)
  | Type_variable s when ordinary_name s
                 && Namespace.lookup scope ~exists:(has_type options) (Ident.make [s]) = Namespace.Absent ->
      Format.pp_print_string fmt s
  | Type_variable name when options.human ->
      Format.fprintf fmt "[type variable %s]" (human_name name)
  | Type_variable _ -> pp_exact_type fmt ty
  | Type_application ({name = c; _}, args, _) when options.human && not (readable_name scope (has_type options) c) ->
      Format.fprintf fmt "[type %s%a]" (human_name c)
        (fun fmt args -> List.iter (fun ty -> Format.fprintf fmt " %a" (pp_type_prec options scope atom_prec) ty) args) args
  | Type_application ({name = c; _}, _, _) when not (readable_name scope (has_type options) c) -> pp_exact_type fmt ty
  | Type_application ({name = c; _}, [], _) -> Format.pp_print_string fmt (Namespace.display scope ~exists:(has_type options) c)
  | Type_application ({name = c; _}, args, _)
    when level <= app_prec ->
      Format.pp_print_string fmt (Namespace.display scope ~exists:(has_type options) c);
      List.iter (fun a -> Format.fprintf fmt " %a" (pp_type_prec options scope atom_prec) a) args
  | Type_application _ -> Format.fprintf fmt "(%a)" (pp_type_prec options scope 0) ty

(** Whether a read-back succeeds. A display that does not read back is
    merely not used, so every way the reader and the comparison reject
    input counts as failure; work-budget exhaustion still propagates. *)
let reads_back check =
  try check () with Refusal.Refused _ | Invalid_argument _ | Diagnostic.Rejected _ | Lexer.Error _ -> false

(** What reading types back needs, for one context and scope: whether any
    type notation is in scope, and the reading of each displayed text with
    the occurrences it resolved. A term's display prints the same types
    again in each of its attempts and annotations, so each text is read once
    and its reading kept, and an annotated type reuses the reading its
    display made; the entry is replaced when the context or the scope
    changes, compared by identity. *)
type type_readings = {
  read_in : Syntax_context.t;
  read_scope : Namespace.t;
  type_notation : bool Lazy.t;
  readings : (string, (simple_type * Parser.occurrence list) option) Hashtbl.t;
}

let type_readings : type_readings option ref Domain.DLS.key = Domain.DLS.new_key (fun () -> ref None)

let readings options scope =
  let cache = Domain.DLS.get type_readings in
  match !cache with
  | Some readings when readings.read_in == options.context && readings.read_scope == scope -> readings
  | _ ->
      let readings = {
        read_in = options.context; read_scope = scope; readings = Hashtbl.create 32;
        type_notation = lazy (List.exists Mixfix.is_type_notation
                                (Notation.mixfixes (Notation.in_scope scope options.context.notation)))} in
      cache := Some readings;
      readings

let read_type_back options scope text =
  let table = (readings options scope).readings in
  match Hashtbl.find_opt table text with
  | Some reading -> reading
  | None ->
      let checking = {options.context with notation = Notation.readable options.context.notation} in
      let reading = ref None in
      ignore (reads_back (fun () ->
          let resolved = ref [] in
          match Parser.parse_type_range checking ~scope ~cancelled:(fun () -> Work_budget.step (); false)
                  ~on_occurrences:(fun occurrences -> resolved := occurrences)
                  (Source.whole (Source.make ~uri:"printer:type" ~version:0 text)) with
          | Ok parsed -> reading := Some (parsed, !resolved); true
          | Error _ -> false));
      if Hashtbl.length table > 4096 then Hashtbl.reset table;
      Hashtbl.replace table text !reading;
      !reading

(* Uncharged as a term's display is ({!display_term}), the more so as a
   type read back once is not read again. *)
let pp_type_in options scope fmt ty =
  Work_budget.uncharged @@ fun () ->
  if not (Lazy.force (readings options scope).type_notation) && Type_alias.bindings options.context.type_aliases = []
  then pp_type_prec options scope 0 fmt ty
  else (
    let text = format options (pp_type_prec options scope 0) ty in
    let faithful = match read_type_back options scope text with
      | Some (parsed, _) -> type_equal parsed ty
      | None -> false in
    if faithful then Format.pp_print_string fmt text
    else if options.human then (
      (* The ordinary type constructor spelling remains informative when a
         competing notation makes it unreadable; identify variables explicitly. *)
      let rec describe fmt = function
        | Type_variable name -> Format.fprintf fmt "[type variable %s]" (human_name name)
        | Type_application ({name; _}, [], _) -> Format.pp_print_string fmt (human_name name)
        | Type_application ({name; _}, arguments, _) ->
            Format.fprintf fmt "(%s%a)" (human_name name)
              (fun fmt args -> List.iter (fun ty -> Format.fprintf fmt " %a" describe ty) args) arguments in
      describe fmt ty)
    else pp_exact_type fmt ty)

(* The display's own reading is reused: a displayed type is read back once. *)
let annotated_type_in options scope ty =
  Work_budget.uncharged @@ fun () ->
  let text = format options (pp_type_in options scope) ty in
  match read_type_back options scope text with
  | Some (parsed, occurrences) when type_equal parsed ty -> text, occurrences
  | Some _ | None -> text, []

let pp_type options = pp_type_in options Namespace.empty

(** {2 Variables}

    A variable is written by its name only where the reader restores it from
    that name: a bound variable under its binder, and a free one that is
    fixed or is the only free variable of its name, spelled as the grammar
    reads a name and naming no constant. Any other free variable is written
    explicitly, as [@v("f", nat → nat)]. A binder whose name would capture a
    constant or free variable of its body, or that is not spelled as a name,
    is renamed; bound names are immaterial up to alpha-equivalence. *)

(** Whether the grammar reads a spelling as a name. *)
let name_spelling literal name =
  ordinary_name name && name <> "where" && not (literal name)

(** Whether a name, written unqualified, would be read as a constant. *)
let names_constant options scope name =
  match Ident.of_string_opt name with
  | Some name -> Namespace.lookup scope ~exists:(has_constant options) name <> Namespace.Absent
  | None -> true

(** Which closed subterms a display ascribes their types. A term whose only
    ambiguity is its carrier, as [0 ∣ 0 ⋅ 0] at the integers, reads back once
    one of its closed parts is annotated, so the first one is tried before
    every one. Independent propositions can infer unrelated carriers: the
    per-proposition policy supplies each with its own first closed anchor.
    A polymorphic constant that is a value, such as [Leaf] in [size Leaf] at
    [tree colour], can leave a type variable that nothing around it
    determines: [Undetermined] counts those occurrences in printing order
    and ascribes the ones [keep] selects, so that only the occurrences the
    reader needs are written with their types. *)
type carriers = Unascribed | First of bool ref | First_per_proposition of bool ref | Every
  | Undetermined of { keep : int -> bool; next : int ref }

(** How a subterm the round trip could not read is written instead: in
    explicit syntax, with its notation and its type ascribed, or as a plain
    application of subterms printed on their own terms, so that only the
    part the reader cannot recover leaves the notation. An ascription
    settles a subterm that reads back at more than one type, as [↑↑n] does
    where both embeddings could take the inner step: [↑(↑n : ℤ)]. *)
type mark = Exact | Ascribed | Plain

(** A dry run collecting the subterms that printing [target] recurses on
    directly, which the local fallback may mark in its place. *)
type recording = { target : term; children : term list ref; mutable inside : bool }

(** What printing a subterm needs to know of its surroundings: every variable
    name of the whole term, the literals of the notation in scope, the
    enclosing binders with the names they are printed as, innermost first,
    and the free variables written by name, the fixed ones included. The last
    two are exactly the scope in which the reader resolves a dictionary. *)
type env = {
  avoid : string list;
  literal : string -> bool;
  (** Whether a spelling is a literal of the notation in scope, or would be
      read apart because a literal in scope begins at one of its combining
      marks, as the postfix bar of [n̄] does. *)
  binders : (term * string) list;
  bare : term list;
  annotated : bool;  (** Whether binders are written with their types. *)
  carriers : carriers;  (** Which closed subterms are ascribed their types. *)
  constants : Names.t;  (** The names of the constants of the whole term. *)
  left_edge : int option;
      (** The loosest precedence of an operator whose term begins to the left
          of this subterm and could end inside it: a notation here whose
          leading argument reads at that precedence or tighter could absorb
          the operator, so it is parenthesised. *)
  right_edge : int option;  (** Likewise for an operator ending to the right. *)
  parenthesise : bool;  (** Whether every non-atomic notation operand is parenthesised. *)
  argument : bool;
      (** Whether this term is an argument of an application, where a
          notation opening with an operand and going on to further operands
          is parenthesised, as in [f (T^[k](x))]: written [f T^[k](x)], it
          reads back the same, as the notation is an atom, but looks like
          [f T] iterated. *)
  marks : (term * mark) list;  (** Subterms written without their notation, by identity. *)
  recording : recording option;
  family : string list option;
      (** The namespace of the notation this term is an operand of. A notation
          declared there writes the operand in preference to a spelling it
          shares, and to a translated notation or a list literal declared
          elsewhere, so the items of a
          query notation are written by the [AS] declared with it rather than
          as tuples. Only the operand itself sees it, not its own operands. *)
}

let pp_explicit_variable options scope fmt v =
  let x, ty = Syntax.destruct_variable v in
  if options.human then Format.fprintf fmt "(variable %s : %a)" (human_name x) (pp_type_in options scope) ty
  else Format.fprintf fmt "@@v(%s, %a)" (Lexer.quote x) (pp_type_in options scope) ty

let pp_named options scope fmt (name, ty) =
  if options.print_types then Format.fprintf fmt "(%s:%a)" name (pp_type_in options scope) ty
  else Format.pp_print_string fmt name

let pp_variable options scope env fmt v =
  let x, ty = Syntax.destruct_variable v in
  match Syntax.assoc_term v env.binders with
  | Some printed -> pp_named options scope fmt (printed, ty)
  | None ->
      if Syntax.term_member v env.bare && not (List.exists (fun (_, printed) -> printed = x) env.binders)
      then pp_named options scope fmt (x, ty)
      else pp_explicit_variable options scope fmt v

(** The names of the leaves of [tm] that [name] picks, each once. A
    shared subterm is visited once, so that a term whose tree is
    exponentially larger than its graph, such as a doubling [x + x] nested
    many times, costs the size of its graph. A binder is not a leaf: only
    its body is visited. *)
let leaf_names name tm =
  let seen = Term_nodes.create 32 in
  let rec scan names = function
    | [] -> Names.elements names
    | term :: rest ->
        Work_budget.step ();
        if Term_nodes.mem seen term then scan names rest
        else begin
          Term_nodes.add seen term ();
          match term with
          | Kernel.Application (f, x, _) -> scan names (f :: x :: rest)
          | Kernel.Abstraction (_, x, _) -> scan names (x :: rest)
          | Kernel.Constant _ | Kernel.Variable _ ->
              scan (match name term with Some found -> Names.add found names | None -> names) rest
        end in
  scan Names.empty [tm]

(** The canonical names of the constants of a term. *)
let constant_names = leaf_names (function
    | Kernel.Constant ({name; _}, _) -> Some name
    | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ -> None)

(** The name a binder is printed with over the terms in its scope.  They can
    clash with a name only through a constant of the whole term or a
    variable written by name in [env], so a name that is none of those is
    kept without examining them.  A clash is one of names: a variable of
    another type written with the binder's name would be read as bound. *)
let binder_name options scope env v bodies =
  let x, _ = Syntax.destruct_variable v in
  let possibly_captured name =
    Names.mem name env.constants
    || List.exists (fun (_, printed) -> printed = name) env.binders
    || List.exists (fun u -> fst (Syntax.destruct_variable u) = name) env.bare in
  if name_spelling env.literal x && not (possibly_captured x) then x
  else
  let visible = List.filter_map (fun u ->
      if term_equal u v then None
      else match Syntax.assoc_term u env.binders with
        | Some printed -> Some printed
        | None -> if Syntax.term_member u env.bare then Some (fst (Syntax.destruct_variable u)) else None) (List.concat_map free_variables bodies) in
  let constants = List.concat_map constant_names bodies in
  let clashes name = not (name_spelling env.literal name) || List.mem name visible || List.mem name constants in
  if not (clashes x) then x
  else
    let rec fresh name =
      if clashes name || names_constant options scope name || List.mem name env.avoid then fresh (name ^ "'")
      else name in
    fresh ((if name_spelling env.literal x then x else "x") ^ "'")

let bind env v printed = {env with binders = (v, printed) :: env.binders}

(** A variable where it is bound. A dictionary keeps its annotation here:
    its occurrences are suppressed, so nothing else in the printed term says
    which class it carries, and a reader that could not tell which could not
    put those occurrences back. *)
let pp_binder_named options scope env fmt (v, printed) =
  let _, ty = Syntax.destruct_variable v in
  if (not options.print_types) && (env.annotated || Dictionary.class_of options.context ty <> None) then
    Format.fprintf fmt "(%s : %a)" printed (pp_type_in options scope) ty
  else pp_named options scope fmt (printed, ty)

(** A run of binders, each named over the rest of the run and its body. *)
let rec binder_chain options scope env strip tm =
  Work_budget.step ();
  match strip tm with
  | Some (v, body) ->
      let printed = binder_name options scope env v [body] in
      let named, core, env = binder_chain options scope (bind env v printed) strip body in
      ((v, printed) :: named, core, env)
  | None -> ([], tm, env)

(** Variables, including binders, whose names must not be used to shorten
    constants in this display. *)
let variable_names = leaf_names (function
    | Kernel.Variable { var_name = name; _ } -> Some name
    | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _ -> None)

(** The environment of a whole term: its free variables are written by name
    only where {!pp_variable} allows it. A term displayed beside others, as
    a hypothesis is beside its conclusion, also writes explicitly a free
    variable that shares its name with a different one of [beside], so the
    reader can tell them apart across the whole display. *)
let environment ?(beside = []) options scope tm =
  let notation = Notation.in_scope scope options.context.notation in
  let marking = lazy (Math_syntax.marking_literals (Math_syntax.lexicon notation)) in
  let rec claimed name index =
    index < String.length name
    && ((Ident.mark name index > 0
         && List.exists (fun symbol ->
             index + String.length symbol <= String.length name
             && String.sub name index (String.length symbol) = symbol) (Lazy.force marking))
        || claimed name (index + 1)) in
  let literal name = Notation.is_literal notation name || claimed name 1 in
  let free = free_variables tm in
  let named = free @ beside in
  let fixed_name name = List.exists (fun w -> fst (Syntax.destruct_variable w) = name) options.fixed in
  let bare v =
    Syntax.term_member v options.fixed ||
    let name, _ = Syntax.destruct_variable v in
    name_spelling literal name && not (names_constant options scope name) && not (fixed_name name)
    && not (List.exists (fun w -> not (term_equal w v) && fst (Syntax.destruct_variable w) = name) named) in
  { avoid = variable_names tm @ List.map (fun v -> fst (Syntax.destruct_variable v)) options.fixed; literal; binders = []; annotated = false;
    carriers = Unascribed; left_edge = None; right_edge = None; parenthesise = false; argument = false; marks = [];
    recording = None; family = None; bare = options.fixed @ List.filter (fun v -> not (Syntax.term_member v options.fixed) && bare v) free;
    constants = Names.of_list (constant_names tm) }

let pp_var_in options scope fmt v =
  match v with
  | Kernel.Variable _ -> pp_variable options scope (environment options scope v) fmt v
  | Kernel.Constant _ | Application _ | Abstraction _ -> invalid_arg "Printer.pp_var: not a variable"

let pp_var options = pp_var_in options Namespace.empty

(** Print [f] inside a box, parenthesised when [cond] holds. *)
let paren fmt cond f = if cond then Format.fprintf fmt "(@[%t@])" f else Format.fprintf fmt "@[%t@]" f

(** Print a list of bound variables separated by spaces. *)
let pp_vars options scope env fmt vs =
  Format.pp_print_list ~pp_sep:Format.pp_print_space (pp_binder_named options scope env) fmt vs

(** Recognise a finite constructor spine for a delimited sequence notation.
    The final round-trip check still rejects ambiguous printed readings. *)
let sequence_elements options scope tm =
  (* A list is a spine of cons cells ending in nil; anything else is none. *)
  let[@warning "-4"] rec collect nil cons acc tm =
    Work_budget.step ();
    match tm with
    | Kernel.Constant ({name; _}, _) when name = nil -> Some (List.rev acc)
    | Kernel.Application (Kernel.Application (Kernel.Constant ({name; _}, _), head, _), tail, _) when name = cons -> collect nil cons (head :: acc) tail
    | _ -> None in
  let constant template = match captured_constant template with
    | Some (constant, _) -> Some constant.name
    | None -> Mixfix.constant_name template in
  (* Only a bracketed sequence folding over a list prints as one. *)
  List.find_map (fun notation -> (match notation.Mixfix.pattern, notation.expansion with
      | [Literal left; Sequence (slot, precedence, separator); Literal right], Term {template = Fold (cons, nil, elements); _}
        when slot = elements && constant cons <> None && constant nil <> None ->
          let cons = Option.get (constant cons) and nil = Option.get (constant nil) in
          Option.map (fun elements ->
              notation, notation.precedence, spell options left, spell options right, spell options separator, precedence, elements)
            (collect nil cons [] tm)
      (* Any other pattern or expansion is no sequence notation. *)
      | _ -> None) [@warning "-4"]) (printable_notations options scope)

(** A term seen with the dictionary arguments of its constant head removed:
    the head's name and declared type, and the arguments that remain.

    The result is a head and a list rather than a term, because the head
    constant keeps the type it was declared with and so cannot be applied to
    fewer arguments than it takes. Suppression and insertion consult the one
    resolver over the same scope — the enclosing binders and the free
    variables written by name — so the printer hides an argument only where
    reading the result back restores it or one coherent with it — the same
    instance reached by another route through the superclasses — and any
    other dictionary is left in place. Every other display is written in
    terms of this view, which is why the notation tables need no knowledge of
    classes: a method with an infix spelling is an ordinary two-argument
    application once its dictionary is out of the way. *)
let visible options env tm =
  let head, arguments = Syntax.strip_applications tm in
  match head with
  | Kernel.Constant ({ name; _ }, ty) ->
      let count = List.length (Dictionary.arguments options.context name) in
      if count = 0 || List.length arguments < count then None
      else
        let dictionaries = List.filteri (fun index _ -> index < count) arguments in
        (* A free dictionary that is not fixed would be written only where it
           is suppressed, so the reader could not see it. *)
        let written v = Syntax.term_member v options.fixed || Dictionary.class_of options.context (type_of v) = None in
        let scope = List.map (fun (v, _) -> Syntax.destruct_variable v) env.binders
          @ List.map Syntax.destruct_variable (List.filter written env.bare) in
        if List.for_all (fun dictionary ->
               match Dictionary.resolve options.context ~scope (type_of dictionary) with
               | Ok canonical -> Dictionary.coherent options.context canonical dictionary
               | Error _ -> false)
             dictionaries
        then Some (name, ty, List.filteri (fun index _ -> index >= count) arguments)
        else None
  | Kernel.Variable _ | Application _ | Abstraction _ -> None

(** The printable operator shorthands by the constant each writes alone, in
    the order of the printable notations, with the type a captured constant
    is declared at; computed once per printable list, as {!head_index} is. *)
let operator_cache : (Mixfix.t list, (string, Mixfix.t * simple_type option) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(==)

let operators printable =
  Identity_cache.find_or_compute operator_cache printable (fun () ->
      let table = Hashtbl.create 64 in
      (* Added last first, so that each constant's entries list in order. *)
      List.iter (fun notation ->
          Work_budget.step ();
          match Mixfix.operator notation with
          | None -> ()
          | Some operator ->
              match Mixfix.constant_name operator, captured_constant operator with
              | Some name, _ -> Hashtbl.add table name (notation, None)
              | None, Some (constant, declared) -> Hashtbl.add table constant.name (notation, Some declared)
              | None, None -> ()) (List.rev printable);
      table)

(** The operator spelling of a constant that an operator shorthand in scope
    writes alone, as [(+)] or [(UNION ALL)]. *)
let section options scope c ty =
  Hashtbl.find_all (operators (printable_notations options scope)) c
  |> List.filter_map (fun (notation, declared) -> match declared with
      | Some declared when Option.is_none (Syntax.type_match_opt declared ty []) -> None
      | Some _ | None -> Some ((Notation.proximity scope notation, generality notation), notation))
  |> List.stable_sort (fun (left, _) (right, _) -> compare left right)
  |> List.map snd
  |> List.find_map (fun notation -> match Mixfix.operator_literals notation with
      | [] -> None
      | literals -> Some (String.concat " " (List.map (spell options) literals)))

(* [@name] exposes a constant's arguments, including dictionaries, while
   leaving its type inferable. Quoted kernel syntax remains the lossless escape
   for names the ordinary identifier grammar cannot spell. *)
let pp_raw_constant options scope fmt c ty =
  let exists name = Option.is_some (constant_type_opt options.context.signature name) in
  let name = Namespace.display scope ~exists c in
  (* The public named form suppresses dictionary insertion. A plain name's
     type annotation cannot do that when the constant itself is an operand.
     Tagged kernel syntax remains unavailable to human displays. *)
  if List.for_all ordinary_name (String.split_on_char '.' name) && readable_name scope exists c
     (* [@abs] is the explicit abstraction's opening, not [@] and [abs]. *)
     && Math_syntax.begins_apart options.context.notation "@" name then
    if options.print_types then Format.fprintf fmt "(@@%s : %a)" name (pp_type_in options scope) ty
    else Format.fprintf fmt "@@%s" name
  else if options.human then Format.fprintf fmt "(%s : %a)" (human_name c) (pp_type_in options scope) ty
  else Format.fprintf fmt "@@c(%s, %a)" (Lexer.quote c) pp_exact_type ty

(** A constant's own display, shared by the ordinary case and the one where
    its dictionaries have just been suppressed. A name that a variable in
    scope would capture is written explicitly. *)
let pp_constant options scope env fmt c ty =
  let captured text = List.exists (fun (_, printed) -> printed = text) env.binders
    || List.exists (fun v -> fst (Syntax.destruct_variable v) = text) env.bare in
  if Term_alias.mem c options.context.aliases then pp_raw_constant options scope fmt c ty
  else match section options scope c ty with
  | Some spelling -> Format.fprintf fmt "(%s)" spelling
  | None ->
    let text = constant_display ~avoid:env.avoid env.literal scope (has_constant options) c in
    if not (readable_constant ~avoid:env.avoid env.literal scope (has_constant options) c) || captured text then
      pp_raw_constant options scope fmt c ty
    else Format.pp_print_string fmt text

(** What a pattern abstraction binds: a variable, or a pattern with what each
    of its binder slots binds. *)
type pattern_view = Variable_view of term | Pattern_view of Mixfix.t * (string * pattern_view) list

(** A term that is a pattern declaration's template around a body: what the
    pattern binds, and the body. Nested patterns are found in the places the
    template abstracts over its binder slots. *)
(* A declaration-site capture stays free when the parser reads a notation.
   It cannot represent a parameter bound by the term currently displayed. *)
let capture_unbound env value =
  List.for_all (fun v -> not (List.exists (fun (bound, _) -> term_equal v bound) env.binders)) (free_variables value)

(* Whether a term is the value at these types, its free variables unchanged.
   A term from another signature can meet a value whose declarations conflict
   with its own, and then instantiating the value fails: it is no instance,
   and displaying the term must not fail because of it. *)
let instance_of types value frees tm =
  let fixed v = match Syntax.instantiate_opt types v with
    | Some instance -> term_equal instance v
    | None -> false in
  List.for_all fixed frees
  && match Syntax.instantiate_opt types value with
     | Some instance -> Kernel.alpha_equal instance tm
     | None -> false

(* Term matching builds instances of the value, so it can refuse a term for
   the same reason. *)
let matched_capture rigid value tm =
  match Dictionary_matching.term_match_opt rigid value tm with
  | found -> found
  | exception Refusal.Refused _ -> None

(* Whether a term is a notation's capture at an instance of its types, its
   free variables as they were captured; a dictionary hole of a generic
   dictionary meets whatever dictionary the term has in its place, as the
   parser resolves one there, which the read-back check confirms. *)
let captured_at context env value tm =
  let value, holes = Dictionary.holes context value in
  if holes = [] then
    match Syntax.type_match_opt (type_of value) (type_of tm) [] with
    | Some types -> capture_unbound env value && instance_of types value (free_variables value) tm
    | None -> false
  else
    let rigid = List.filter (fun v -> not (List.exists (term_equal v) holes)) (free_variables value) in
    List.for_all (fun v -> not (List.exists (fun (bound, _) -> term_equal v bound) env.binders)) rigid
    && match matched_capture rigid value tm with
       | Some (terms, types) ->
           (match Option.bind (Syntax.instantiate_opt types value) (Syntax.substitute_opt terms) with
            | Some instance -> Kernel.alpha_equal instance tm
            | None -> false)
       | None -> false

let rec destructure ?(category = "binder") options scope env tm =
  let rec size = function
    | Mixfix.Application (f, x) -> 1 + size f + size x
    | Abstraction (_, body) -> 1 + size body
    | Fold (cons, nil, _) -> 1 + size cons + size nil
    | Scalar (zero, one, positive, _) -> 1 + size zero + size one + size positive
    | Characters (cons, nil, element, _) -> 1 + size cons + size nil + size element
    | Parameter _ | Constant _ | Captured _ | Local _ | Binary _ | Call _ -> 1 in
  let views = List.filter_map (fun notation -> match Mixfix.pattern_parts notation with
      | Some (own, body_slot, template) when own = category ->
          (* A binder slot binds a variable or a pattern of [binder]; a
             category slot binds a pattern of its category. *)
          let slots = List.filter_map (fun item ->
              Option.map (fun slot -> slot, Mixfix.slot_category item) (Mixfix.pattern_slot item)) notation.Mixfix.pattern in
          let parts = ref [] and body = ref None in
          (* A template matches a term only where their shapes agree, so
             the catch-all stands for every disagreement. *)
          let[@warning "-4"] rec matches template tm =
            Work_budget.step ();
            match template, tm with
            | Mixfix.Parameter slot, tm when slot = body_slot ->
                (match !body with None -> body := Some tm; true | Some previous -> Kernel.alpha_equal previous tm)
            | Constant name, Kernel.Constant (constant, _) -> constant.name = name
            | Captured capture, tm -> captured_at options.context env capture.value tm
            | Application (f, x), Kernel.Application (g, y, _) -> matches f g && matches x y
            | Abstraction (slot, inner), Kernel.Abstraction (v, t, _) when List.assoc_opt slot slots = Some None ->
                parts := (slot, Variable_view (var_term v)) :: !parts; matches inner t
            | Abstraction (slot, inner), tm when List.mem_assoc slot slots ->
                let category = Option.value (List.assoc slot slots) ~default:"binder" in
                (match destructure ~category options scope env tm with
                 | Some (view, t) -> parts := (slot, view) :: !parts; matches inner t
                 | None -> false)
            | _ -> false in
          if matches template tm then Option.map (fun body -> size template, (Pattern_view (notation, !parts), body)) !body else None
      | Some _ | None -> None) (printable_notations options scope) in
  (* Of the patterns that match, the largest template prints, so the rest of
     a tuple continues it rather than nesting another tuple inside. *)
  List.fold_left (fun best (size, view) -> match best with
      | Some (largest, _) when largest >= size -> best
      | _ -> Some (size, view)) None views |> Option.map snd

(** The variables a pattern binds, in order. *)
let rec view_variables = function
  | Variable_view v -> [v]
  | Pattern_view (notation, parts) ->
      List.concat_map (fun item ->
          Option.fold ~none:[] ~some:(fun slot -> view_variables (List.assoc slot parts)) (Mixfix.pattern_slot item))
        notation.Mixfix.pattern

(** The namespace a notation is declared in. *)
let declaring_namespace notation =
  match List.rev (Ident.components notation.Mixfix.name) with
  | [] -> []
  | _ :: parents -> List.rev parents

(** Whether a notation is declared alongside the one this term is an operand
    of. *)
let in_family env notation = env.family = Some (declaring_namespace notation)

(** Invert application and abstraction templates using the original bound
    variables. A fold of a sequence slot inverts against a list spine
    anywhere in the template, its elements written with the slot's
    separator, as [SELECT #0, #1 FROM q] is. Every argument is a strict
    subterm, so printing terminates. The parsed round trip below rejects
    capture, shadowing and ambiguity. *)
let term_notation options scope env tm =
  let candidates = printable_notations options scope in
  (* A binder slot matched against a pattern abstraction rather than an
     abstraction: what the pattern binds, for the candidate being matched. *)
  let views = ref [] and binder_slots = ref [] in
  (* The spelling of each character and string slot the candidate matched;
     the string slots whose element template is being matched, and the
     character the element spelled. *)
  let spelled = ref [] and elements = ref [] and element = ref None in
  (* The elements each sequence slot of the candidate matched. *)
  let sequences = ref [] in
  (* The binder slots labelling several abstractions of the candidate's
     template, and the term the candidate's instance is matched against. *)
  let shared_slots = ref [] and whole = ref tm in
  (* The binders slot of a candidate that binds its variables by nesting a
     quantifier within one instance, and the variables it matched. *)
  let quantified_slot = ref None and quantified = ref [] in
  (* A constant that one notation writes at some type, whether captured
     there or named alone at its declared type, and another's operator
     captures at a strictly more specific type matching this occurrence
     belongs, here, to the more specific: [≠] is written of [=] at any type,
     but [⇔] is [=] at [prop], so [¬(p ⇔ q)] is not written [p ≠ q]; and
     [∈] is membership at any type, but a separation logic's [⊨] is
     membership of its resources in assertions, so a resource's membership
     is written [⊨] and a word's [∈], wherever either notation is declared. *)
  let instance general specific = Option.is_some (Syntax.type_match_opt general specific []) in
  let dominated name declared actual =
    List.exists (function
        | _, Some specific -> instance declared specific && not (instance specific declared) && instance specific actual
        | _, None -> false) (Hashtbl.find_all (operators candidates) name) in
  (* A template matches a term only where their shapes agree, so the
     catch-all stands for every disagreement. *)
  let[@warning "-4"] rec match_ bindings template tm =
    Work_budget.step ();
    match template, tm with
    | Mixfix.Parameter slot, tm -> bind_slot Kernel.alpha_equal slot tm bindings
    | Captured {value = Kernel.Constant (constant, declared); _}, Kernel.Constant _ when dominated constant.name declared (type_of tm) -> None
    | Captured capture, tm -> if captured_at options.context env capture.value tm then Some bindings else None
    | Constant name, Kernel.Constant (constant, actual)
      when constant.name = name && Dictionary.arguments options.context name = [] ->
        if dominated name (constant_type options.context.signature name) actual then None else Some bindings
    (* A method's dictionaries stand between it and its template's
       arguments, so the head of a notation matches through them. *)
    | Constant name, Kernel.Application _ when (match visible options env tm with
        | Some (c, _, []) -> c = name
        | _ -> false) -> Some bindings
    (* The longest run of the quantifier over abstractions whose innermost
       body matches, as [∃x. ∃y. P ∧ z = (x, y)] is [{(x, y) | x y. P}]. *)
    | Application (f, Abstraction (slot, body)), Kernel.Application (_, Kernel.Abstraction _, _)
      when !quantified_slot = Some slot ->
        let rec run levels tm = match tm with
          | Kernel.Application (head, Kernel.Abstraction (variable, inner, _), _) when match_ [] f head <> None ->
              run ((var_term variable, inner) :: levels) inner
          | _ -> levels in
        let rec longest = function
          | [] -> None
          | ((_, innermost) :: _) as levels ->
              let variables = List.rev_map fst levels in
              (match Option.bind (bind_slot Kernel.alpha_equal slot (List.hd variables) bindings)
                       (fun bindings -> match_ bindings body innermost) with
               | Some _ as matched -> quantified := variables; matched
               | None -> longest (List.tl levels)) in
        longest (run [] tm)
    | Application (f, x), Kernel.Application (head, argument, _) ->
        Option.bind (match_ bindings f head) (fun bindings -> match_ bindings x argument)
    | Binary (one, bit0, bit1, slot), tm ->
        (match binary one bit0 bit1 tm with
         | Some (_ :: _ :: _) -> bind_slot Kernel.alpha_equal slot tm bindings
         | _ -> None)
    | Scalar (zero, one, positive, slot), tm ->
        Option.bind (scalar zero one positive slot tm) (fun character ->
            if List.mem slot !elements then element := Some character
            else spelled := (slot, Lexer.quote_character character) :: !spelled;
            Some bindings)
    | Characters (cons, nil, element_template, slot), tm ->
        (* The characters of a fold of [cons] ending in [nil], each element
           spelling one through the slot's scalar. *)
        let rec characters tm =
          Work_budget.step ();
          if match_ [] nil tm <> None then Some []
          else match tm with
            | Kernel.Application (Kernel.Application (head, first, _), rest, _) when match_ [] cons head <> None ->
                let outer = !elements in
                elements := slot :: outer;
                element := None;
                let matched = match_ [] element_template first in
                elements := outer;
                (match matched, !element with
                 | Some _, Some character -> Option.map (fun rest -> character :: rest) (characters rest)
                 | _ -> None)
            | _ -> None in
        Option.map (fun characters ->
            let buffer = Buffer.create 16 in
            List.iter (Buffer.add_utf_8_uchar buffer) characters;
            spelled := (slot, Lexer.quote (Buffer.contents buffer)) :: !spelled;
            bindings) (characters tm)
    | Fold (cons, nil, slot), tm ->
        (* The elements of a spine of [cons] ending in [nil]; the slot
           stands for the whole spine, so a second fold of it agrees. *)
        let rec spine bindings acc tm =
          Work_budget.step ();
          match match_ bindings nil tm with
          | Some bindings -> Some (bindings, List.rev acc)
          | None -> match tm with
            | Kernel.Application (Kernel.Application (head, first, _), rest, _) ->
                Option.bind (match_ bindings cons head) (fun bindings -> spine bindings (first :: acc) rest)
            | _ -> None in
        Option.bind (spine bindings [] tm) (fun (bindings, items) ->
            sequences := (slot, items) :: List.remove_assoc slot !sequences;
            bind_slot Kernel.alpha_equal slot tm bindings)
    | Local name, tm -> (match List.assoc_opt name bindings with
        | Some variable when Kernel.alpha_equal variable tm -> Some bindings
        | _ -> None)
    | Abstraction (name, body), Kernel.Abstraction (variable, term, _) when not (List.mem name !binder_slots) ->
        (* A binder local to the template is in scope only in its body.
           A sibling abstraction can reuse its name, even at another type. *)
        Option.map (List.remove_assoc name) (match_ ((name, var_term variable) :: bindings) body term)
    | Abstraction (slot, body), Kernel.Abstraction (variable, term, _) when List.mem slot !shared_slots ->
        (* Every abstraction the slot labels binds one variable: the first
           one's, or a variant of it where that is free in the term, and the
           others are renamed to it unless it is free in them. *)
        (match List.assoc_opt slot bindings with
         | None ->
             let common = if is_free_in (var_term variable) !whole then variant (free_variables !whole) (var_term variable) else var_term variable in
             let term = if term_equal common (var_term variable) then term else substitute [common, variable] term in
             match_ ((slot, common) :: bindings) body term
         | Some (Kernel.Variable _ as common) when term_equal common (var_term variable) -> match_ bindings body term
         | Some (Kernel.Variable _ as common) when type_equal (type_of common) variable.var_ty && not (is_free_in common tm) ->
             match_ bindings body (substitute [common, variable] term)
         | Some _ -> None)
    | Abstraction (slot, body), Kernel.Abstraction (variable, term, _) ->
        Option.bind (bind_slot Kernel.alpha_equal slot (var_term variable) bindings)
          (fun bindings -> match_ bindings body term)
    | Abstraction (slot, body), tm when List.mem slot !binder_slots ->
        (match destructure options scope env tm with
         | Some (view, inner) ->
             views := (tm, view) :: !views;
             Option.bind (bind_slot Kernel.alpha_equal slot tm bindings) (fun bindings -> match_ bindings body inner)
         | None -> None)
    | _ -> None
  (* The character whose code a scalar template writes: 0 or 1 by its own
     templates, and otherwise the binary numeral its positive template
     spells, at least 2; only a Unicode scalar value is a character, so a
     numeral of more than 21 bits, which might not fit an [int], is none. *)
  and scalar zero one positive slot tm =
    let code =
      if match_ [] zero tm <> None then Some 0
      else if match_ [] one tm <> None then Some 1
      else
        (* The digits sit at a numeral of this slot within the application
           spine of the positive template; no other shape holds them. *)
        let[@warning "-4"] rec digits template tm = match template, tm with
          | Mixfix.Binary (one, bit0, bit1, other), tm when other = slot ->
              (match binary one bit0 bit1 tm with
               | Some (_ :: _ :: _ as bits) when List.length bits <= 21 -> Some bits
               | _ -> None)
          | Application (f, x), Kernel.Application (g, y, _) ->
              (match digits f g with Some bits -> Some bits | None -> digits x y)
          | _ -> None in
        (* The positive template matches with the digits in place of its
           numeral, which it otherwise leaves unconstrained. *)
        Option.bind (digits positive tm) (fun bits ->
            (* Only the numeral itself and the applications above it change. *)
            let[@warning "-4"] rec without_numeral = function
              | Mixfix.Binary (_, _, _, other) when other = slot -> Mixfix.Parameter slot
              | Application (f, x) -> Application (without_numeral f, without_numeral x)
              | template -> template in
            match match_ [] (without_numeral positive) tm with
            | Some _ -> Some (int_of_string (Mixfix.decimal bits))
            | None -> None) in
    Option.bind code (fun code -> if Uchar.is_valid code then Some (Uchar.of_int code) else None)
  (* The binary digits a numeral template spells, most significant first. *)
  and binary one bit0 bit1 tm =
    let rec digits suffix tm =
      match match_ [] one tm with
      | Some _ -> Some (true :: suffix)
      | None -> match tm with
        | Kernel.Application (head, rest, _) ->
            let digit = if match_ [] bit0 head <> None then Some false
              else if match_ [] bit1 head <> None then Some true else None in
            Option.bind digit (fun digit -> digits (digit :: suffix) rest)
        | Kernel.Variable _ | Constant _ | Abstraction _ -> None in
    digits [] tm in
  (* An iterated notation collects the run of instances nested through its
     final slot that agree on every other slot, as [∀x y. P]. *)
  let rec chain template binders final bindings =
    let outer = List.filter (fun (slot, _) -> slot <> binders && slot <> final) bindings in
    whole := List.assoc final bindings;
    match match_ outer template !whole with
    | Some inner ->
        let variables, innermost = chain template binders final inner in
        List.assoc binders inner :: variables, innermost
    | None -> [], bindings in
  (* Of the notations that match, the one covering most of the term is
     preferred, as [s ≠ t] is to [¬(s = t)], then one whose spelling means
     nothing else in scope, so that [∧] is not displayed by a theory's [⊕]
     that also means something else, then the nearest, then the most
     specific, as [⇔] is of [=] at [prop]. *)
  let rec size = function
    | Mixfix.Application (f, x) -> 1 + size f + size x
    | Abstraction (_, body) -> 1 + size body
    | Fold (cons, nil, _) -> 1 + size cons + size nil
    | Scalar (zero, one, positive, _) -> 1 + size zero + size one + size positive
    | Characters (cons, nil, element, _) -> 1 + size cons + size nil + size element
    | Parameter _ | Constant _ | Captured _ | Local _ | Binary _ | Call _ -> 1 in
  let rec labels slot = function
    | Mixfix.Abstraction (other, body) -> Bool.to_int (other = slot) + labels slot body
    | Application (f, x) | Fold (f, x, _) -> labels slot f + labels slot x
    | Parameter _ | Constant _ | Captured _ | Local _ | Binary _ | Scalar _ | Characters _ | Call _ -> 0 in
  (* The forms of template this inversion starts from. *)
  let matchable = function
    | Mixfix.Constant _ | Captured _ | Application _ | Abstraction _ | Binary _ | Characters _ -> true
    | Parameter _ | Local _ | Fold _ | Scalar _ | Call _ -> false in
  let matches = List.filter_map (fun notation -> match Mixfix.term_template notation with
      | Some template when matchable template ->
          binder_slots := List.filter_map Mixfix.binding_slot notation.pattern;
          shared_slots := List.filter (fun slot -> labels slot template > 1) !binder_slots;
          quantified_slot := Option.map fst (Mixfix.quantified notation);
          quantified := [];
          whole := tm;
          views := [];
          spelled := [];
          sequences := [];
          Option.map (fun bindings -> match Mixfix.iteration notation with
              | None -> notation, bindings, !quantified, !views, !spelled, !sequences
              | Some (binders, final) ->
                  let inner, innermost = chain template binders final bindings in
                  notation, (final, List.assoc final innermost) :: List.remove_assoc final bindings,
                  List.assoc binders bindings :: inner, !views, !spelled, !sequences)
            (match_ [] template tm)
      | Some _ | None -> None) (notations_for options scope tm) in
  (* An argument outside a binder's declared scope cannot mention it. *)
  let matches = List.filter (fun (notation, bindings, variables, views, _, _) ->
      List.for_all (fun (binder, slot) ->
          let bound = if variables <> [] then variables
            else [List.assoc binder bindings] in
          let bound = List.concat_map (fun bound -> match List.assq_opt bound views with
              | Some view -> view_variables view
              | None -> [bound]) bound in
          let argument = List.assoc slot bindings in
          not (List.exists (fun variable -> is_free_in variable argument) bound))
        (Mixfix.exposed notation)) matches in
  (* Of two templates of one size, the one with fewer slots fixes more of the
     term, as [[x ↦ y]] fixes the map that [m(x ↦ y)] leaves open. *)
  let rec slots = function
    | Mixfix.Parameter _ -> 1
    | Application (f, x) | Fold (f, x, _) -> slots f + slots x
    | Abstraction (_, body) -> slots body
    | Binary _ | Scalar _ | Characters _ | Constant _ | Captured _ | Local _ | Call _ -> 0 in
  let shared = shares_spelling options scope in
  let rank (notation, _, _, _, _, _) = match Mixfix.term_template notation with
    | Some template ->
        (- size template, slots template, Bool.to_int (shared notation && not (in_family env notation)),
         Notation.proximity scope notation, generality notation)
    | None -> (0, 0, 0, 0, 0) in
  (* A numeral slot is printed as the digits its binary template spells. *)
  let rec numerals = function
    | Mixfix.Binary (one, bit0, bit1, slot) -> [slot, (one, bit0, bit1)]
    | Application (f, x) | Fold (f, x, _) -> numerals f @ numerals x
    | Abstraction (_, body) -> numerals body
    | Scalar _ | Characters _ | Parameter _ | Constant _ | Captured _ | Local _ | Call _ -> [] in
  (* Each match ranked once, rather than at every comparison. *)
  match List.map (fun matched -> rank matched, matched) matches
        |> List.stable_sort (fun (left, _) (right, _) -> compare left right) |> List.map snd with
  | (notation, bindings, variables, views, spelled, sequences) :: _ ->
      let digits = match Mixfix.term_template notation with
        | Some template -> List.filter_map (fun (slot, (one, bit0, bit1)) ->
            Option.map (fun bits -> slot, Mixfix.decimal bits) (binary one bit0 bit1 (List.assoc slot bindings)))
            (numerals template)
        | None -> [] in
      let digits = spelled @ digits in
      Some (notation, bindings, variables, digits, views, sequences)
  | [] -> None

(** What a translated notation's slot is printed from: a term, or the
    production of a category slot with the values of its own slots. *)
type printed = Printed_term of term | Printed_node of Mixfix.t * printed list

(** Invert a translated notation: an equation whose body matches the term
    gives the values of the notation's slots, a call in the body inverting
    the callee on the subterm it stands for. Calls never stand at the root
    of a body, so inversion descends. Each inversion also counts the nodes
    of the term its templates cover, the callees' included. *)
let translated options scope display_env tm =
  let notations = Notation.mixfixes (Notation.in_scope scope options.context.notation) in
  let find name = List.find_opt (fun notation -> Ident.to_string notation.Mixfix.name = name) notations in
  let rec equal left right = match left, right with
    | Printed_term left, Printed_term right -> Kernel.alpha_equal left right
    | Printed_node (left, values), Printed_node (right, others) ->
        left.Mixfix.name = right.Mixfix.name && List.length values = List.length others && List.for_all2 equal values others
    | Printed_term _, Printed_node _ | Printed_node _, Printed_term _ -> false in
  let bind variable value (env, covered) = match List.assoc_opt variable env with
    | None -> Some ((variable, value) :: env, covered)
    | Some previous when equal previous value -> Some (env, covered + 1)
    | Some _ -> None in
  let cover (env, covered) = Some (env, covered + 1) in
  let rec invert notation tm =
    Work_budget.step ();
    match Mixfix.translation_equations notation with
    | Some equations ->
      (* Of the equations that invert, the most specific prints: the one
         whose templates cover most of the term, as the punned [~l] covers
         the variable [l] that the general [~l:e] leaves to a slot. Of
         those, the one recovering the most syntax prints, so a triple is
         not a pair with a pair inside. *)
      let rec size = function
        | Printed_term _ -> 1
        | Printed_node (_, values) -> 1 + List.fold_left (fun total value -> total + size value) 0 values in
      let rank (values, covered) = (- covered, - List.fold_left (fun total value -> total + size value) 0 values) in
      List.filter_map (fun (equation : Mixfix.equation) ->
        Option.bind (matches ([], 0) [] equation.body tm) (fun (env, covered) ->
            let value variable = List.assoc_opt variable env in
            let rec all = function
              | [] -> Some []
              | argument :: rest -> Option.bind (match argument with
                  | Mixfix.Variable variable -> value variable
                  | Construct (production, variables) ->
                      Option.bind (find production) (fun production ->
                          let values = List.map value variables in
                          if List.for_all Option.is_some values then Some (Printed_node (production, List.map Option.get values))
                          else None)) (fun head -> Option.map (fun tail -> head :: tail) (all rest)) in
            Option.map (fun values -> values, covered) (all equation.arguments))) equations
      |> List.map (fun inverted -> rank inverted, inverted)
      |> List.stable_sort (fun (left, _) (right, _) -> compare left right)
      |> (function (_, best) :: _ -> Some best | [] -> None)
    | None -> None
  (* A template inverts only where its shape and the term's agree, so the
     catch-all stands for every disagreement. *)
  and[@warning "-4"] matches state locals template tm = match template, tm with
    | Mixfix.Parameter variable, tm -> bind variable (Printed_term tm) state
    | Constant name, Kernel.Constant (constant, _) when constant.name = name && Dictionary.arguments options.context name = [] -> cover state
    | Captured capture, tm -> if captured_at options.context display_env capture.value tm then cover state else None
    | Application (f, x), Kernel.Application (head, argument, _) ->
        Option.bind (cover state) (fun state -> Option.bind (matches state locals f head) (fun state -> matches state locals x argument))
    | Abstraction (name, body), Kernel.Abstraction (variable, inner, _) ->
        Option.bind (cover state) (fun state -> matches state ((name, variable) :: locals) body inner)
    | Local name, tm -> (match List.assoc_opt name locals with Some variable when term_equal (var_term variable) tm -> cover state | _ -> None)
    | Call (callee, arguments), tm ->
        Option.bind (find callee) (fun callee ->
            Option.bind (invert callee tm) (fun (values, covered) ->
                if List.length values <> List.length arguments then None
                else List.fold_left2 (fun state argument value -> Option.bind state (fun state ->
                    Option.bind (Mixfix.parameter_name argument) (fun variable -> bind variable value state)))
                    (Some (fst state, snd state + covered)) arguments values))
    | _ -> None in
  List.find_map (fun notation ->
      if Mixfix.is_translation notation then Option.map (fun (values, _) -> notation, values) (invert notation tm) else None)
    (printable_notations options scope)

(** The constructors of each printable case declaration by its combinator,
    in the order of the printable notations; computed once per printable
    list, as {!operators} is, since every application of a constant asks. *)
let case_cache : (Mixfix.t list, (string, string list) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(==)

let cases printable =
  Identity_cache.find_or_compute case_cache printable (fun () ->
      let table = Hashtbl.create 16 in
      (* Added last first, so that each combinator's entries list in order. *)
      List.iter (fun notation ->
          Work_budget.step ();
          Option.iter (fun (combinator, constructors) -> Hashtbl.add table combinator constructors)
            (Mixfix.case_constructors notation)) (List.rev printable);
      table)

(** A combinator of a case declaration in scope applied to a function of
    each constructor's fields and to a scrutinee: the scrutinee and, for each
    arm, the constructor, its type, the variables its fields are printed as,
    the body, and the environment the body is printed in. *)
let case_expression options scope env tm =
  let head, arguments = Syntax.strip_applications tm in
  match head with
  | Kernel.Constant ({name; _}, _) ->
      List.find_map (fun constructors ->
          if List.length arguments <> List.length constructors + 1 then None else
              let functions = List.filteri (fun index _ -> index < List.length constructors) arguments in
              let scrutinee = List.nth arguments (List.length constructors) in
              let rec fields = function
                | Type_application (s, [_; result], _) when symbol_equal s Syntax.function_symbol -> 1 + fields result
                | Type_application _ | Type_variable _ -> 0 in
              let arm constructor f =
                let ty = match constant_type_opt options.context.signature constructor with Some ty -> ty | None -> type_of scrutinee in
                let rec peel count env variables tm =
                  if count = 0 then Some (List.rev variables, tm, env)
                  else match tm with
                    | Kernel.Abstraction (v, body, _) ->
                        let printed = binder_name options scope env (var_term v) [body] in
                        peel (count - 1) (bind env (var_term v) printed) ((var_term v, printed) :: variables) body
                    | Kernel.Variable _ | Constant _ | Application _ -> None in
                Option.map (fun (variables, body, env) -> constructor, ty, variables, body, env)
                  (peel (fields ty) env [] f) in
              let arms = List.map2 arm constructors functions in
              if List.for_all Option.is_some arms then Some (scrutinee, List.map Option.get arms) else None)
        (Hashtbl.find_all (cases (printable_notations options scope)) name)
  | Kernel.Variable _ | Application _ | Abstraction _ -> None

(** Whether a closed term is written as a literal pattern is: by a notation
    of one numeral, character or string slot, or of one token whose meaning
    is not a constructor, or by a prefix operator, such as [-], on one of
    those. *)
let literal_pattern options scope env tm =
  let constructor tm = match Syntax.as_constant (fst (Syntax.strip_applications tm)) with
    | Some (name, _) -> Syntax_context.is_constructor options.context name
    | None -> false in
  (* A literal pattern is recognised by the shape of its notation alone. *)
  let[@warning "-4"] atomic tm = match term_notation options scope env tm with
    | Some ({Mixfix.pattern = [ (Mixfix.Numeral _ | Character _ | Text _) ]; _}, _, _, _, _, _) -> true
    | Some ({Mixfix.pattern = [ Mixfix.Literal _ ]; expansion = Term _; _}, _, _, _, _, _) -> not (constructor tm)
    | _ -> false in
  free_variables tm = []
  && (atomic tm
      (* A prefixed literal is a literal and one argument; nothing else is. *)
      || ((match term_notation options scope env tm with
           | Some ({Mixfix.pattern = [ Mixfix.Literal _; Argument (slot, _) ]; _}, bindings, _, _, _, _) ->
               atomic (List.assoc slot bindings)
           | _ -> false) [@warning "-4"]))

(** A chain of two or more Boolean cases testing one scrutinee against
    distinct literals by its type's equality test, [if x == l₁ then b₁ else
    if x == l₂ then b₂ else d], as a case by literals compiles to: the
    scrutinee, each literal with its body, and the default. *)
let literal_case options scope env tm =
  let boolean tm = match case_expression options scope env tm with
    | Some (condition, [ (yes, _, [], truth, _); (no, _, [], falsity, _) ]) -> Some (yes, no, condition, truth, falsity)
    | _ -> None in
  (* A test is an application of a binary function; nothing else is one. *)
  let[@warning "-4"] tested condition = match condition with
    | Kernel.Application (Kernel.Application (test, value, _), literal, _) when free_variables literal = [] ->
        Some (test, value, literal)
    | _ -> None in
  match Option.bind (boolean tm) (fun (yes, no, condition, _, _) ->
      Option.map (fun tested -> yes, no, tested) (tested condition)) with
  | None -> None
  | Some (yes, no, (test, value, _)) ->
      match Literal_equality.find options.context (type_of value) with
      | Error _ -> None
      | Ok equality ->
          let named term = fst (Syntax.destruct_constant term) in
          if not (Kernel.alpha_equal equality.test test && yes = named equality.truth && no = named equality.falsity)
          then None
          else
            let rec chain arms tm =
              match boolean tm with
              | Some (yes', no', condition, truth, falsity) when yes' = yes && no' = no ->
                  (match tested condition with
                   | Some (test', value', literal)
                     when Kernel.alpha_equal test' test && Kernel.alpha_equal value' value
                          && literal_pattern options scope env literal
                          && not (List.exists (fun (seen, _) -> Kernel.alpha_equal seen literal) arms) ->
                       chain ((literal, truth) :: arms) falsity
                   | _ -> List.rev arms, tm)
              | _ -> List.rev arms, tm in
            match chain [] tm with
            | (_ :: _ :: _ as arms), default -> Some (value, arms, default)
            | _ -> None

(** The head of an iterated application, as far as instantiating types
    preserves it, with the number of arguments: only a term with the head of
    an alias's value can be an instance of it. *)
type head = Constant_head of int | Variable_head of string | Abstraction_head

let head_key tm =
  let head, arguments = Syntax.strip_applications tm in
  let head = match head with
    | Kernel.Constant (symbol, _) -> Constant_head symbol.stamp
    | Kernel.Variable { var_name = name; _ } -> Variable_head name
    | Kernel.Abstraction _ | Kernel.Application _ -> Abstraction_head in
  head, List.length arguments

(** The aliases of a table, indexed by the head of their values and each
    with its type and free variables.  Every subterm of a display looks its
    candidates up here, so the index is built once per table and kept in a
    small domain-local cache compared by identity. *)
let alias_cache : (Term_alias.t, (head * int, (string * term * simple_type * term list) list) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:4 ~same:(==)

let alias_index aliases =
  Identity_cache.find_or_compute alias_cache aliases (fun () ->
      let index = Hashtbl.create 64 in
      List.iter (fun (name, value) ->
          let key = head_key value in
          let previous = Option.value ~default:[] (Hashtbl.find_opt index key) in
          Hashtbl.replace index key ((name, value, type_of value, free_variables value) :: previous))
        (List.rev (Term_alias.bindings aliases));
      index)

(** Invert a named expansion only at its actual type instance and with the
    captured variables unchanged. The whole-term round trip below additionally
    checks binding scope; typed fallback leaves aliases expanded. *)
let named_expansion options scope env tm =
  if options.print_types then None else
  Option.value ~default:[] (Hashtbl.find_opt (alias_index options.context.aliases) (head_key tm))
  |> List.filter_map (fun (name, value, value_type, value_frees) ->
      Work_budget.step ();
      (* A view of an operation with a class context of its own holds its
         dictionaries generic, and meets whatever dictionary the term has
         there, as a notation's capture does. *)
      let matched =
        if List.exists (Dictionary.generic options.context) value_frees then captured_at options.context env value tm
        else
          match Syntax.type_match_opt value_type (type_of tm) [] with
          | Some types -> capture_unbound env value && instance_of types value value_frees tm
          | None -> false in
      if not matched then None
      else
        let text = constant_display ~avoid:env.avoid env.literal scope (has_constant options) name in
        if readable_constant ~avoid:env.avoid env.literal scope (has_constant options) name then Some text else None)
  |> List.sort (fun left right -> let n = compare (String.length left) (String.length right) in
      if n = 0 then String.compare left right else n)
  |> function first :: _ -> Some first | [] -> None

(** A term that a type ascription can pin down: a value that mentions no
    variable other than a dictionary. *)
let closed options tm =
  (match tm with Kernel.Variable _ -> false | Kernel.Constant _ | Application _ | Abstraction _ -> true)
  && not (type_equal (type_of tm) prop_type)
  && List.for_all (fun v -> Dictionary.class_of options.context (type_of v) <> None) (free_variables tm)

(** A constant that is not a function, at an instance of a declared type
    with type variables, as [Leaf : tree colour] of [Leaf : tree α]: its
    type, which an application's argument does not always fix, is all an
    ascription can add to it. *)
let polymorphic_value options tm = match tm with
  | Kernel.Constant ({name; _}, ty) ->
      Option.is_none (Syntax.as_function_type ty)
      && (match constant_type_opt options.context.signature name with
          | Some declared -> type_variables declared <> []
          | None -> false)
  | Kernel.Variable _ | Application _ | Abstraction _ -> false

(** Explicit syntax distinguishes constants, typed variables and binders.
    Quoted names preserve arbitrary bytes, independently of notation tables. *)

let rec pp_exact fmt tm =
  Work_budget.step ();
  match tm with
  | Kernel.Variable { var_name = name; var_ty = ty; _ } -> Format.fprintf fmt "@@v(%s, %a)" (Lexer.quote name) pp_exact_type ty
  | Kernel.Constant ({name = name; _}, ty) -> Format.fprintf fmt "@@c(%s, %a)" (Lexer.quote name) pp_exact_type ty
  | Kernel.Application (f, x, _) -> Format.fprintf fmt "(%a %a)" pp_exact f pp_exact x
  | Kernel.Abstraction (v, b, _) -> Format.fprintf fmt "@@abs(%a, %a)" pp_exact (var_term v) pp_exact b

(** Explicit syntax for a subterm inside the binders of [env], each of whose
    variables is written by the name its binder is printed with, so that the
    binder, printed with its notation, still binds it. An explicit
    abstraction binding the same name hides the outer binder. *)
let rec pp_exact_in env fmt tm =
  Work_budget.step ();
  match tm with
  | Kernel.Variable _ -> (match Syntax.assoc_term tm env.binders with
      | Some printed -> Format.pp_print_string fmt printed
      | None -> pp_exact fmt tm)
  | Kernel.Constant _ -> pp_exact fmt tm
  | Kernel.Application (f, x, _) -> Format.fprintf fmt "(%a %a)" (pp_exact_in env) f (pp_exact_in env) x
  | Kernel.Abstraction (v, b, _) ->
      let name = v.var_name and _ = v.var_ty in
      let env = {env with binders = List.filter (fun (_, printed) -> printed <> name) env.binders} in
      Format.fprintf fmt "@@abs(%a, %a)" pp_exact (var_term v) (pp_exact_in env) b

(** Whether a notation is an atom that opens with an operand, as
    [T^[k](x)] and [x⁻¹] are. *)
let operand_atom notation =
  notation.Mixfix.precedence = atom_prec
  && (match notation.pattern with
      | Mixfix.Argument _ :: _ -> true
      | (Literal _ | Binder _ | Binders _ | Sequence _ | Numeral _ | Character _ | Text _ | Category _) :: _ | [] -> false)

(** The positions of a production's slots of its own category, which hold
    the earlier elements of a list, as [earlier] does in
    [arguments ::= earlier:arguments "~" label:1001]. *)
let element_heads notation = match notation.Mixfix.expansion with
  | Mixfix.Production category ->
      List.concat (List.mapi (fun index item ->
          if Mixfix.slot_category item = Some category then [index] else []) notation.pattern)
  | Term _ | Type _ | Equations _ | Cases _ | Pattern _ -> []

(** Whether a notation is parenthesised in a context of the given
    precedence between the given edges. Precedence alone does not settle
    every grouping: an operand at its operator's own precedence whose
    notation opens with an argument that reads that operator's term, as the
    right operand [x ⋅ x] of a right-associative [•] at the precedence of the
    left-associative [⋅], would otherwise read back either way. An argument
    of an application ([~argument]) that is an atom opening with an operand
    and going on to further operands is parenthesised for its reader, as in
    [f (T^[k](x))], though [f T^[k](x)] reads back the same; a mark alone
    after the operand is not, as in [f x⁻¹]. *)
let grouping ?(argument = false) env (left, right) prec notation =
  let leading = function first :: _ -> Mixfix.argument_precedence first | [] -> None in
  let absorbs edge argument = match edge, argument with
    | Some outer, Some argument -> argument <= outer
    | _ -> false in
  let operand = function
    | Mixfix.Literal _ -> false
    | Argument _ | Binder _ | Binders _ | Sequence _ | Numeral _ | Character _ | Text _ | Category _ -> true in
  prec > notation.Mixfix.precedence
  || absorbs left (leading notation.pattern)
  || absorbs right (leading (List.rev notation.pattern))
  || (env.parenthesise && prec > 0 && notation.precedence < atom_prec)
  || (argument && operand_atom notation && List.exists operand (List.tl notation.pattern))

(** The environment of the operand a notation prints in the given item of
    its pattern. An operand opening the pattern is followed by the rest of
    the notation's term, which a notation ending the operand could absorb,
    and one closing it is preceded by the rest; an operand at either end
    also inherits the notation's own edges, unless the notation is
    parenthesised. *)
let operand_env env (left, right) parenthesised notation item =
  let pattern = notation.Mixfix.pattern in
  let last = List.length pattern - 1 in
  let index = Option.value ~default:(-1) (List.find_index (fun other -> other == item) pattern) in
  let left, right = if parenthesised then None, None else left, right in
  let outer edge = if index = 0 || index = last then edge else None in
  let own applies = if applies then Some notation.precedence else None in
  let join left right = match left, right with
    | Some left, Some right -> Some (max left right)
    | edge, None | None, edge -> edge in
  { env with left_edge = join (outer left) (own (index = last && index > 0));
             right_edge = join (outer right) (own (index = 0 && index < last));
             family = Some (declaring_namespace notation) }

(** The environment of an operand of an application between the given
    edges, at the given precedence: an operand before the last is followed
    by the next, at application precedence, and the last by whatever follows
    the application, unless it is parenthesised. A notation ending in a slot
    below atom precedence, as [TABLE t] does, would absorb what follows it,
    so it is grouped there: [Cross (TABLE t) (TABLE u)]. An argument, as
    against the function applied, is marked so ({!grouping}). *)
let applied ?(argument = false) env (_, right) prec ~last =
  {env with left_edge = None; right_edge = (if not last then Some app_prec else if prec > app_prec then None else right);
            family = None; argument}

(** The variable and body of a function that prints as a section of an
    infix operator with a placeholder, [(· ≤ n)] or [(a - ·)]: its body is
    an infix notation's term of which the bound variable is exactly one
    operand, the left one of the outermost operator, or of a chain of
    left-associative operators of its precedence, as in [(· + a + b)], and
    otherwise appears nowhere; or likewise the right operand, as in
    [(a + b + ·)], through the right-associative ones, as in [(a ^ b ^ ·)].
    This is what the reader's section productions accept. A function whose
    binder is written with its type has no section, nor has one in a display
    limited to ASCII, which has no spelling of the placeholder. *)
let section_view options scope env tm =
  match tm with
  | Kernel.Abstraction (bound, (Kernel.Application _ as body), _)
    when options.unicode && is_free_in (var_term bound) body
         && not (options.print_types || env.annotated
                 || Dictionary.class_of options.context (type_of (var_term bound)) <> None) ->
      let v = var_term bound in
      let infix t = match term_notation options scope env t with
        | Some (notation, bindings, _, _, _, _) when notation.Mixfix.precedence < Mixfix.application_precedence ->
            Option.map (fun ((left, left_precedence), (right, right_precedence)) ->
                notation.precedence, left_precedence, right_precedence, List.assoc left bindings, List.assoc right bindings)
              (Mixfix.infix_operands notation)
        | Some _ | None -> None in
      let rec leading level t = match infix t with
        | Some (precedence, left_precedence, _, left, right) when precedence = level ->
            not (is_free_in v right) && (term_equal left v || (left_precedence = level && leading level left))
        | Some _ | None -> false in
      let rec trailing level t = match infix t with
        | Some (precedence, _, right_precedence, left, right) when precedence = level ->
            not (is_free_in v left) && (term_equal right v || (right_precedence = level && trailing level right))
        | Some _ | None -> false in
      (match infix body with
       | Some (level, _, _, _, _) when leading level body || trailing level body -> Some (v, body)
       | Some _ | None -> None)
  | Kernel.Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** Print a term in a context of the given precedence. A dry run records
    the subterms its target recurses on instead of printing them. *)
let rec pp_prec options scope env prec fmt tm =
  Work_budget.step ();
  match env.recording with
  | Some recording when recording.inside && tm != recording.target ->
      recording.children := tm :: !(recording.children)
  | Some recording when tm == recording.target && not recording.inside ->
      recording.inside <- true;
      Fun.protect ~finally:(fun () -> recording.inside <- false)
        (fun () -> pp_marked options scope env prec fmt tm)
  | _ -> pp_marked options scope env prec fmt tm

(** A marked subterm is written without its notation; any other is printed
    with the edges of its context, which its own operands do not inherit
    unless the notation printing them passes them on. *)
and pp_marked options scope env prec fmt tm =
  let edges = env.left_edge, env.right_edge in
  let env = {env with left_edge = None; right_edge = None} in
  match List.find_map (fun (marked, mark) -> if marked == tm then Some mark else None) env.marks with
  | Some Exact -> pp_exact_in env fmt tm
  | Some Ascribed ->
      Format.fprintf fmt "(%a : %a)" (pp_node options scope env (None, None) 0) tm (pp_type_in options scope) (type_of tm)
  | Some Plain ->
      (match tm with
       | Kernel.Application (g, x, _) ->
           paren fmt (prec > app_prec) (fun f ->
               Format.fprintf f "%a@ %a" (pp_prec options scope (applied env edges prec ~last:false) app_prec) g
                 (pp_prec options scope (applied ~argument:true env edges prec ~last:true) atom_prec) x)
       | Kernel.Variable _ | Constant _ | Abstraction _ -> pp_exact_in env fmt tm)
  | None -> pp_node options scope env edges prec fmt tm

and pp_node options scope env edges prec fmt tm =
  (* A fresh marker belongs to each proposition and is shared by its
     non-propositional descendants. Nested propositions start their own. *)
  let env = match env.carriers with
    | First_per_proposition _ when type_equal (type_of tm) prop_type ->
        {env with carriers = First_per_proposition (ref true)}
    | Unascribed | First _ | First_per_proposition _ | Every | Undetermined _ -> env in
  let ascribed = match env.carriers with
    | Unascribed -> false
    | First pending | First_per_proposition pending ->
        !pending && closed options tm && (pending := false; true)
    | Every -> closed options tm
    | Undetermined {keep; next} ->
        polymorphic_value options tm && (let index = !next in incr next; keep index) in
  (* An ascribed result need not determine its operands' carriers, as a
     Boolean equality test illustrates. Print this node without re-entering
     its annotation, retaining the carrier policy for its children. *)
  if ascribed then
    Format.fprintf fmt "(%a : %a)" (pp_body options scope {env with argument = false} (None, None) 0) tm
      (pp_type_in options scope) (type_of tm)
  else pp_body options scope env edges prec fmt tm

and pp_body options scope env edges prec fmt tm =
  (* The notation an operand belongs to is chosen with its family in view;
     what the operand contains is not that notation's operand, nor an
     application's argument. *)
  let operand = env and argument = env.argument in
  let env = {env with family = None; argument = false} in
  let notated = lazy (term_notation options scope operand tm) in
  let owned = lazy (operand.family <> None && match Lazy.force notated with
    | Some (notation, _, _, _, _, _) -> in_family operand notation
    | None -> false) in
  (* A notation from elsewhere gives way to it; one of the family does not,
     so a list beside [#] is still written as a list. *)
  let displaced notation = not (in_family operand notation) && Lazy.force owned in
  match named_expansion options scope env tm with
  | Some name -> Format.pp_print_string fmt name
  | None -> match literal_case options scope env tm with
  | Some (scrutinee, arms, default) ->
      let arrow = if options.unicode then "⇒" else "==>" in
      let pattern_options = {options with print_types = false} in
      let pattern_env = {env with carriers = Unascribed; annotated = false} in
      paren fmt (prec > 0) (fun fmt ->
          Format.fprintf fmt "@[<hov 2>case %a of" (pp_prec options scope env 0) scrutinee;
          List.iteri (fun index (literal, body) ->
              if index > 0 then Format.fprintf fmt "@ |" ;
              (* A later arm would otherwise be read as part of an earlier
                 body that ends in a binder or a case. *)
              Format.fprintf fmt " %a %s %a" (pp_prec pattern_options scope pattern_env 0) literal arrow
                (pp_prec options scope env 1) body) arms;
          Format.fprintf fmt "@ | _ %s %a@]" arrow (pp_prec options scope env 0) default)
  | None -> match sequence_elements options scope tm with
  (* An empty sequence gives way to a notation of its own, as [∅] is. *)
  (* A list of literal characters is written as a string instead. *)
  (* An operand that a notation declared with its own writes is written so,
     as the joins of a query's FROM clause are. *)
  | Some (sequence, precedence, left, right, separator, argument, elements)
    when (match Lazy.force notated with
        | None -> true
        | Some (notation, _, _, _, _, _) ->
            not (displaced sequence) && elements <> [] && not (List.exists (fun item -> Option.is_some (Mixfix.text_slot item)) notation.Mixfix.pattern)) ->
      paren fmt (prec > precedence) (fun fmt ->
          Format.fprintf fmt "%s@[%a@]%s" left
            (Format.pp_print_list ~pp_sep:(fun fmt () -> Format.fprintf fmt "%s@ " separator)
               (pp_prec options scope env argument)) elements right)
  | _ -> match translated options scope env tm with
  | Some (notation, values) when not (displaced notation) ->
      let parenthesised = grouping ~argument env edges prec notation in
      (* Only the outermost production borders the surrounding term. *)
      let rec print_values outermost notation values fmt =
        let slots = Mixfix.value_slots notation.Mixfix.pattern in
        let assigned = List.combine slots values in
        pp_items ~breaks:notation.Mixfix.breaks ~glued:notation.Mixfix.glued ~element_heads:(element_heads notation)
          ~operand_atom:(operand_atom notation) options
          (fun fmt item -> match List.assq_opt item assigned with
            | Some (Printed_term term) ->
                let precedence = Internal_error.expected "the precedence of a printed term's slot" (Mixfix.argument_precedence item) in
                let env = if outermost then operand_env env edges parenthesised notation item else env in
                pp_prec options scope env precedence fmt term
            | Some (Printed_node (production, values)) -> print_values false production values fmt
            | None -> Internal_error.violated "a translated notation's slot has no printed value") fmt notation.pattern in
      paren fmt parenthesised (print_values true notation values)
  | _ -> match Lazy.force notated with
  | Some (notation, bindings, variables, digits, views, sequences) ->
      (* A notation's binders are renamed as any binder is where a variable
         written by name in its arguments would be read as bound: every
         argument is printed with the binders in place, a declared scope's
         exposed ones included. The round trip checks that the reader
         agrees. *)
      let arguments = List.filter_map (fun item ->
          Option.map (fun slot -> List.assoc slot bindings) (Mixfix.argument_slot item)) notation.pattern in
      let named env v = bind env v (binder_name options scope env v arguments) in
      (* A pattern binds each of its variables in the variable's place. *)
      let variables_of bound = match List.assq_opt bound views with
        | Some view -> view_variables view
        | None -> [bound] in
      let env = List.fold_left (fun env -> function
          | Mixfix.Binder slot -> List.fold_left named env (variables_of (List.assoc slot bindings))
          | Binders _ -> List.fold_left named env (List.concat_map variables_of variables)
          | Literal _ | Argument _ | Sequence _ | Numeral _ | Character _ | Text _ | Category _ -> env) env notation.pattern in
      let pp_bound fmt bound = match List.assq_opt bound views with
        | Some view -> pp_view options scope env fmt view
        | None -> pp_binder_named options scope env fmt
                    (bound, Option.value ~default:(fst (Syntax.destruct_variable bound)) (Syntax.assoc_term bound env.binders)) in
      let parenthesised = grouping ~argument env edges prec notation in
      (* An empty sequence is written as nothing, with no space for it. *)
      let empty = List.concat (List.mapi (fun index -> function
          | Mixfix.Sequence (slot, _, _) when List.assoc_opt slot sequences = Some [] -> [index]
          | Literal _ | Argument _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> [])
          notation.pattern) in
      paren fmt parenthesised (fun fmt ->
          pp_items ~breaks:notation.breaks ~glued:(empty @ notation.glued) ~operand_atom:(operand_atom notation) options
            (fun fmt -> function
               | Mixfix.Argument (slot, precedence) as item ->
                   pp_prec options scope (operand_env env edges parenthesised notation item) precedence fmt
                     (List.assoc slot bindings)
               | Binder slot -> pp_bound fmt (List.assoc slot bindings)
               | Binders _ -> Format.pp_print_list ~pp_sep:Format.pp_print_space pp_bound fmt variables
               | Numeral slot | Character slot | Text slot -> Format.pp_print_string fmt (List.assoc slot digits)
               | Sequence (slot, precedence, separator) as item ->
                   let env = operand_env env edges parenthesised notation item in
                   Format.pp_print_list ~pp_sep:(fun fmt () -> Format.fprintf fmt "%s@ " (spell options separator))
                     (pp_prec options scope env precedence) fmt (List.assoc slot sequences)
               | Literal _ | Category _ ->
                   Internal_error.violated "a printed term notation has a slot it cannot write") fmt notation.pattern)
  | None -> match case_expression options scope env tm with
  | Some (scrutinee, arms) ->
      (* Arms ignoring their fields with one body are written once, as [_].
         At least one arm is written in full, since a case expression opens
         with a constructor's arm. *)
      let ignoring (_, _, variables, body, _) = List.for_all (fun (v, _) -> not (is_free_in v body)) variables in
      let ignored = List.filter ignoring arms in
      let group (_, _, _, body, _) = List.filter (fun (_, _, _, other, _) -> Kernel.alpha_equal body other) ignored in
      let largest = List.fold_left (fun best arm -> if List.length (group arm) > List.length best then group arm else best) [] ignored in
      let largest = if List.length largest = List.length arms then List.tl largest else largest in
      let arms, wildcard = match largest with
        | (_, _, _, body, env) :: _ :: _ -> List.filter (fun arm -> not (List.memq arm largest)) arms, Some (body, env)
        | _ -> arms, None in
      let last = List.length arms - (if wildcard = None then 1 else 0) in
      let arrow = if options.unicode then "⇒" else "==>" in
      paren fmt (prec > 0) (fun fmt ->
          Format.fprintf fmt "@[<hov 2>case %a of" (pp_prec options scope env 0) scrutinee;
          List.iteri (fun index (constructor, ty, variables, body, env) ->
              if index = 0 then Format.pp_print_char fmt ' ' else Format.fprintf fmt "@ | ";
              (* The pattern is the constructor applied to the arm's
                 variables, written with any notation it has, and a field
                 the body ignores is written [_]. *)
              let pattern = try
                  let instance = List.fold_right (fun (v, _) result -> Syntax.make_function_type (type_of v, result))
                      variables (type_of scrutinee) in
                  Some (Syntax.make_applications (Kernel.make_constant_at_type options.context.signature (constructor, instance),
                                             List.map fst variables))
                with Refusal.Refused _ -> None in
              let pattern_env = List.fold_left (fun env (v, _) ->
                  if is_free_in v body then env else bind env v "_") env variables in
              (* Case patterns infer their field types from the scrutinee.
                 Ordinary term ascriptions such as [(Suc : nat → nat)] are
                 not patterns, even in a fully annotated display attempt. *)
              let pattern_options = {options with print_types = false} in
              let pattern_env = {pattern_env with carriers = Unascribed; annotated = false} in
              (match pattern with
               | Some pattern -> pp_prec pattern_options scope pattern_env 0 fmt pattern
               | None ->
                   pp_constant options scope env fmt constructor ty;
                   List.iter (fun (v, printed) -> Format.fprintf fmt " %s" (if is_free_in v body then printed else "_")) variables);
              (* A later arm would otherwise be read as part of an earlier
                 body that ends in a binder or a case. *)
              Format.fprintf fmt " %s %a" arrow (pp_prec options scope env (if index = last then 0 else 1)) body) arms;
          Option.iter (fun (body, env) ->
              Format.fprintf fmt "@ | _ %s %a" arrow (pp_prec options scope env 0) body) wildcard;
          Format.fprintf fmt "@]")
  | None -> match destructure options scope env tm with
  | Some (view, body) ->
      let variables = view_variables view in
      let env = List.fold_left (fun env v -> bind env v (binder_name options scope env v [body])) env variables in
      paren fmt (prec > 0) (fun fmt ->
          Format.fprintf fmt "%s%a.@ %a" (lambda options) (pp_view options scope env) view (pp_prec options scope env 0) body)
  | None -> match visible options env tm, Syntax.as_application tm with
  (* A method applied beyond its notation's arity, as [pow f n x] is, is that
     notation applied to the rest, [(f ^ n) x], as any other application is. *)
  | Some (_, _, _ :: _), Some (g, x) when notated_prefix options scope env g ->
      paren fmt (prec > app_prec) (fun f ->
          Format.fprintf f "%a@ %a" (pp_prec options scope (applied env edges prec ~last:false) app_prec) g
            (pp_prec options scope (applied ~argument:true env edges prec ~last:true) atom_prec) x)
  | Some (c, ty, arguments), _ ->
      (match viewed_prefix options scope env tm with
       | Some (name, rest) ->
           paren fmt (prec > app_prec) (fun f ->
               Format.pp_print_string f name;
               pp_arguments options scope env edges prec f rest)
       | None -> pp_applied options scope env edges prec fmt c ty arguments)
  | None, _ -> match section_view options scope env tm with
  | Some (v, body) -> paren fmt true (fun f -> pp_prec options scope (bind env v Math_syntax.placeholder) 0 f body)
  | None -> match tm with
  | Kernel.Variable _ -> pp_variable options scope env fmt tm
  (* A method standing alone, or one whose dictionary is not the canonical
     one, cannot print as its name: reading that name back would insert a
     dictionary where this term has none, or a different one. *)
  | Kernel.Constant ({name = c; _}, _) when Dictionary.arguments options.context c <> [] ->
      pp_raw_constant options scope fmt c (type_of tm)
  | Kernel.Constant ({name = c; _}, _) -> pp_typed_constant options scope env fmt c (type_of tm) (type_of tm)
  | Kernel.Abstraction _ ->
      let strip = function
        | Kernel.Abstraction (v, body, _) -> Some (var_term v, body)
        | Kernel.Variable _ | Constant _ | Application _ -> None in
      let vs, body, inner = binder_chain options scope env strip tm in
      paren fmt (prec > 0) (fun f -> Format.fprintf f "%s%a.@ %a" (lambda options) (pp_vars options scope env) vs (pp_prec options scope inner 0) body)
  | Kernel.Application (g, x, _) ->
      paren fmt
        (prec > app_prec)
        (fun f ->
          Format.fprintf f "%a@ %a" (pp_prec options scope (applied env edges prec ~last:false) app_prec) g
            (pp_prec options scope (applied ~argument:true env edges prec ~last:true) atom_prec) x)

(** A dictionary-taking constant applied to more arguments than a named view
    of it takes, as an interpretation's view of a locale operation is: the
    view's name, and the arguments beyond it. The longest view wins. *)
and viewed_prefix options scope env tm =
  let head, arguments = Syntax.strip_applications tm in
  let rec shorter count =
    if count = 0 then None else
    let taken = List.filteri (fun index _ -> index < count) arguments in
    match named_expansion options scope env (Syntax.make_applications (head, taken)) with
    | Some name -> Some (name, List.filteri (fun index _ -> index >= count) arguments)
    | None -> shorter (count - 1) in
  shorter (List.length arguments - 1)

(** Whether a method application, or one of its partial applications to
    fewer arguments, prints with a notation of its own. *)
and notated_prefix options scope env tm =
  term_notation options scope env tm <> None || translated options scope env tm <> None
  || (match visible options env tm, Syntax.as_application tm with
      | Some (_, _, _ :: _), Some (g, _) -> notated_prefix options scope env g
      | _ -> false)

(** Print what a pattern binds, each variable under its name in [env]. *)
and pp_view options scope env fmt = function
  | Variable_view v -> Format.pp_print_string fmt (match Syntax.assoc_term v env.binders with Some name -> name | None -> fst (Syntax.destruct_variable v))
  | Pattern_view (notation, parts) ->
      pp_items ~glued:notation.Mixfix.glued options (fun fmt item -> match Mixfix.pattern_slot item with
          | Some slot -> pp_view options scope env fmt (List.assoc slot parts)
          | None -> Internal_error.violated "a pattern production has a slot other than a binder or category") fmt notation.Mixfix.pattern

(** Print a method once its dictionaries are suppressed: as its notation if
    it has any, and otherwise as an ordinary application of its name. *)
and pp_applied options scope env edges prec fmt c ty arguments =
  let rec after count ty = if count = 0 then ty else after (count - 1) (snd (Syntax.destruct_function_type ty)) in
  let head fmt = pp_typed_constant options scope env fmt c ty
      (after (List.length (Dictionary.arguments options.context c)) ty) in
  match arguments with
  | [] -> head fmt
  | arguments ->
      paren fmt (prec > app_prec) (fun f ->
          head f;
          pp_arguments options scope env edges prec f arguments)

(** Print the arguments of an application after its function, each grouped
    against what follows it. *)
and pp_arguments options scope env edges prec fmt arguments =
  let last = List.length arguments - 1 in
  List.iteri (fun index argument ->
      Format.fprintf fmt "@ %a" (pp_prec options scope (applied ~argument:true env edges prec ~last:(index = last)) atom_prec) argument)
    arguments

(** A constant, ascribed its type once dictionaries are applied where
    variables are typed too, since a constant may also leave a type variable
    that nothing else determines. *)
and pp_typed_constant options scope env fmt c ty visible_ty =
  if options.print_types then
    Format.fprintf fmt "(%a : %a)" (fun fmt () -> pp_constant options scope env fmt c ty) ()
      (pp_type_in options scope) visible_ty
  else pp_constant options scope env fmt c ty

(** Every display is read back, with the fixed variables in scope, before it
    is used: readable first, then with every operand that is itself a
    notation parenthesised, then with its binders typed, then with its first
    closed part ascribed its type, then with typed binders and a closed anchor
    per proposition, then with the fewest polymorphic values ascribed that
    let it read back, as [size (Leaf : tree colour)], then every closed part
    ascribed, then with every
    variable typed, then with the whole term annotated. As the last resort
    only the subterms the reader cannot recover are written without their
    notation: starting from the whole term in explicit syntax, which reads
    back by construction, each explicit subterm is printed in turn with its
    notation and only its own operands explicit, failing that the same with
    its type ascribed, and failing that as a plain application of explicit
    operands, for as long as the display still reads back. A proposition is
    read back as a proposition, as a statement or a goal is read. *)
(* The display of [tm] and, when [annotate] is set, the occurrences its
   accepted read-back resolved, with ranges into the displayed text. *)
let rec display_term ?beside ?(diagnostic = false) ~annotate options scope tm =
  let format = if diagnostic then diagnostic_format else format in
  (* What a display costs is no part of what it displays: a refusal that
     prints a larger term must not leave a method less to search with. The
     display still observes cancellation as it reads back. *)
  Work_budget.uncharged @@ fun () ->
  try
  if options.human && not (Signature.admits_term options.context.signature tm) then
    (* No spelling can read back to an identity absent from this signature,
       even if it declares another constant with the same printed name.
       In particular, a fallback trace printer must not refine such a term
       repeatedly while its caller is trying to prove something else. *)
    let env = environment ?beside options scope tm in
    let preview =
      try diagnostic_format options (pp_prec options scope env 0) tm
      with Display_limit text -> "[display truncated]\n" ^ text in
    "[display preview: term uses declarations outside the display context]\n" ^ preview, []
  else if options.print_types && not options.human then format options pp_exact tm, []
  else (
    let read = if type_equal (type_of tm) prop_type then Parser.parse_prop_range else Parser.parse_term_range ?expected:None in
    (* A display may use output notation, which is only printed; it is
       checked against the readable counterpart of the notation. *)
    let checking = {options.context with notation = Notation.readable options.context.notation} in
    (* The fallbacks often print the same text again; each is read once. *)
    let rejected = ref [] and resolved = ref [] in
    let faithful text =
      not (List.mem text !rejected) &&
      (* What a display writes is shown; that it could be written otherwise is no part of it. *)
      let shown (occurrence : Parser.occurrence) = match occurrence.kind with
        | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> false
        | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ -> true in
      let on_occurrences = if annotate then Some (fun occurrences ->
          resolved := (text, List.filter shown occurrences) :: !resolved) else None in
      let ok = reads_back (fun () -> match read checking ~scope ~fixed:options.fixed ?abbreviations:None
          ~cancelled:(fun () -> Work_budget.step (); false) ?on_occurrences
          (Source.whole (Source.make ~uri:"printer:term" ~version:0 text)) with
        | Ok parsed -> Dictionary.equal_up_to_coherence checking tm parsed
        | Error _ -> false) in
      if not ok then rejected := text :: !rejected;
      ok in
    let env = environment ?beside options scope tm in
    let print options env = format options (pp_prec options scope env 0) tm in
    let typed = {options with print_types = true} in
    (* The fewest polymorphic values ascribed: all of them first, then
       each left bare in turn while the display still reads back. Each
       try reads the whole display back, so a display with many such
       values goes on to the next attempt instead. *)
    let undetermined () =
      let ascribing keep =
        let next = ref 0 in
        let text = print options {env with carriers = Undetermined {keep; next}} in
        text, !next in
      let all, count = ascribing (fun _ -> true) in
      if count = 0 || count > 16 || not (faithful all) then all
      else
        let indices = List.init count Fun.id in
        let kept = List.fold_left (fun kept index ->
            let fewer = List.filter (( <> ) index) kept in
            if faithful (fst (ascribing (fun k -> List.mem k fewer))) then fewer else kept) indices indices in
        fst (ascribing (fun k -> List.mem k kept)) in
    let attempts = [
      (fun () -> print options env);
      (fun () -> print options {env with parenthesise = true});
      (fun () -> print options {env with annotated = true});
      (* Grouping written out keeps a long chain of an operator whose symbol
         another notation shares, binding more tightly, from reading in a
         number of ways that grows with the chain. *)
      (fun () -> print options {env with annotated = true; parenthesise = true});
      (fun () -> print options {env with carriers = First (ref true)});
      (fun () -> print options {env with annotated = true; carriers = First_per_proposition (ref true)});
      undetermined;
      (fun () -> print options {env with carriers = Every});
      (fun () -> print typed env);
      (fun () -> format options (fun fmt () ->
           Format.fprintf fmt "(%s : %a)" (print typed env) (pp_type_in options scope) (type_of tm)) ());
    ] in
    let annotated text = text, Option.value ~default:[] (List.assoc_opt text !resolved) in
    match List.find_map (fun attempt -> let text = attempt () in if faithful text then Some text else None) attempts with
    | Some text -> annotated text
    | None when diagnostic || options.human ->
        (* Refinement can discover a completely readable ascription, such as
           the inner carrier in nested overloaded casts. Keep that benefit
           without exposing its temporary machine representations. Bound the
           observation first, so an already oversized fallback never expands
           into the private exact representation. *)
        let preview = diagnostic_format options (pp_prec options scope env 0) tm in
        let candidate = fst (display_term ?beside ~annotate:false
            {options with human = false; print_types = false} scope tm) in
        let readable = String.length candidate <= diagnostic_bytes && reads_back (fun () ->
            let tokens = Lexer.scan (Source.whole (Source.make ~uri:"printer:refined" ~version:0 candidate)) in
            not (Array.exists (fun (token : Lexer.token) -> token.kind = Lexer.Symbol "@") tokens)) in
        (* Lexical admission is not a fidelity check: a truncated or otherwise
           unsuccessful private rendering must still fail whole-term readback.
           No tokens are stripped or replaced in an admitted candidate. *)
        if readable && faithful candidate then annotated candidate
        else "[display preview: notation could not be read back unambiguously]\n" ^ preview, []
    | None ->
        let print marks = print options {env with marks} in
        let unmarked target marks = List.filter (fun (marked, _) -> marked != target) marks in
        (* The subterms printing [target] with its notation recurses on. *)
        let parts marks target =
          let recording = {target; children = ref []; inside = false} in
          ignore (format options (pp_prec options scope
                                   {env with marks = unmarked target marks; recording = Some recording} 0) tm);
          List.rev !(recording.children) in
        let fresh marks terms =
          List.fold_left (fun kept term ->
              if List.exists (fun (marked, _) -> marked == term) marks || List.memq term kept then kept
              else kept @ [term]) [] terms in
        (* Each attempt reads the whole display back, so their number is bounded. *)
        (* Large statements can place the one ambiguous notation well below
           the first few dozen subterms. Keep refinement bounded, but leave
           enough room to replace that notation by its readable constant
           application instead of exposing explicit kernel syntax. *)
        let budget = ref 256 in
        let accepted marks = decr budget; !budget >= 0 && faithful (print marks) in
        let rec refine marks = function
          | [] -> marks
          | _ when !budget <= 0 -> marks
          | target :: pending ->
              let rest = unmarked target marks in
              let operands = fresh rest (parts marks target) in
              let loosened = List.map (fun operand -> operand, Exact) operands @ rest in
              let ascribed = (target, Ascribed) :: loosened in
              if accepted loosened then refine loosened (operands @ pending)
              else if accepted ascribed then refine ascribed (operands @ pending)
              else match target with
                (* A binder keeps its notation: its body is refined instead. *)
                | Kernel.Application (_, Kernel.Abstraction _, _) -> refine marks pending
                | Kernel.Application (g, x, _) ->
                    let operands = fresh rest [g; x] in
                    let plain = (target, Plain) :: List.map (fun operand -> operand, Exact) operands @ rest in
                    if accepted plain then refine plain (operands @ pending) else refine marks pending
                | Kernel.Variable _ | Kernel.Constant _ | Kernel.Abstraction _ -> refine marks pending in
        annotated (print (refine [tm, Exact] [tm])))
  with Display_limit text -> "[display truncated]\n" ^ text, []

let pp_term_in options scope fmt tm = Format.pp_print_string fmt (fst (display_term ~annotate:false options scope tm))

let annotated_term_in options scope tm = display_term ~annotate:true options scope tm

let diagnostic_term_in options scope tm = fst (display_term ~diagnostic:true ~annotate:false options scope tm)

(* The head of an application is written with a notation when the accepted
   display reads one of the readable notations its constant heads before it
   reads the constant by name, if it does at all: written by name, the
   constant comes first, ahead of any notation of its operands. *)
let available_notation options scope tm =
  match Syntax.as_constant (fst (Syntax.strip_applications tm)) with
  | None -> None
  | Some (constant, _) ->
      let headed = Hashtbl.find_opt (head_index (printable_notations options scope)).headed constant
        |> Option.value ~default:[] |> List.map snd
        |> List.filter (fun (notation : Mixfix.t) -> notation.mode = Mixfix.Both) in
      if headed = [] then None else
      let options = {options with fixed = free_variables tm; margin = 10_000} in
      (* The notation that writes the head is the one the display chooses
         for the whole term, not merely the first headed by the constant
         that it writes: a notation whose expansion is headed by it, as
         [H ≤ G] for [subgroup H ∧ H ⊆ G] is by [∧], may write only an
         operand of the term, as it does in [H ≤ G ∧ K ≤ G]. *)
      match term_notation options scope (environment options scope tm) tm with
      | None -> None
      | Some ((chosen : Mixfix.t), _, _, _, _, _) ->
      match List.find_opt (fun (notation : Mixfix.t) -> Ident.equal notation.name chosen.name) headed with
      | None -> None
      | Some chosen ->
      let text, occurrences = display_term ~annotate:true options scope tm in
      let first matches = List.fold_left (fun found (occurrence : Parser.occurrence) ->
          match found, matches occurrence.kind with
          | Some (start, _), Some _ when start <= occurrence.range.start -> found
          | _, Some value -> Some (occurrence.range.start, value)
          | _, None -> found) None occurrences in
      let notated = first (function
          | Parser.Notation name when name = Ident.to_string chosen.name -> Some chosen
          | Notation _ | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None) in
      let named = first (function
          | Parser.Constant name when name = constant -> Some ()
          | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None) in
      (* The constant a notation's literal stands for is located at the
         literal, which writes it no less than the notation does. *)
      match notated, named with
      | Some (start, notation), Some (named, ()) when start <= named -> Some (notation, text)
      | Some (_, notation), None -> Some (notation, text)
      | Some _, Some _ | None, _ -> None

(* Whether the human display writes the function as an operator section,
   asked before it is displayed and read back. The free variables are fixed,
   as they are in the display: a class operation is written with its notation
   only where the display need not name its dictionary, which is itself a
   variable where the carrier is. *)
let prints_as_section options scope tm =
  let options = {options with fixed = free_variables tm} in
  let env = environment options scope tm in
  Option.is_some (section_view options scope env tm)

(* The display of a function that prints as a section: written with the
   placeholder at an end of its parentheses, as no other display of a
   function is. *)
let available_section options scope tm =
  if not (prints_as_section options scope tm) then None else
  let options = {options with fixed = free_variables tm; margin = 10_000} in
  let text = fst (display_term ~annotate:false options scope tm) in
  let opening = "(" ^ Math_syntax.placeholder and closing = Math_syntax.placeholder ^ ")" in
  if String.starts_with ~prefix:opening text || String.ends_with ~suffix:closing text then Some text else None

let pp_term options = pp_term_in options Namespace.empty

let pp_grade fmt g = Format.pp_print_string fmt (World_name.name g)

let pp_context_in options scope fmt ctx =
  let pp_decl f v =
    let x, ty = Syntax.destruct_variable v in
    Format.fprintf f "%s:%a" x (pp_type_in options scope) ty
  in
  Format.pp_print_list ~pp_sep:(fun f () -> Format.fprintf f ",@ ") pp_decl fmt ctx

let pp_context options = pp_context_in options Namespace.empty

(** The hypotheses and conclusion are displayed in one environment, that of
    the whole sequent: a variable is written by its name alone only where no
    other variable of the context, the hypotheses or the conclusion has that
    name, so two variables of one name are told apart wherever they appear. *)
let pp_thm_in options scope fmt th =
  let ctx, asl, c, g = destruct_theorem th in
  let beside = ctx @ free_variables_of_list (c :: asl) in
  let pp_term fmt tm = Format.pp_print_string fmt (fst (display_term ~beside ~annotate:false options scope tm)) in
  (* The hypotheses bring their own break, so an empty list leaves none. *)
  let pp_hypotheses fmt = function
    | [] -> ()
    | asl -> Format.fprintf fmt "%a@ "
               (Format.pp_print_list ~pp_sep:(fun f () -> Format.fprintf f ",@ ") pp_term) asl in
  Format.fprintf fmt "@[<hv 2>%a;@ %a%s %a@ @@ %a@]" (pp_context_in options scope) ctx
    pp_hypotheses asl (if options.unicode then "⊢" else "|-") pp_term c pp_grade g

let pp_thm options = pp_thm_in options Namespace.empty

let to_string pp x = Format.asprintf "%a" pp x

let string_of_type options = format options (pp_type options)

let string_of_term options = format options (pp_term options)

let string_of_thm options = format options (pp_thm options)

let string_of_type_in options scope = format options (pp_type_in options scope)

let string_of_term_in options scope = format options (pp_term_in options scope)

let string_of_thm_in options scope = format options (pp_thm_in options scope)


(** Source-producing callers opt into read-back and its explicit escape syntax.
    All unqualified APIs below select the human policy instead. *)
module Round_trip = struct
  let pp_type options = pp_type (settings ~human:false options)
  let pp_var options = pp_var (settings ~human:false options)
  let pp_term options = pp_term (settings ~human:false options)
  let pp_context options = pp_context (settings ~human:false options)
  let pp_thm options = pp_thm (settings ~human:false options)
  let pp_type_in options = pp_type_in (settings ~human:false options)
  let pp_term_in options = pp_term_in (settings ~human:false options)
  let pp_thm_in options = pp_thm_in (settings ~human:false options)
  let string_of_type options = string_of_type (settings ~human:false options)
  let string_of_term options = string_of_term (settings ~human:false options)
  let string_of_thm options = string_of_thm (settings ~human:false options)
  let string_of_type_in options = string_of_type_in (settings ~human:false options)
  let string_of_term_in options = string_of_term_in (settings ~human:false options)
  let string_of_thm_in options = string_of_thm_in (settings ~human:false options)
end

let pp_type options = pp_type (settings ~human:true options)
let pp_var options = pp_var (settings ~human:true options)
let pp_term options = pp_term (settings ~human:true options)
let pp_context options = pp_context (settings ~human:true options)
let pp_thm options = pp_thm (settings ~human:true options)
let pp_type_in options = pp_type_in (settings ~human:true options)
let pp_term_in options = pp_term_in (settings ~human:true options)
let pp_thm_in options = pp_thm_in (settings ~human:true options)
let string_of_type options = string_of_type (settings ~human:true options)
let string_of_term options = string_of_term (settings ~human:true options)
let string_of_thm options = string_of_thm (settings ~human:true options)
let string_of_type_in options = string_of_type_in (settings ~human:true options)
let string_of_term_in options = string_of_term_in (settings ~human:true options)
let string_of_thm_in options = string_of_thm_in (settings ~human:true options)
let annotated_type_in options = annotated_type_in (settings ~human:true options)
let annotated_term_in options = annotated_term_in (settings ~human:true options)
let diagnostic_term_in options = diagnostic_term_in (settings ~human:true options)
let available_notation options = available_notation (settings ~human:true options)
let prints_as_section options = prints_as_section (settings ~human:true options)
let available_section options = available_section (settings ~human:true options)

(* Idle workers must not pin the last request through recomputable caches. *)
let () = Domain_cache.register (fun () -> Domain.DLS.set type_readings (ref None))
