(** Grammar construction and syntax-tree decoding are pure. Names, constructor
    arities and type constraints are resolved by the separate elaborator. *)
type typ = { type_node : type_node; range : Source.range }

and type_node =
  | Type_variable of string
  | Type_sorted of string * (Ident.t * Source.range) list
  | Type_name of Ident.t * typ list
  | Type_constructor of string * typ list
  | Type_notated of string * Source.range list * typ

type binder = { name : string; annotation : typ option; range : Source.range; shared : bool }

type term = { node : node; range : Source.range }

and node =
  | Name of Ident.t
  | Abbreviation of string
  | Constant of string
  | Raw_constant of Ident.t
  | Captured of Mixfix.capture
  | Variable of string * typ
  | Typed_constant of string * typ
  | Application of term * term
  | Abstraction of binder list * term
  | Explicit_abstraction of term * term
  | Ascription of term * typ
  | Bound of string
  | Pattern_or of term * term
  | Pattern_as of term * binder
  | Pattern_when of term * term
  | Case of term * (term * term) list
  | Notated of string * Source.range list * term
  | Choice of { identity : int; readings : term list }

type category = Term | Type | Type_atom | Match_pattern

type tree = Term_tree of term | Type_tree of typ

[@@@warning "+4"]

let notations tree =
  let seen = ref [] in
  let note name = if not (List.mem name !seen) then seen := name :: !seen in
  let rec typ ty = match ty.type_node with
    | Type_variable _ | Type_sorted _ -> ()
    | Type_name (_, arguments) | Type_constructor (_, arguments) -> List.iter typ arguments
    | Type_notated (name, _, inner) -> note name; typ inner in
  let rec term tm = match tm.node with
    | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ -> ()
    | Variable (_, ty) | Typed_constant (_, ty) -> typ ty
    | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f,x) | Pattern_when (f,x) -> term f; term x
    | Pattern_as (p,b) -> term p; Option.iter typ b.annotation
    | Abstraction (binders, body) ->
        List.iter (fun (binder : binder) -> Option.iter typ binder.annotation) binders; term body
    | Ascription (tm, ty) -> term tm; typ ty
    | Case (scrutinee, arms) -> term scrutinee; List.iter (fun (pattern, body) -> term pattern; term body) arms
    | Notated (name, _, inner) -> note name; term inner
    | Choice {readings; _} -> List.iter term readings in
  (match tree with Term_tree tm -> term tm | Type_tree ty -> typ ty);
  List.rev !seen

(** Where a reading places the boundaries of the syntax it groups: the
    range of each of its nodes, those of a notation's literals instead of
    its template's constants, which are located at the literal, and a
    choice's own range rather than its readings'. Readings that use
    different notation of one spelling over the same operands have the same
    boundaries; readings that group the operands differently do not. *)
let boundaries tree =
  let seen = ref [] in
  let note (range : Source.range) = seen := (range.start, range.stop) :: !seen in
  let rec typ (ty : typ) = note ty.range; match ty.type_node with
    | Type_variable _ | Type_sorted _ -> ()
    | Type_name (_, arguments) | Type_constructor (_, arguments) -> List.iter typ arguments
    | Type_notated (_, literals, inner) -> List.iter note literals; typ inner in
  let rec term (tm : term) = match tm.node with
    | Constant _ | Captured _ -> ()
    | Choice _ -> note tm.range
    | Name _ | Abbreviation _ | Raw_constant _ | Bound _ -> note tm.range
    | Variable (_, ty) | Typed_constant (_, ty) -> note tm.range; typ ty
    | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) ->
        note tm.range; term f; term x
    | Pattern_as (p, b) -> note tm.range; term p; Option.iter typ b.annotation
    | Abstraction (binders, body) ->
        note tm.range; List.iter (fun (binder : binder) -> note binder.range; Option.iter typ binder.annotation) binders; term body
    | Ascription (body, ty) -> note tm.range; term body; typ ty
    | Case (scrutinee, arms) -> note tm.range; term scrutinee; List.iter (fun (pattern, body) -> term pattern; term body) arms
    | Notated (_, literals, inner) -> note tm.range; List.iter note literals; term inner in
  (match tree with Term_tree tm -> term tm | Type_tree ty -> typ ty);
  List.sort_uniq compare !seen

let grouped_differently trees =
  match List.sort_uniq compare (List.map boundaries trees) with
  | _ :: _ :: _ -> true
  | _ -> false

let rec same_type (left : typ) (right : typ) = match left.type_node, right.type_node with
  | Type_variable left, Type_variable right -> String.equal left right
  | Type_sorted (left, classes), Type_sorted (right, others) ->
      String.equal left right && List.equal (fun (left, _) (right, _) -> Ident.equal left right) classes others
  | Type_name (left, arguments), Type_name (right, others) -> Ident.equal left right && List.equal same_type arguments others
  | Type_constructor (left, arguments), Type_constructor (right, others) ->
      String.equal left right && List.equal same_type arguments others
  | Type_notated (left, _, inner), Type_notated (right, _, other) -> String.equal left right && same_type inner other
  | (Type_variable _ | Type_sorted _ | Type_name _ | Type_constructor _ | Type_notated _), _ -> false

let same_binder (left : binder) (right : binder) =
  String.equal left.name right.name && Bool.equal left.shared right.shared
  && Option.equal same_type left.annotation right.annotation

let rec same_term (left : term) (right : term) = match left.node, right.node with
  | Name left, Name right | Raw_constant left, Raw_constant right -> Ident.equal left right
  | Abbreviation left, Abbreviation right | Constant left, Constant right | Bound left, Bound right ->
      String.equal left right
  | Captured left, Captured right ->
      left == right || (left.specialises = right.specialises && Kernel.term_equal left.value right.value)
  | Variable (left, ty), Variable (right, other) | Typed_constant (left, ty), Typed_constant (right, other) ->
      String.equal left right && same_type ty other
  | Application (f, x), Application (g, y) | Explicit_abstraction (f, x), Explicit_abstraction (g, y)
  | Pattern_or (f, x), Pattern_or (g, y) | Pattern_when (f, x), Pattern_when (g, y) -> same_term f g && same_term x y
  | Abstraction (binders, body), Abstraction (others, other) -> List.equal same_binder binders others && same_term body other
  | Ascription (body, ty), Ascription (other, other_ty) -> same_term body other && same_type ty other_ty
  | Pattern_as (pattern, binder), Pattern_as (other, other_binder) -> same_term pattern other && same_binder binder other_binder
  | Case (scrutinee, arms), Case (other, other_arms) ->
      same_term scrutinee other
      && List.equal (fun (pattern, body) (other, other_body) -> same_term pattern other && same_term body other_body) arms other_arms
  | Notated (left, _, inner), Notated (right, _, other) -> String.equal left right && same_term inner other
  | Choice {readings; _}, Choice {readings = others; _} -> List.equal same_term readings others
  | (Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _ | Application _
    | Abstraction _ | Explicit_abstraction _ | Ascription _ | Bound _ | Pattern_or _ | Pattern_as _ | Pattern_when _
    | Case _ | Notated _ | Choice _), _ -> false

let same_reading left right = match left, right with
  | Term_tree left, Term_tree right -> same_term left right
  | Type_tree left, Type_tree right -> same_type left right
  | (Term_tree _ | Type_tree _), _ -> false

let ambiguity trees =
  let readings = List.map notations trees in
  let own = List.filter_map (fun used ->
      match List.filter (fun name -> List.exists (fun other -> not (List.mem name other)) readings) used with
      | [] -> None
      | distinctive -> Some (String.concat " and " (List.map Syntax_error.quoted distinctive))) readings
    |> List.sort_uniq String.compare in
  match own with
  | [] | [_] -> ""
  | first :: rest ->
      ", one reads through " ^ first ^ String.concat "" (List.map (fun other -> ", another through " ^ other) rest)

let ambiguous what trees =
  what ^ ambiguity trees
  ^ (if grouped_differently trees then "; add parentheses"
     else "; one spelling has several meanings here, so write the meaning meant without its notation")

(** The explicit forms, which spell the kernel's terms and types exactly:
    printing uses them where notation cannot say what is meant, but they are
    never suggested to a reader. *)
let explicit_forms = ["@v"; "@c"; "@abs"; "@tv"; "@ty"]

let placeholder = "\u{00B7}"

let structural = ["("; ")"; "["; "]"; "{"; "}"; ":"; ";"; ","; "."; "..."; "|"; "\\"; "λ"; placeholder] @ explicit_forms

(* The backtick is not a structural symbol: the lexer reads an operator in
   backticks whole ({!Lexer.scan}), so that a declared spelling such as
   [`coprime`] is one token. *)
let backtick_precedence = Mixfix.relation_precedence

(** The fixed core's own alternative spellings: abstraction is written [λ]
    or [\\]. Every other alternative belongs to a declared literal. *)
let core_spellings = ["λ", "\\"]

(** Whether a pattern opens with a literal and ends with a slot at 0, as a
    binder does: such notation extends as far right as possible, and may be
    the right operand of any operator, as [p ∧ ∀x. q] is. *)
let right_open notation =
  notation.Mixfix.precedence = 0
  && (match notation.pattern with first :: _ -> Mixfix.is_literal first | [] -> false)
  && (match List.rev notation.pattern with last :: _ -> Mixfix.argument_precedence last = Some 0 | [] -> false)

(** What decoding tells the grammar's productions apart by: each
    production a notation gives carries the notation itself, so that no
    decoder reads it back out of the production's name. *)
module Form = struct
  (** A notation a production reads: its canonical name and declaration. *)
  type notation = { id : string; declaration : Mixfix.t }

  (** The productions that read a notation's sequence slot: none, the
      elements, one element, and an element before more. *)
  type sequence = Empty | Many | One | Cons

  let same_notation left right = left.declaration == right.declaration

  type t =
    | Fixed  (** the grammar's own productions, told apart by name *)
    | Notation of notation  (** a term notation, at either edge *)
    | Section of notation  (** an operator written alone in parentheses *)
    | Placeholder_section
        (** an infix expression in parentheses with the placeholder as an operand, which it makes a function *)
    | Sequence of sequence
    | Pattern of notation  (** a pattern production *)
    | Production of notation  (** a production of a syntax category *)
    | Type_notation of notation  (** a type notation *)

  (** Whether two forms read one declaration alike. *)
  let same left right = match left, right with
    | Fixed, Fixed | Placeholder_section, Placeholder_section -> true
    | Sequence sequence, Sequence other -> sequence = other
    | Notation notation, Notation other | Section notation, Section other | Pattern notation, Pattern other
    | Production notation, Production other | Type_notation notation, Type_notation other -> same_notation notation other
    | (Fixed | Notation _ | Section _ | Placeholder_section | Sequence _ | Pattern _ | Production _ | Type_notation _), _ -> false
end

(** The nonterminals reading what an infix operator of the given precedence
    reads, its left or right operand a placeholder. *)
let operand_section_left precedence = "section_left:" ^ string_of_int precedence

let operand_section_right precedence = "section_right:" ^ string_of_int precedence

(** The declarations a notation state reads input with: those not for
    output only, less those with a category slot whose category has no
    productions in scope. *)
let read_declarations notation =
  let categories declaration = List.filter_map Mixfix.slot_category declaration.Mixfix.pattern in
  let rec available declarations =
    let inhabited = List.filter_map Mixfix.syntax_category declarations in
    let kept = List.filter (fun declaration -> List.for_all (fun category -> List.mem category inhabited)
                               (categories declaration)) declarations in
    if List.length kept = List.length declarations then kept else available kept in
  available (List.filter (fun declaration -> declaration.Mixfix.mode <> Output) (Notation.mixfixes notation))

(** The name of the production by which {!grammar} reads an opening word
    ({!opening_words}) as a name. *)
let word_name = "word_name"

(** The words that open a term notation directly before another of its
    literals, as the [max] of [max(a; i ∈ S. f i)] does, and are spelled as
    names, that no notation in scope spells otherwise: these stay names,
    read as the notation only where its shape follows. A word that opens a
    notation before an operand, as a prefix operator's word does, or before
    a literal glued to it, is reserved, since any operand or the glued
    literal begins that notation; so is a word written after the start of a
    notation, as [then] is, or by a syntax category's production or a
    pattern, and so are [where] and, where case analysis is in scope, [of]. *)
let opening_words declarations =
  let spellings item = Option.value ~default:[] (Mixfix.spelled_item item) in
  let productions = List.filter (fun declaration -> Option.is_some (Mixfix.production_category declaration)) declarations in
  let patterns = List.filter Mixfix.is_pattern declarations in
  let mixfixes = List.filter Mixfix.is_term_or_translation declarations in
  let opening (declaration : Mixfix.t) = match declaration.pattern with
    | first :: second :: _ when Option.is_some (Mixfix.literal_spellings second) && not (List.mem 1 declaration.glued) ->
        Option.value ~default:[] (Mixfix.literal_spellings first)
    | _ -> [] in
  let opened = List.concat_map opening mixfixes in
  let otherwise = List.concat_map (fun (declaration : Mixfix.t) ->
      if opening declaration <> [] then (match declaration.pattern with _ :: rest -> List.concat_map spellings rest | [] -> [])
      else List.concat_map spellings declaration.pattern) (mixfixes @ productions @ patterns) in
  let cases = if List.exists Mixfix.is_cases declarations then ["of"] else [] in
  let reserved = "where" :: cases @ otherwise in
  List.filter (fun word -> Lexer.name word && not (List.mem word reserved)) opened |> List.sort_uniq String.compare

(** The words a notation's literals reserve, which are no names of terms and
    no names of types. *)
type excluded = { words : Earley.words; type_words : Earley.words }

type grammar = { productions : Form.t Earley.grammar; excluded : excluded }

(** The grammar of a notation state. The sections of its infix operators,
    which make every parenthesis begin several more parses, are included
    only by the grammar [~sections] asks for, which {!forest} uses for input
    that has a placeholder and no other. What the grammar has in common with
    [earlier], if one is given, it shares, whichever notation that reads
    ({!Earley.extend}). *)
let grammar ~sections ~earlier notation =
  let open Earley in
  let n category = Nonterminal category in
  let s spelling = Terminal (Literal spelling) in
  let rule ?(label = Form.Fixed) name category symbols = {name; label; category; symbols} in
  let form (declaration : Mixfix.t) = {Form.id = Ident.to_string declaration.name; declaration} in
  let declarations = read_declarations notation in
  let productions = List.filter (fun declaration -> Option.is_some (Mixfix.production_category declaration)) declarations in
  let mixfixes = List.filter Mixfix.is_term_or_translation declarations in
  let type_mixfixes = List.filter Mixfix.is_type_notation declarations in
  let canonical text = match List.assoc_opt text core_spellings with Some token -> token | None -> text in
  let literals declarations = List.concat_map (fun notation ->
      List.concat_map (fun item -> Option.fold ~none:[] ~some:(List.map canonical) (Mixfix.spelled_item item))
        notation.Mixfix.pattern) declarations in
  let spelled = function
    | [text] -> Literal (canonical text)
    | texts -> Literals (List.sort_uniq String.compare (List.map canonical texts)) in
  let literal texts = Terminal (spelled texts) in
  (* A literal a notation glues to the operand before it, as [f[A]] glues
     its [ to f, is read only where it touches that operand. A construct
     opening with a literal spelled the same way, as the list [[x]] does,
     then cannot open touching an operand: [f [x]] applies f to a list, and
     [f[x]] is the image. A symbol ends an operand only where the parse
     closes a construct with it, so the interval in [|[a, b]|] still opens
     against the bar that opens the magnitude. *)
  let glued_spellings = List.concat_map (fun notation ->
      List.concat (List.mapi (fun index item -> match Mixfix.literal_spellings item with
          | Some texts when List.mem index notation.Mixfix.glued -> List.map canonical texts
          | Some _ | None -> []) notation.Mixfix.pattern)) declarations in
  let item_literal notation index texts =
    if List.mem index notation.Mixfix.glued then Terminal (Attached (spelled texts))
    else if index = 0 && List.exists (fun text -> List.mem (canonical text) glued_spellings) texts
    then Terminal (Detached (spelled texts))
    else literal texts in
  (* [case] stays a name, so a function may still be called [case]; [of] is
     reserved where case analysis is in scope, or [case p of x] would also
     read as that function applied to a variable named [of]. *)
  let patterns = List.filter Mixfix.is_pattern declarations in
  let has_cases = List.exists Mixfix.is_cases declarations in
  let case_words = if has_cases then ["of"] else [] in
  let near = Option.map (fun grammar -> grammar.excluded) earlier in
  let excluded = {
    words = Earley.words ?near:(Option.map (fun near -> near.words) near)
        ("where" :: case_words @ literals (mixfixes @ productions @ patterns));
    type_words = Earley.words ?near:(Option.map (fun near -> near.type_words) near) ("where" :: literals type_mixfixes)} in
  let names = Terminal (Name_except excluded.words) in
  let type_names = Terminal (Name_except excluded.type_words) in
  (* An opening word ({!opening_words}) is a name too, as [max] is in
     [max a b] beside the finite maximum [max(a; i ∈ S. f i)]: the parse
     takes it as the notation only where the notation's shape follows, and
     {!fewest_word_names} settles input that reads both ways for the
     notation. *)
  let opening_names = match opening_words declarations with
    | [] -> []
    | words -> [rule word_name "name" [literal words]] in
  let rules = opening_names @ [
    rule "name" "name" [names];
    rule "qualified" "name" [n "name"; s "."; Terminal (Class Name)];
    rule "type_path" "type_path" [type_names];
    rule "type_qualified" "type_path" [n "type_path"; s "."; Terminal (Class Name)];
    rule "term_name" "atom" [n "name"];
    rule "raw_path" "raw_path" [Terminal (Class Name)];
    rule "raw_qualified" "raw_path" [n "raw_path"; s "."; Terminal (Class Name)];
    rule "raw_constant" "atom" [s "@"; n "raw_path"];
    rule "abbreviation" "atom" [s "?"; Terminal (Class Name)];
    rule "ellipsis" "atom" [s "..."];
    rule "application" "application" [n "application"; n "atom"];
    rule "application_atom" "application" [n "atom"];
    rule "group" "atom" [s "("; n "term"; s ")"];
    rule "ascription" "atom" [s "("; n "term"; s ":"; n "type"; s ")"];
    rule "variable" "atom" [s "@v"; s "("; Terminal (Class String_literal); s ","; n "type"; s ")"];
    rule "constant" "atom" [s "@c"; s "("; Terminal (Class String_literal); s ","; n "type"; s ")"];
    rule "explicit_abstraction" "atom" [s "@abs"; s "("; n "atom"; s ","; n "term"; s ")"];
    rule "abstraction" "binder" [s "\\"; n "binders"; s "."; n "term"];
    rule "binder_variable" "binder_variable" [names];
    rule "typed_binder" "binder_variable" [names; s ":"; n "type"];
    rule "grouped_binder" "binder_variable" [s "("; names; s ":"; n "type"; s ")"];
    rule "one_binder" "binders" [n "binder_variable"];
    rule "more_binders" "binders" [n "binder_variable"; n "binders"];
    rule "type_variable" "type_atom" [Terminal (Class Type_variable)];
    rule "sorted_type_variable" "type_atom" [Terminal (Class Type_variable); s ":"; n "sort"];
    rule "bare_sort" "sort" [n "type_path"];
    rule "brace_sort" "sort" [s "{"; n "sort_classes"; s "}"];
    rule "one_class" "sort_classes" [n "type_path"];
    rule "more_classes" "sort_classes" [n "type_path"; s ","; n "sort_classes"];
    rule "type_name" "type_atom" [n "type_path"];
    rule "type_group" "type_atom" [s "("; n "type"; s ")"];
    rule "type_application_atom" "type_application" [n "type_atom"];
    rule "type_application" "type_application" [n "type_path"; n "type_arguments"];
    rule "type_argument" "type_arguments" [n "type_atom"];
    rule "type_arguments" "type_arguments" [n "type_atom"; n "type_arguments"];
    rule "explicit_type_variable" "type_atom" [s "@tv"; s "("; Terminal (Class String_literal); s ")"];
    rule "explicit_type_constructor" "type_atom" [s "@ty"; s "("; Terminal (Class String_literal); n "explicit_type_arguments"; s ")"];
    rule "no_explicit_type_arguments" "explicit_type_arguments" [];
    rule "explicit_type_arguments" "explicit_type_arguments" [s ","; n "type"; n "explicit_type_arguments"];
  ] in
  (* Every precedence a slot reads at is a level, whether the slot belongs to
     notation or to a production of a syntax category. *)
  let levels = List.sort_uniq Int.compare
      (0 :: backtick_precedence :: backtick_precedence + 1 :: List.concat_map (fun notation ->
           notation.Mixfix.precedence :: List.filter_map Mixfix.item_precedence notation.pattern) (mixfixes @ productions))
      |> List.filter (fun p -> p < Mixfix.application_precedence) in
  (* Binders extend as far right as possible. Each precedence level reads
     in three categories: [ordinary] syntax has more of its enclosing term
     to its right, [open] syntax reaches the right edge of a delimited part,
     and [general] syntax is open syntax or a binder. A binder may stand
     only where the whole chain of slots above it is open: in [p ∧ ∀x. q]
     and [¬∀x. p], but not as the left operand of [∧] in [¬∀x. p x ∧ q],
     which has the one reading [¬∀x. (p x ∧ q)], nor in [∀x. x R y], which
     is not [(∀x. x) R y]. Parentheses still admit one through [atom]. *)
  let category_at kind p =
    if p = Mixfix.atom_precedence then "atom"
    else if p = Mixfix.application_precedence then "application"
    else kind ^ ":" ^ string_of_int p in
  (* A slot that is not a pattern's last reads open syntax when the slot is
     delimited, a literal on either side of it, and at 0 it may be a binder
     whatever follows, as within brackets. *)
  let inner_category ~delimited p =
    if p = 0 then category_at "general" 0 else category_at (if delimited then "open" else "ordinary") p in
  let slot_categories ~open_right pattern =
    let last = List.length pattern - 1 in
    let literal_at index = Option.fold ~none:false ~some:Mixfix.is_literal (List.nth_opt pattern index) in
    List.mapi (fun index item ->
        let p = Option.value (Mixfix.argument_precedence item) ~default:0 in
        if index = last then category_at (if open_right then "general" else "ordinary") p
        else inner_category ~delimited:(List.exists literal_at (List.init index Fun.id) && literal_at (index + 1)) p) pattern in
  let mixfix_rules = List.concat_map (fun notation ->
      let own = form notation in
      let id = own.id in
      let sequence slot = "sequence:" ^ id ^ ":" ^ slot in
      let read ?(replace = []) ~open_right () =
        let categories = slot_categories ~open_right notation.pattern in
        List.mapi (fun index (item, category) -> match item with
            | _ when List.mem_assoc index replace -> List.assoc index replace
            | Mixfix.Literal texts -> item_literal notation index texts
            | Argument _ -> n category
            | Sequence (slot, _, _) -> n (sequence slot)
            | Binder _ -> n "binder_variable"
            | Binders _ -> n "binders"
            | Numeral _ -> Terminal (Class Numeral)
            | Character _ -> Terminal (Class Character_literal)
            | Text _ -> Terminal (Class String_literal)
            | Category (_, category) -> n ("category:" ^ category)) (List.combine notation.pattern categories) in
      (* Notation below application precedence reads at both edges: open on
         the right where its own place is, ordinary where it is not. *)
      let main =
        let label = Form.Notation own in
        if notation.precedence = Mixfix.atom_precedence then [rule ~label ("mixfix:" ^ id) "atom" (read ~open_right:false ())]
        else if right_open notation then [rule ~label ("mixfix:" ^ id) "binder" (read ~open_right:true ())]
        else [rule ~label ("mixfix:" ^ id) (category_at "ordinary" notation.precedence) (read ~open_right:false ());
              rule ~label ("open_mixfix:" ^ id) (category_at "open" notation.precedence) (read ~open_right:true ())] in
      (* An operator shorthand writes its operator alone in parentheses. *)
      let section = match Mixfix.operator notation, Mixfix.operator_literals notation with
        | Some _, (_ :: _ as literals) ->
            [rule ~label:(Section own) ("section:" ^ id) "atom" ((s "(" :: List.map literal literals) @ [s ")"])]
        | _ -> [] in
      (* An infix operator also has the sections that leave one operand to
         a placeholder, a function of that operand. [section_left:p] reads
         what the operator of precedence [p] reads with its left operand the
         placeholder: a chain of left-associative operators of that
         precedence continues it, as [· + a + b] does. [section_right:p] reads
         the operator with its right operand the placeholder, as in
         [a + b + ·], and a chain of right-associative ones continues it. *)
      let operand_sections = match Mixfix.infix_operands notation with
        | Some ((_, left), (_, right)) when sections && notation.precedence < Mixfix.application_precedence ->
            let last = List.length notation.pattern - 1 in
            let label = Form.Notation own in
            let named kind = kind ^ ":" ^ id in
            let before = operand_section_left notation.precedence and after = operand_section_right notation.precedence in
            [rule ~label (named "section_left") before (read ~replace:[0, s placeholder] ~open_right:true ());
             rule ~label (named "section_right") after (read ~replace:[last, s placeholder] ~open_right:false ())]
            @ (if left = notation.precedence
               then [rule ~label (named "section_left_more") before (read ~replace:[0, n before] ~open_right:true ())] else [])
            @ (if right = notation.precedence
               then [rule ~label (named "section_right_more") after (read ~replace:[last, n after] ~open_right:false ())] else [])
        | Some _ | None -> [] in
      let sequences = List.concat_map (function
          | Mixfix.Sequence (slot, precedence, separator) ->
              let many = sequence slot in
              let nonempty = many ^ ":nonempty" in
              let named kind = kind ^ ":" ^ many in
              [rule ~label:(Sequence Empty) (named "empty_elements") many [];
               rule ~label:(Sequence Many) (named "elements") many [n nonempty];
               rule ~label:(Sequence One) (named "element") nonempty [n (inner_category ~delimited:true precedence)];
               rule ~label:(Sequence Cons) (named "elements_cons") nonempty
                 [n (inner_category ~delimited:true precedence); literal separator; n nonempty]]
          | Literal _ | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> []) notation.pattern in
      main @ section @ operand_sections @ sequences) mixfixes in
  (* A name between backticks is an infix operator applying it to its
     operands, read at both edges as a notation is. Written alone in
     parentheses it is refused rather than read as a section, since the
     name alone is already the function; so is an operator a notation
     spells in backticks. *)
  let backtick_rules =
    let operand = category_at "ordinary" (backtick_precedence + 1) in
    let operator = [s "`"; n "name"; s "`"] in
    let declared = List.concat_map (fun notation ->
        List.concat_map (fun item -> match Mixfix.literal_spellings item with
            | Some texts -> List.filter (fun text -> Option.is_some (Lexer.backticked text)) texts
            | None -> []) notation.Mixfix.pattern) mixfixes in
    [rule "backtick" (category_at "ordinary" backtick_precedence) ((n operand :: operator) @ [n operand]);
     rule "open_backtick" (category_at "open" backtick_precedence)
       ((n operand :: operator) @ [n (category_at "general" (backtick_precedence + 1))]);
     rule "backtick_section" "atom" ((s "(" :: operator) @ [s ")"])]
    (* The operator has the sections with a placeholder that every infix
       one has, though it does not associate, so none continues a chain. *)
    @ (if not sections then [] else
         let before = "section_left:backtick" and after = "section_right:backtick" in
         let atom nonterminal = rule ~label:Form.Placeholder_section ("placeholder_" ^ nonterminal) "atom"
             [s "("; n nonterminal; s ")"] in
         [rule "section_left_backtick" before ((s placeholder :: operator) @ [n (category_at "general" (backtick_precedence + 1))]);
          rule "section_right_backtick" after ((n operand :: operator) @ [s placeholder]);
          atom before; atom after])
    @ (if declared = [] then [] else [rule "declared_backtick_section" "atom" [s "("; literal declared; s ")"]]) in
  (* Case analysis is core syntax whose meaning comes from the case
     declarations in scope, found by the constructors an arm names. *)
  let case_rules = if not has_cases then [] else
      let arrows = ["==>"; "⇒"] in
      (* A pattern is a term, of which only constructor applications
         elaborate. It is read above every notation spelled with the arm's
         arrow, and without a binder, which would extend over the arrow, so
         an arm whose body is an implication has one reading. *)
      let pattern =
        let spelled_with_arrow notation = List.exists (fun item ->
            Option.fold ~none:false ~some:(List.exists (fun text -> List.mem text arrows)) (Mixfix.literal_spellings item))
            notation.Mixfix.pattern in
        let arrow_precedences = List.filter_map (fun notation ->
            if spelled_with_arrow notation then Some notation.Mixfix.precedence else None) mixfixes in
        match List.find_opt (fun level -> List.for_all (fun p -> level > p) arrow_precedences) levels with
        | Some level -> "ordinary:" ^ string_of_int level
        | None -> "application" in
      [rule "pattern_plain" "match_pattern" [n "pattern_as"];
       rule "pattern_when" "match_pattern" [n "pattern_as"; s "when"; n "general:0"];
       rule "pattern_base" "pattern_as" [n pattern];
       rule "pattern_as" "pattern_as" [n pattern; s "as"; n "binder_variable"];
       rule "pattern_or" "atom" [s "("; n "match_pattern"; s "|"; n "pattern_choices"; s ")"];
       rule "one_choice" "pattern_choices" [n "match_pattern"];
       rule "more_choices" "pattern_choices" [n "match_pattern"; s "|"; n "pattern_choices"];
       rule "pattern_as_group" "atom" [s "("; n "pattern_as_only"; s ")"];
       rule "pattern_as_only" "pattern_as_only" [n pattern; s "as"; n "binder_variable"];
       rule "pattern_when_group" "atom" [s "("; n "pattern_as"; s "when"; n "general:0"; s ")"];
       rule "case" "binder" [s "case"; n "general:0"; s "of"; n "case_arms"];
       rule "one_arm" "case_arms" [n "case_arm"];
       rule "more_arms" "case_arms" [n "case_arm"; s "|"; n "case_arms"];
       rule "case_arm" "case_arm" [n "match_pattern"; Terminal (Literals arrows); n "general:0"]] in
  (* A pattern production of [binder] is another way to bind a variable;
     one of another category is read where a pattern's slot asks for it. *)
  let patterns_of category = if category = "binder" then "binder_variable" else "patterns:" ^ category in
  let pattern_rules = List.filter_map (fun declaration -> Option.map (fun (category, _, _) ->
      let own = form declaration in
      rule ~label:(Pattern own) ("pattern:" ^ own.id) (patterns_of category)
          (List.mapi (fun index -> function
              | Mixfix.Literal texts -> item_literal declaration index texts
              | Binder _ -> n "binder_variable"
              | Category (_, category) -> n (patterns_of category)
              | Argument _ | Sequence _ | Binders _ | Numeral _ | Character _ | Text _ ->
                  Internal_error.violated "a pattern production has a slot other than a binder or category") declaration.pattern))
      (Mixfix.pattern_parts declaration)) declarations in
  let production_rules = List.filter_map (fun production -> Option.map (fun category ->
      let own = form production in
      rule ~label:(Production own) ("production:" ^ own.id) ("category:" ^ category)
        (List.mapi (fun index -> function
            | Mixfix.Literal texts -> item_literal production index texts
            | Argument (_, p) -> n (inner_category ~delimited:true p)
            | Category (_, category) -> n ("category:" ^ category)
            | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ ->
                Internal_error.violated "a production has a slot other than an argument or category") production.pattern))
      (Mixfix.production_category production)) productions in
  let rec term_levels = function
    | [] -> []
    | level :: rest ->
        let category kind = kind ^ ":" ^ string_of_int level in
        let next kind = match rest with [] -> "application" | next :: _ -> kind ^ ":" ^ string_of_int next in
        [rule ("pass:" ^ category "ordinary") (category "ordinary") [n (next "ordinary")];
         rule ("pass:" ^ category "open") (category "open") [n (next "open")];
         rule ("pass:" ^ category "general") (category "general") [n (category "open")];
         rule ("bind:" ^ category "general") (category "general") [n "binder"]]
        @ term_levels rest in
  let type_category precedence =
    if precedence = Mixfix.atom_precedence then "type_atom"
    else if precedence = Mixfix.application_precedence then "type_application"
    else "type:" ^ string_of_int precedence in
  let type_mixfix_rules = List.map (fun notation ->
      let own = form notation in
      rule ~label:(Type_notation own) ("type_mixfix:" ^ own.id) (type_category notation.precedence)
        (List.map (function
            | Mixfix.Literal texts -> literal texts
            | Argument (_, precedence) -> n (type_category precedence)
            | Numeral _ -> Terminal (Class Numeral)
            | Binder _ | Binders _ | Sequence _ | Character _ | Text _ | Category _ ->
                Internal_error.violated "a declared type notation has a term-only slot") notation.pattern)) type_mixfixes in
  let type_precedences = List.sort_uniq Int.compare
      (0 :: List.concat_map (fun notation ->
          notation.Mixfix.precedence :: List.filter_map Mixfix.argument_precedence notation.pattern) type_mixfixes)
      |> List.filter (fun precedence -> precedence < Mixfix.application_precedence) in
  let rec type_levels = function
    | [] -> []
    | level :: rest ->
        let category = "type:" ^ string_of_int level in
        let next = match rest with [] -> "type_application" | next :: _ -> "type:" ^ string_of_int next in
        rule ("pass:" ^ category) category [n next] :: type_levels rest in
  (* A section is an infix expression in parentheses, for each precedence
     at which one has operands. *)
  let section_atoms = if not sections then [] else List.sort_uniq Int.compare (List.filter_map (fun (notation : Mixfix.t) ->
      Option.map (fun _ -> notation.precedence) (Mixfix.infix_operands notation)) mixfixes)
    |> List.filter (fun precedence -> precedence < Mixfix.application_precedence)
    |> List.concat_map (fun precedence ->
        let atom nonterminal = rule ~label:Form.Placeholder_section ("placeholder_" ^ nonterminal) "atom"
            [s "("; n nonterminal; s ")"] in
        [atom (operand_section_left precedence); atom (operand_section_right precedence)]) in
  let productions = rules @ backtick_rules @ case_rules @ pattern_rules @ mixfix_rules @ section_atoms @ production_rules @ type_mixfix_rules @ term_levels levels @ type_levels type_precedences
    @ [rule "term" "term" [n "general:0"];
       rule "type" "type" [n "type:0"]] in
  let productions = match earlier with
    | None -> Earley.grammar productions
    | Some earlier -> Earley.extend ~same_label:Form.same earlier.productions productions in
  {productions; excluded}

let malformed () = Internal_error.violated "the mathematical grammar produced an invalid syntax tree"

(** The name of a notation's own bound variable: not a spelling of any name,
    so neither source nor another notation can refer to it. *)
let template_variable name = name ^ "\u{00B7}"

(** The variable a placeholder section abstracts over: a template variable,
    which no source can name, so that it captures nothing in the other
    operands, and which, bound innermost, is the one a nested section's own
    placeholder means. *)
let section_variable = template_variable "section"

let rec template_slot name =
  let mark = template_variable "" in
  if not (String.ends_with ~suffix:mark name) then None
  else
    let slot = String.sub name 0 (String.length name - String.length mark) in
    match template_slot slot with Some _ as inner -> inner | None -> Some slot

(** Choices are numbered from one counter, so that no two choices made
    anywhere share an identity. *)
let choices = Atomic.make 0

let choice range readings = {node = Choice {identity = Atomic.fetch_and_add choices 1; readings}; range}

(** Whether syntax refers to a name unbound within it: in every reading, in
    none, or in some readings and not others. *)
type mention = Never | Sometimes | Always

let either left right = match left, right with
  | Always, _ | _, Always -> Always
  | Never, Never -> Never
  | Sometimes, (Never | Sometimes) | Never, Sometimes -> Sometimes

let of_bool mentioned = if mentioned then Always else Never

let rec mentions name term = match term.node with
  | Choice {readings; _} ->
      (match List.sort_uniq compare (List.map (mentions name) readings) with
       | [mention] -> mention
       | _ -> Sometimes)
  | Notated (_, _, inner) -> mentions name inner
  | Name ident -> of_bool (Ident.components ident = [name])
  | Variable (other, _) -> of_bool (other = name)
  | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ | Bound _ -> Never
  | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) ->
      either (mentions name f) (mentions name x)
  | Pattern_as (p, b) -> either (mentions name p) (of_bool (b.name = name))
  | Abstraction (binders, body) ->
      if List.exists (fun (binder : binder) -> binder.name = name) binders then Never else mentions name body
  | Ascription (body, _) -> mentions name body
  | Case (scrutinee, arms) ->
      (* An arm's pattern, which reads one way, binds its variables in its
         body; a guard refers to what its own pattern does not bind. *)
      (* Only the forms a pattern is built from can bind or guard. *)
      let[@warning "-4"] rec binds (pattern : term) = match pattern.node with
        | Notated (_, _, inner) | Ascription (inner, _) -> binds inner
        | Name ident -> Ident.components ident = [name]
        | Application (f, x) | Pattern_or (f, x) -> binds f || binds x
        | Pattern_as (p, b) -> binds p || b.name = name
        | Pattern_when (p, _) -> binds p
        | _ -> false in
      let[@warning "-4"] rec conditions (pattern : term) = match pattern.node with
        | Pattern_when (p, g) -> conditions p || (not (binds p) && mentions name g = Always)
        | Pattern_as (p, _) | Notated (_, _, p) | Ascription (p, _) -> conditions p
        | Pattern_or (p, q) | Application (p, q) -> conditions p || conditions q
        | _ -> false in
      List.fold_left (fun mention (pattern, body) ->
          either mention (if conditions pattern then Always else if binds pattern then Never else mentions name body))
        (mentions name scrutinee) arms

(** The most readings of one piece of syntax that are ever spelt out one by
    one. *)
let max_readings = 256

exception Too_many_readings

(** Every reading of packed syntax, its choices made, in the order of their
    readings. A choice met twice, as one in an argument its notation uses
    twice, reads the same way both times. More than [max_readings] raise
    {!Too_many_readings}. *)
let expansions term =
  let ( let* ) results continue =
    let combined = List.concat_map continue results in
    if List.compare_length_with combined max_readings > 0 then raise Too_many_readings;
    combined in
  let rec expand chosen (term : term) = match term.node with
    | Choice {identity; readings} ->
        (match List.assoc_opt identity chosen with
         | Some index -> expand chosen (List.nth readings index)
         | None ->
             let* index, reading = List.mapi (fun index reading -> index, reading) readings in
             expand ((identity, index) :: chosen) reading)
    | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _ | Bound _ ->
        [chosen, term]
    | Application (f, x) -> pair chosen f x (fun f x -> Application (f, x)) term
    | Explicit_abstraction (f, x) -> pair chosen f x (fun f x -> Explicit_abstraction (f, x)) term
    | Pattern_or (f, x) -> pair chosen f x (fun f x -> Pattern_or (f, x)) term
    | Pattern_when (f, x) -> pair chosen f x (fun f x -> Pattern_when (f, x)) term
    | Pattern_as (p, b) -> let* chosen, p = expand chosen p in [chosen, {term with node = Pattern_as (p, b)}]
    | Abstraction (binders, body) ->
        let* chosen, body = expand chosen body in [chosen, {term with node = Abstraction (binders, body)}]
    | Ascription (body, ty) -> let* chosen, body = expand chosen body in [chosen, {term with node = Ascription (body, ty)}]
    | Notated (name, literals, inner) ->
        let* chosen, inner = expand chosen inner in [chosen, {term with node = Notated (name, literals, inner)}]
    | Case (scrutinee, arms) ->
        let* chosen, scrutinee = expand chosen scrutinee in
        let* chosen, arms = List.fold_right (fun (pattern, body) rest ->
            let* chosen, arms = rest in
            let* chosen, pattern = expand chosen pattern in
            let* chosen, body = expand chosen body in
            [chosen, (pattern, body) :: arms]) arms [chosen, []] in
        [chosen, {term with node = Case (scrutinee, arms)}]
  and pair chosen f x build term =
    let* chosen, f = expand chosen f in
    let* chosen, x = expand chosen x in
    [chosen, {term with node = build f x}] in
  List.map snd (expand [] term)

(** Syntax read in parentheses spans them, in every reading. A term that is
    no choice has the one reading, whatever its form. *)
let[@warning "-4"] rec regroup range term = match term.node with
  | Choice {readings; _} -> choice range (List.map (regroup range) readings)
  | _ -> {term with range}

let range_of = function Earley.Lexeme token -> token.Lexer.range | Packed {range; _} -> range

let token_value text = function
  | Earley.Lexeme {Lexer.kind; _} -> text kind
  | Packed _ -> None

(* What a token the grammar places here holds. *)
let token_text text node = match token_value text node with Some value -> value | None -> malformed ()

let string = token_text Lexer.string_text
let name_token = token_text Lexer.name_text
let type_variable_token = token_text Lexer.type_variable_text

(* What was read for the literal paired with it, as a pattern's items are. *)
let literal_range (item, child) = match child with
  | Earley.Lexeme token when Mixfix.is_literal item -> Some token.Lexer.range
  | Earley.Lexeme _ | Packed _ -> None

(* What was read for the slot of the kind [slot_of] selects named [slot]. *)
let child_at slot_of arguments slot = List.find_map (fun (item, child) ->
    if slot_of item = Some slot then Some child else None) arguments

(** Syntax read by a translated notation's slots: a term, or a production
    of a category with the values of its slots. *)
type value = Syntax of term | Node of string * value list

let max_expansion = 100_000

(* The most bytes of literal text an input's expansion allowance grows
   with. A literal is one token, but each character of a string, and each
   digit of a numeral, expands to a tree of its code's bits, far larger
   than a token's reading: a literal's text is allowed as much as a token
   only up to this many bytes, the ceiling every input had before tokens
   were allowed for up to the lexer's limit, so that a literal too long for
   it is refused before any of its expansion is built. *)
let literal_allowance = 12_500

let max_translation_depth = 512

(** What decoding needs besides the forest: the notation's declarations by
    canonical name, which a translation calls by, a poll for cancellation
    and the work budget, and each forest node's term once decoded. *)
type decoder = {
  declarations : string -> Mixfix.t option;
  poll : unit -> unit;
  expansion_limit : int;
  mutable translation_work : int;
  mutable translation_depth : int;
  terms : (int, (term, Diagnostic.t) result) Hashtbl.t;
  grouped : opening:Source.range -> closing:Source.range -> unit;
      (** Told of the parentheses of each group decoded, [(t)] read as [t]. *)
}

(** Of the failures of several readings, the one to report: the narrowest,
    which the deepest reading met, and of equally narrow ones the first in
    the grammar's order. *)
let best failures =
  let width (diagnostic : Diagnostic.t) = diagnostic.primary.stop - diagnostic.primary.start in
  match List.stable_sort (fun left right -> Int.compare (width left) (width right)) failures with
  | first :: _ -> first
  | [] -> malformed ()

(** [build] applied to each of [candidates], those whose syntax is not well
    formed, as one capturing a variable is, dropped. When every one is, the
    best failure is raised. Exhausted resources are not ill-formed syntax and
    propagate. *)
let surviving build candidates =
  let failures = ref [] in
  let built = List.filter_map (fun candidate ->
      match build candidate with
      | value -> Some value
      | exception Diagnostic.Rejected diagnostic when diagnostic.code <> Diagnostic.Parse_resource ->
          failures := diagnostic :: !failures;
          None) candidates in
  if built = [] then raise (Diagnostic.Rejected (best (List.rev !failures)));
  built

(** Every reading of a forest node, each of its derivations decoded by
    [decode] into the readings it has where a part of it reads several
    ways. *)
let readings decode = function
  | Earley.Lexeme _ -> malformed ()
  | Packed {range; derivations; _} -> List.concat (surviving (decode range) derivations)

let ( let* ) readings continue = List.concat_map continue readings

(** Every combination of one reading of each part, the first part's
    reading varying slowest, as the grammar orders trees. *)
let rec combinations = function
  | [] -> [[]]
  | (slot, readings) :: rest ->
      let* reading = readings in
      let* others = combinations rest in
      [(slot, reading) :: others]

let rec name node = node |> readings (fun _ derivation -> match derivation.Earley.production.name, derivation.children with
    | ("name" | "word_name" | "type_path" | "raw_path"), [token] -> [Ident.of_string (name_token token)]
    | ("qualified" | "type_qualified" | "raw_qualified"), [parent; _; last] ->
        let* parent = name parent in
        [Ident.make (Ident.components parent @ [name_token last])]
    | _ -> malformed ())

(* A name with where it is written. *)
let written node = List.map (fun ident -> ident, range_of node) (name node)

let rec typ decoder node = node |> readings (fun range derivation ->
    decoder.poll ();
    let make type_node = {type_node; range} in
    match derivation.Earley.production.label, derivation.production.name, derivation.children with
    | Form.Type_notation {id; declaration}, _, children ->
        let pattern = List.combine declaration.pattern children in
        let* arguments = combinations (List.filter_map (fun (item, child) ->
            Option.map (fun slot -> slot, typ decoder child) (Mixfix.argument_slot item)) pattern) in
        let rec expand = function
          | Mixfix.Type_parameter name -> (match List.assoc_opt name arguments with Some ty -> ty | None -> malformed ())
          | Type_constructor (name, arguments) -> make (Type_constructor (name, List.map expand arguments))
          | Type_binary (base, double, successor, slot) ->
              let digits = match child_at Mixfix.numeral_slot pattern slot with
                | Some child -> token_text Lexer.numeral_text child
                | None -> malformed () in
              (match Mixfix.bits digits with
               | true :: rest ->
                   List.fold_left (fun inner bit ->
                       decoder.poll ();
                       make (Type_constructor ((if bit then successor else double), [inner])))
                     (make (Type_constructor (base, []))) rest
               | _ -> malformed ()) in
        let literals = List.filter_map literal_range pattern in
        (match Mixfix.type_template declaration with
         | Some body -> [make (Type_notated (id, literals, expand body))]
         | None -> malformed ())
    | Form.Fixed, "type_variable", [token] -> [make (Type_variable (type_variable_token token))]
    | Form.Fixed, "sorted_type_variable", [variable; _; sort] ->
        let* classes = classes sort in
        [make (Type_sorted (type_variable_token variable, classes))]
    | Form.Fixed, "type_name", [path] -> let* ident = name path in [make (Type_name (ident, []))]
    | Form.Fixed, "type_application", [head; arguments] ->
        let* ident = name head in
        let* arguments = types decoder arguments in
        [make (Type_name (ident, arguments))]
    | Form.Fixed, "explicit_type_variable", [_; _; text; _] -> [make (Type_variable (string text))]
    | Form.Fixed, "explicit_type_constructor", [_; _; text; arguments; _] ->
        let* arguments = types decoder arguments in
        [make (Type_constructor (string text, arguments))]
    | Form.Fixed, "type_group", [opening; body; closing] ->
        decoder.grouped ~opening:(range_of opening) ~closing:(range_of closing);
        List.map (fun (ty : typ) -> {ty with range}) (typ decoder body)
    | Form.Fixed, _, [body] -> typ decoder body
    | (Form.Fixed | Form.Notation _ | Form.Section _ | Form.Placeholder_section | Form.Sequence _ | Form.Pattern _ | Form.Production _), _, _ -> malformed ())

(** The classes of a sort, each with where it is written, in the order they
    were written; the elaborator normalises them. *)
and classes node = node |> readings (fun _ derivation -> match derivation.Earley.production.name, derivation.children with
    | ("bare_sort" | "one_class"), [path] -> List.map (fun class_ -> [class_]) (written path)
    | "brace_sort", [_; body; _] -> classes body
    | "more_classes", [path; _; rest] ->
        let* class_ = written path in
        let* rest = classes rest in
        [class_ :: rest]
    | _ -> malformed ())

and types decoder node = node |> readings (fun _ derivation -> match derivation.Earley.production.name, derivation.children with
    | "no_explicit_type_arguments", [] -> [[]]
    | "explicit_type_arguments", [_; first; rest] | "type_arguments", [first; rest] ->
        let* first = typ decoder first in
        let* rest = types decoder rest in
        [first :: rest]
    | "type_argument", [first] -> List.map (fun ty -> [ty]) (typ decoder first)
    | _ -> malformed ())

(** What a binder position binds: a variable, or a pattern of a declared
    pattern production with what each of its binder slots binds. *)
type bound = Simple of binder | Destructured of Mixfix.t * (string * bound) list

(** What a binder position binds as written, and whether it is an
    unparenthesised [x : τ], whose annotation also covers the bare names
    before it in a list of binders. *)
let rec written_binder decoder node = node |> readings (fun range derivation ->
    match derivation.Earley.production.label, derivation.children with
    | Form.Pattern {declaration; _}, children ->
        let* parts = combinations (List.filter_map (fun (item, child) ->
            Option.map (fun slot -> slot, binder decoder child) (Mixfix.pattern_slot item))
            (List.combine declaration.pattern children)) in
        [Destructured (declaration, parts), false]
    | Form.Fixed, children ->
        let make token annotation = Simple {name = name_token token; annotation; range; shared = false} in
        (match derivation.production.name, children with
         | "binder_variable", [token] -> [make token None, false]
         | "typed_binder", [token; _; ty] ->
             let* ty = typ decoder ty in
             [make token (Some ty), true]
         | "grouped_binder", [_; token; _; ty; _] ->
             let* ty = typ decoder ty in
             [make token (Some ty), false]
         | _ -> malformed ())
    | (Form.Notation _ | Form.Section _ | Form.Placeholder_section | Form.Sequence _ | Form.Production _ | Form.Type_notation _), _ -> malformed ())

and binder decoder node = List.map fst (written_binder decoder node)

(** The variables a binder position binds. *)
let rec bound_names = function
  | Simple binder -> [binder.name]
  | Destructured (_, parts) -> List.concat_map (fun (_, part) -> bound_names part) parts

(** A binder position written in a notation's binder slot, every variable of
    which the abstractions the slot labels bind at one type. *)
let rec share = function
  | Simple binder -> Simple {binder with shared = true}
  | Destructured (declaration, parts) -> Destructured (declaration, List.map (fun (slot, part) -> slot, share part) parts)

(** Whether a template refers to the variable of the abstraction over
    [slot] that encloses it. *)
let rec refers slot = function
  | Mixfix.Local name -> name = slot
  | Application (f, x) -> refers slot f || refers slot x
  | Abstraction (other, inner) -> other <> slot && refers slot inner
  | Fold (cons, nil, _) -> refers slot cons || refers slot nil
  | Binary (one, bit0, bit1, _) | Scalar (one, bit0, bit1, _) | Characters (one, bit0, bit1, _) ->
      refers slot one || refers slot bit0 || refers slot bit1
  | Call (_, arguments) -> List.exists (refers slot) arguments
  | Parameter _ | Constant _ | Captured _ -> false

(** Abstract a body over what a binder position binds: over a variable
    directly, and over a pattern through its declaration's template, whose
    abstractions over its binder slots abstract over what they bind. *)
let rec abstract range bound body =
  let make node = {node; range} in
  match bound with
  | Simple binder -> make (Abstraction ([binder], body))
  | Destructured (declaration, parts) ->
      let body_slot, template = match Mixfix.pattern_parts declaration with
        | Some (_, body, template) -> body, template
        | None -> malformed () in
      let rec expand scope = function
        | Mixfix.Parameter slot when slot = body_slot -> body
        | Constant name -> make (Constant name)
        | Captured value -> make (Captured value)
        | Application (f, x) -> make (Application (expand scope f, expand scope x))
        | Abstraction (slot, inner) ->
            (match List.assoc_opt slot parts with
             | Some part -> bind range slot part inner (fun names -> expand (names @ scope) inner)
             | None ->
                 let variable = {name = template_variable slot; annotation = None; range; shared = false} in
                 make (Abstraction ([variable], expand ((slot, variable.name) :: scope) inner)))
        | Local name ->
            (match List.assoc_opt name scope with
             | Some bound -> make (Bound bound)
             | None -> malformed ())
        | Parameter _ | Fold _ | Binary _ | Scalar _ | Characters _ | Call _ -> malformed () in
      expand [] template

(** Abstract a template's abstraction over a binder slot, [inner], over
    what the slot binds; [build] expands [inner] given the name its
    references to the slot have. A pattern has no single variable to name,
    so where [inner] refers to the slot, a fresh variable is bound instead
    and taken apart by the pattern: [∀(a, b) ∈ s. P] under [∀x. x ∈ s ⇒
    body] is [∀x. (λ(a, b). x ∈ s ⇒ P) x]. *)
and bind range slot bound inner build =
  let make node = {node; range} in
  match bound with
  | Simple variable -> abstract range bound (build [(slot, variable.name)])
  | Destructured _ when refers slot inner ->
      (* Unwritable, and distinct from the template variables a pattern's
         own template binds, so neither can capture it. *)
      let variable = {name = template_variable (template_variable slot); annotation = None; range; shared = false} in
      make (Abstraction ([variable],
        make (Application (abstract range bound (build [(slot, variable.name)]), make (Bound variable.name)))))
  | Destructured _ -> abstract range bound (build [])

let rec written_binders decoder node = node |> readings (fun _ derivation -> match derivation.Earley.production.name, derivation.children with
    | "one_binder", [first] -> List.map (fun bound -> [bound]) (written_binder decoder first)
    | "more_binders", [first; rest] ->
        let* first = written_binder decoder first in
        let* rest = written_binders decoder rest in
        [first :: rest]
    | _ -> malformed ())

(** A list of binders, in which an annotation covers its whole group: the
    maximal run of bare names ending at the unparenthesised [x : τ] that
    carries it. A parenthesised [(x : τ)] is a group of its own, and a
    pattern ends a run. *)
let binders decoder node =
  let annotate (written, closes_group) (later, group) =
    match written with
    | Destructured _ -> written :: later, None
    | Simple ({annotation = None; _} as variable) -> Simple {variable with annotation = group} :: later, group
    | Simple {annotation = Some _ as annotation; _} -> written :: later, if closes_group then annotation else None in
  List.map (fun items -> fst (List.fold_right annotate items ([], None))) (written_binders decoder node)

(** One reading of each of a notation's slots other than its term slots,
    which read once, as packed syntax. *)
type slot_reading =
  | Elements of term list
  | One_bound of bound
  | Bounds of bound list
  | Value of value

(** An argument that a binder's declared scope excludes, but which its
    expansion places under the binder, mentioning none of [names]: the
    readings that do are dropped, and when every one does, the first name
    met is reported. *)
let outside_scope names (argument : term) =
  let reject name =
    raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_capture ~phase:Diagnostic.Parsing argument.range
      (Printf.sprintf "%s is outside the scope of the bound variable %s here; rename the bound variable"
         (Source.slice argument.range) name))) in
  let mentioned = List.map (fun name -> name, mentions name argument) names in
  match List.find_opt (fun (_, mention) -> mention = Always) mentioned with
  | Some (name, _) -> reject name
  | None when List.for_all (fun (_, mention) -> mention = Never) mentioned -> argument
  | None ->
      let expansions = try expansions argument with Too_many_readings ->
        raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing argument.range
          (Printf.sprintf "an argument a bound variable must not reach has more than %d readings" max_readings))) in
      let clear reading = List.for_all (fun name -> mentions name reading = Never) names in
      match List.filter clear expansions with
      | [] ->
          let first = List.hd expansions in
          reject (List.find (fun name -> mentions name first = Always) names)
      | [reading] -> reading
      | readings -> choice argument.range readings

(** Every reading of a pattern, which elaboration and hygiene take apart
    reading by reading. *)
let pattern_readings (pattern : term) =
  try expansions pattern with Too_many_readings ->
    raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing pattern.range
      (Printf.sprintf "a pattern has more than %d readings" max_readings)))

(** The term a forest node reads as: its one reading, or a choice among its
    readings, built once however often the forest shares the node. *)
let rec term decoder node = match node with
  (* The placeholder of a section, read only as an operand of an operator
     that its section production reads, stands for the section's variable. *)
  | Earley.Lexeme token when Lexer.spelled token placeholder -> {node = Bound section_variable; range = token.range}
  | Earley.Lexeme _ -> malformed ()
  | Packed {identity; range; _} ->
      let result = match Hashtbl.find_opt decoder.terms identity with
        | Some result -> result
        | None ->
            let result = match readings (derivation decoder) node with
              | [reading] -> Ok reading
              | readings -> Ok (choice range readings)
              | exception Diagnostic.Rejected diagnostic when diagnostic.code <> Diagnostic.Parse_resource -> Error diagnostic in
            Hashtbl.add decoder.terms identity result;
            result in
      match result with
      | Ok term -> term
      | Error diagnostic -> raise (Diagnostic.Rejected diagnostic)

and derivation decoder range (derivation : Form.t Earley.derivation) =
  decoder.poll ();
  let make node = {node; range} in
  match derivation.production.label, derivation.production.name, derivation.children with
  | Form.Notation {id; declaration}, _, children ->
      let arguments = List.combine declaration.pattern children in
      let argument slot = match child_at Mixfix.argument_slot arguments slot with
        | Some child -> term decoder child
        | None -> malformed () in
      let assignments = combinations (List.filter_map (fun (item, child) -> match item with
          | Mixfix.Sequence (slot, _, _) -> Some (slot, List.map (fun elements -> Elements elements) (terms decoder child))
          | Binder slot -> Some (slot, List.map (fun bound -> One_bound bound) (binder decoder child))
          | Binders slot -> Some (slot, List.map (fun bounds -> Bounds bounds) (binders decoder child))
          | Category (slot, _) -> Some (slot, List.map (fun value -> Value value) (node decoder child))
          | Literal _ | Argument _ | Numeral _ | Character _ | Text _ -> None) arguments) in
      (* Each combination of the other slots' readings is a reading of its
         own; one that is not well formed is dropped. *)
      surviving (fun assignment ->
          let reading slot = match List.assoc_opt slot assignment with Some reading -> reading | None -> malformed () in
          (* An argument outside a binder's declared scope must not mention
             the variable the expansion nevertheless places it under. *)
          let variables slot = match List.assoc_opt slot assignment with
            | Some (One_bound bound) -> [bound]
            | Some (Bounds bounds) -> bounds
            | Some (Elements _ | Value _) | None -> [] in
          let exposed = Mixfix.exposed declaration in
          let checked = List.map (fun outside ->
              let names = List.concat_map (fun (slot, other) ->
                  if other = outside then List.concat_map bound_names (variables slot) else []) exposed in
              outside, outside_scope names (argument outside))
              (List.sort_uniq String.compare (List.map snd exposed)) in
          let parameter slot = match List.assoc_opt slot checked with
            | Some argument -> argument
            | None -> argument slot in
          (* [bound] is the binder the expansion abstracts over, and [body],
             where the notation iterates, the inner instance standing for
             its final slot. *)
          (* The template's constants are located at the notation's first
             literal, so that each operand keeps its own occurrence. *)
          let operator = List.find_map literal_range arguments |> Option.value ~default:range in
          let constant node = {node; range = operator} in
          (* The character each string slot stands for within the element
             template of the fold over its characters being expanded. *)
          let current = ref [] in
          let character slot = match List.assoc_opt slot !current with
            | Some character -> character
            | None ->
                match child_at Mixfix.character_slot arguments slot with
                | Some child -> token_text Lexer.character_value child
                | None -> malformed () in
          (* [scope] maps each enclosing abstraction of the expansion to the
             name its variable has in the syntax: the source's own name for a
             binder slot, a template variable's unwritable one otherwise. *)
          let quantified = Mixfix.quantified declaration in
          let rec expand bound body scope = function
            | Mixfix.Constant name -> constant (Constant name)
            (* The quantifier of a binders slot that is not iterated
               through a final slot binds each of its variables in turn. *)
            | Application (f, Abstraction (slot, inner))
              when (match quantified with Some (binders, _) -> binders = slot | None -> false) ->
                let variables = match reading slot with
                  | Bounds bounds -> List.map share bounds
                  | Elements _ | One_bound _ | Value _ -> malformed () in
                let rec nest scope = function
                  | [] -> malformed ()
                  | variable :: rest ->
                      make (Application (expand bound body scope f,
                        bind range slot variable inner (fun names ->
                            if rest = [] then expand bound body (names @ scope) inner else nest (names @ scope) rest))) in
                nest scope variables
            | Captured value -> constant (Captured value)
            | Parameter slot ->
                (match body with
                 | Some (final, inner) when final = slot -> inner
                 | _ -> parameter slot)
            | Application (f, x) -> make (Application (expand bound body scope f, expand bound body scope x))
            | Fold (cons, nil, slot) ->
                let elements = match reading slot with
                  | Elements elements -> elements
                  | One_bound _ | Bounds _ | Value _ -> malformed () in
                let cons = expand bound body scope cons in
                List.fold_right (fun head tail -> make (Application (make (Application (cons, head)), tail)))
                  elements (expand bound body scope nil)
            | Local name ->
                (match List.assoc_opt name scope with Some bound -> make (Bound bound) | None -> malformed ())
            | Call _ -> malformed ()
            | Binary (one, bit0, bit1, slot) ->
                (* A numeral slot's digits, or, within a scalar, the code of
                   the character its slot stands for. *)
                let numeral = match Option.bind (child_at Mixfix.numeral_slot arguments slot) (token_value Lexer.numeral_text) with
                  | Some digits -> digits
                  | None -> string_of_int (Uchar.to_int (character slot)) in
                let one = expand bound body scope one and bit0 = expand bound body scope bit0
                and bit1 = expand bound body scope bit1 in
                (match Mixfix.bits numeral with
                 | true :: rest ->
                     List.fold_left (fun number bit ->
                         decoder.poll ();
                         make (Application ((if bit then bit1 else bit0), number))) one rest
                 | _ -> malformed ())
            | Scalar (zero, one, positive, slot) ->
                (match Uchar.to_int (character slot) with
                 | 0 -> expand bound body scope zero
                 | 1 -> expand bound body scope one
                 | _ -> expand bound body scope positive)
            | Characters (cons, nil, element, slot) ->
                let text = match child_at Mixfix.text_slot arguments slot with
                  | Some child -> token_text Lexer.string_text child
                  | None -> malformed () in
                let oversized () =
                  raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing range
                    (Printf.sprintf "notation expansion exceeds its size limit of %d nodes" decoder.expansion_limit))) in
                (* Each character costs at least four nodes, as counted
                   below, so a string too long for the limit is refused
                   before any of it is expanded. *)
                let characters = String.fold_left (fun count byte ->
                    if Char.code byte land 0xC0 = 0x80 then count else count + 1) 0 text in
                if characters > decoder.expansion_limit / 4 then oversized ();
                (* Count a conservative lower bound for an element. Types and
                   binder annotations are omitted; a choice contributes one
                   node, since any reading must have at least one. *)
                let element_size limit root =
                  let rec count total = function
                    | [] -> total
                    | (term : term) :: rest ->
                        decoder.poll ();
                        let total = total + 1 in
                        if total > limit then oversized ();
                        let rest = match term.node with
                          | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) -> f :: x :: rest
                          | Abstraction (_, body) | Ascription (body, _) | Pattern_as (body, _) | Notated (_, _, body) -> body :: rest
                          | Case (scrutinee, arms) ->
                              scrutinee :: List.fold_left (fun rest (pattern, body) -> pattern :: body :: rest) rest arms
                          | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _
                          | Typed_constant _ | Bound _ | Choice _ -> rest in
                        count total rest in
                  count 0 [root] in
                let cons = expand bound body scope cons in
                let outer = !current in
                let elements = Fun.protect ~finally:(fun () -> current := outer) (fun () ->
                    let rec collect index used elements =
                      if index >= String.length text then elements else (
                        decoder.poll ();
                        let decoded = String.get_utf_8_uchar text index in
                        current := (slot, Uchar.utf_decode_uchar decoded) :: outer;
                        let head = expand bound body scope element in
                        (* Two applications and at least one node for cons. *)
                        let used = used + 3 in
                        if used > decoder.expansion_limit then oversized ();
                        let used = used + element_size (decoder.expansion_limit - used) head in
                        collect (index + Uchar.utf_decode_length decoded) used (head :: elements)) in
                    collect 0 0 []) in
                List.fold_left (fun tail head -> make (Application (make (Application (cons, head)), tail)))
                  (expand bound body scope nil) elements
            | Abstraction (slot, inner) ->
                let variable = match bound with
                  | Some (name, variable) when name = slot -> variable
                  | _ ->
                      match child_at Mixfix.binder_slot arguments slot with
                      | Some _ ->
                          (match reading slot with
                           | One_bound bound -> share bound
                           | Elements _ | Bounds _ | Value _ -> malformed ())
                      | None -> Simple {name = template_variable slot; annotation = None; range; shared = false} in
                bind range slot variable inner (fun names -> expand bound body (names @ scope) inner) in
          let literals = List.filter_map literal_range arguments in
          let notated term = make (Notated (id, literals, term)) in
          notated @@ (match declaration.expansion, Mixfix.iteration declaration with
           | Equations _, _ ->
               let values = List.filter_map (fun (item, _) -> match item with
                   | Mixfix.Argument (slot, _) -> Some (Syntax (parameter slot))
                   | Category (slot, _) ->
                       (match reading slot with
                        | Value value -> Some value
                        | Elements _ | One_bound _ | Bounds _ -> malformed ())
                   | Literal _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ -> None) arguments in
               translate decoder range operator declaration values
           | (Production _ | Cases _ | Pattern _), _ -> malformed ()
           | Term {template; _}, None -> expand None None [] template
           | Term {template; _}, Some (slot, final) ->
               let variables = match reading slot with
                 | Bounds bounds -> List.map share bounds
                 | Elements _ | One_bound _ | Value _ -> malformed () in
               let innermost = parameter final in
               List.fold_right (fun variable inner -> expand (Some (slot, variable)) (Some (final, inner)) [] template)
                 variables innermost
           | Type _, _ -> malformed ())) assignments
  | Form.Section {declaration; _}, _, _ :: _ :: _ :: _ ->
      let rec expand = function
        | Mixfix.Constant name -> make (Constant name)
        | Captured value -> make (Captured value)
        | Application (f, x) -> make (Application (expand f, expand x))
        | Parameter _ | Abstraction _ | Local _ | Fold _ | Binary _ | Scalar _ | Characters _ | Call _ -> malformed () in
      (match Mixfix.operator declaration with Some operator -> [expand operator] | None -> malformed ())
  | Form.Placeholder_section, _, [_; body; _] ->
      let variable = {name = section_variable; annotation = None; range; shared = false} in
      [make (Abstraction ([variable], regroup range (term decoder body)))]
  | Form.Fixed, ("pattern_plain" | "pattern_base"), [tree] -> [term decoder tree]
  | Form.Fixed, ("pattern_as" | "pattern_as_only"), [p; _; v] ->
      let* bound = binder decoder v in
      (match bound with
       | Simple b -> [make (Pattern_as (term decoder p, b))]
       | Destructured _ -> malformed ())
  | Form.Fixed, "pattern_when", [p; _; g] -> [make (Pattern_when (term decoder p, term decoder g))]
  | Form.Fixed, "pattern_as_group", [_; p; _] -> [regroup range (term decoder p)]
  | Form.Fixed, "pattern_when_group", [_; p; _; g; _] -> [make (Pattern_when (term decoder p, term decoder g))]
  | Form.Fixed, "pattern_or", [_; p; _; alternatives; _] ->
      let* alternatives = pattern_choices decoder alternatives in
      [make (Pattern_or (term decoder p, alternatives))]
  | Form.Fixed, "term_name", [path] -> let* ident = name path in [make (Name ident)]
  | Form.Fixed, "raw_constant", [_; path] -> let* ident = name path in [make (Raw_constant ident)]
  | Form.Fixed, "abbreviation", [_; name] -> [make (Abbreviation (name_token name))]
  | Form.Fixed, "ellipsis", _ -> [make (Abbreviation "...")]
  | Form.Fixed, "application", [left; right] -> [make (Application (term decoder left, term decoder right))]
  | Form.Fixed, ("backtick" | "open_backtick" | "section_left_backtick" | "section_right_backtick"),
    [left; _; operator; closing; right] ->
      let* ident = name operator in
      let head = {node = Name ident; range = range_of operator} in
      let partial = Source.range range.source range.start (range_of closing).stop in
      [make (Application ({node = Application (head, term decoder left); range = partial}, term decoder right))]
  | Form.Fixed, ("backtick_section" | "declared_backtick_section"), children ->
      let enclosed = match children with
        | [_; _; operator; _; _] -> List.map Ident.to_string (name operator)
        | [_; operator; _] -> Option.to_list (Option.bind (token_value Lexer.symbol_text operator) Lexer.backticked)
        | _ -> malformed () in
      let function_ = match enclosed with first :: _ -> first | [] -> malformed () in
      raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_section ~phase:Diagnostic.Parsing range
        (Printf.sprintf "an operator in backticks has no section: the function is written %s alone"
           (Syntax_error.quoted function_))))
  | Form.Fixed, "group", [opening; body; closing] ->
      decoder.grouped ~opening:(range_of opening) ~closing:(range_of closing);
      [regroup range (term decoder body)]
  | Form.Fixed, "ascription", [_; body; _; ty; _] ->
      let* ty = typ decoder ty in
      [make (Ascription (term decoder body, ty))]
  | Form.Fixed, "variable", [_; _; text; _; ty; _] ->
      let* ty = typ decoder ty in
      [make (Variable (string text, ty))]
  | Form.Fixed, "constant", [_; _; text; _; ty; _] ->
      let* ty = typ decoder ty in
      [make (Typed_constant (string text, ty))]
  | Form.Fixed, "explicit_abstraction", [_; _; variable; _; body; _] ->
      (* What an abstraction binds is read one way. *)
      let* variable = pattern_readings (term decoder variable) in
      [make (Explicit_abstraction (variable, term decoder body))]
  | Form.Fixed, "case", [_; scrutinee; _; arms] ->
      let* arms = case_arms decoder arms in
      [make (Case (term decoder scrutinee, arms))]
  | Form.Fixed, "abstraction", [_; variables; _; body] ->
      let* bounds = binders decoder variables in
      [List.fold_right (abstract range) bounds (term decoder body)]
  | Form.Fixed, _, [body] -> [term decoder body]
  | (Form.Fixed | Form.Section _ | Form.Placeholder_section | Form.Sequence _ | Form.Pattern _ | Form.Production _ | Form.Type_notation _), _, _ -> malformed ()

and pattern_choices decoder node = node |> readings (fun range derivation ->
    match derivation.Earley.production.name, derivation.children with
    | "one_choice", [alternative] -> [term decoder alternative]
    | "more_choices", [alternative; _; rest] ->
        let* rest = pattern_choices decoder rest in
        [{node = Pattern_or (term decoder alternative, rest); range}]
    | _ -> malformed ())

(** The arms of a case analysis, each pattern read one way. *)
and case_arms decoder node = node |> readings (fun _ derivation ->
    let arm node = node |> readings (fun _ derivation -> match derivation.Earley.production.name, derivation.children with
        | "case_arm", [pattern; _; body] ->
            let* pattern = pattern_readings (term decoder pattern) in
            [pattern, term decoder body]
        | _ -> malformed ()) in
    match derivation.production.name, derivation.children with
    | "one_arm", [first] -> List.map (fun arm -> [arm]) (arm first)
    | "more_arms", [first; _; rest] ->
        let* first = arm first in
        let* rest = case_arms decoder rest in
        [first :: rest]
    | _ -> malformed ())

and terms decoder node = node |> readings (fun _ derivation ->
    match derivation.Earley.production.label, derivation.children with
    | Form.Sequence Empty, [] -> [[]]
    | Form.Sequence Many, [body] -> terms decoder body
    | Form.Sequence One, [body] -> [[term decoder body]]
    | Form.Sequence Cons, [first; _; rest] ->
        let* rest = terms decoder rest in
        [term decoder first :: rest]
    | (Form.Fixed | Form.Notation _ | Form.Section _ | Form.Placeholder_section | Form.Sequence (Empty | Many | One | Cons) | Form.Pattern _
      | Form.Production _ | Form.Type_notation _), _ -> malformed ())

(** Syntax a category slot reads: a production with the values of its
    argument and category slots, in order. *)
and node decoder packed = packed |> readings (fun _ derivation ->
    let {Form.id; declaration} = match derivation.Earley.production.label with
      | Form.Production production -> production
      | Form.Fixed | Form.Notation _ | Form.Section _ | Form.Placeholder_section | Form.Sequence _ | Form.Pattern _ | Form.Type_notation _ -> malformed () in
    decoder.poll ();
    let* values = combinations (List.filter_map (fun (item, child) -> match item with
        | Mixfix.Argument (slot, _) -> Some (slot, [Syntax (term decoder child)])
        | Category (slot, _) -> Some (slot, node decoder child)
        | Literal _ | Sequence _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ -> None)
        (List.combine declaration.pattern derivation.children)) in
    [Node (id, List.map snd values)])

(** A translated notation means the body of its first equation whose
    arguments match, its calls translated in turn. Every call is on syntax
    the equation took apart, so translation descends. The template's
    constants are located at [located]. *)
and translate decoder range located declaration values =
  decoder.poll ();
  let fail message = raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_translation ~phase:Diagnostic.Parsing range message)) in
  let resource message = raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing range message)) in
  if decoder.translation_depth >= max_translation_depth then
    resource (Printf.sprintf "notation translation nests more than %d calls" max_translation_depth);
  decoder.translation_depth <- decoder.translation_depth + 1;
  Fun.protect ~finally:(fun () -> decoder.translation_depth <- decoder.translation_depth - 1) (fun () ->
  let name = Ident.to_string declaration.Mixfix.name in
  let equations = match Mixfix.translation_equations declaration with
    | Some equations -> equations
    | None -> malformed () in
  let bind env argument value = match argument, value with
    | Mixfix.Variable variable, value -> Some ((variable, value) :: env)
    | Construct (production, variables), Node (actual, children)
      when production = actual && List.length variables = List.length children ->
        Some (List.combine variables children @ env)
    | Construct _, (Syntax _ | Node _) -> None in
  let rec all env = function
    | [], [] -> Some env
    | argument :: arguments, value :: values -> Option.bind (bind env argument value) (fun env -> all env (arguments, values))
    | _ -> None in
  match List.find_map (fun (equation : Mixfix.equation) ->
      Option.map (fun env -> equation, env) (all [] (equation.arguments, values))) equations with
  | None -> fail ("no equation of the notation " ^ name ^ " translates this syntax")
  | Some (equation, env) ->
      let make node = {node; range} in
      let value variable = match List.assoc_opt variable env with Some value -> value | None -> malformed () in
      let rec expand scope template =
        decoder.poll ();
        decoder.translation_work <- decoder.translation_work + 1;
        if decoder.translation_work > max_expansion then
          resource (Printf.sprintf "notation translation exceeds its work limit of %d nodes" max_expansion);
        match template with
        | Mixfix.Parameter variable -> (match value variable with
            | Syntax term -> term
            | Node _ -> fail ("the notation " ^ name ^ " uses syntax as a term"))
        | Constant constant -> {node = Constant constant; range = located}
        | Captured captured -> {node = Captured captured; range = located}
        | Application (f, x) -> make (Application (expand scope f, expand scope x))
        | Abstraction (bound, inner) ->
            let variable = {name = template_variable bound; annotation = None; range; shared = false} in
            make (Abstraction ([variable], expand ((bound, variable.name) :: scope) inner))
        | Local bound -> (match List.assoc_opt bound scope with Some bound -> make (Bound bound) | None -> malformed ())
        | Call (callee, arguments) ->
            let callee = match decoder.declarations callee with
              | Some callee -> callee
              | None -> fail ("the notation " ^ callee ^ " that " ^ name ^ " translates through is not in scope") in
            translate decoder range located callee (List.map (fun argument -> match Mixfix.parameter_name argument with
                | Some variable -> value variable
                | None -> malformed ()) arguments)
        | Fold _ | Binary _ | Scalar _ | Characters _ -> malformed () in
      expand [] equation.body)

(** How a notation's spellings are lexed, built once per notation state: the
    core's alternative spellings, the prepared symbol table, the literals
    spelt with a dot, such as [B.NE], which are read as one token rather than
    as a qualified name, the literals that begin with a combining mark,
    which claim a mark that would otherwise continue a name, the symbols
    themselves ([known]), and the spellings of the literals that continue a
    notation ([continuing]), every one but the first of its pattern, as
    [then] and [else] continue [if]. *)
type lexicon = {
  aliases : (string, string) Hashtbl.t;
  symbols : Lexer.symbols;
  dotted : (string, unit) Hashtbl.t;
  marking : string list;
  known : (string, unit) Hashtbl.t;
  continuing : (string, unit) Hashtbl.t;
}

let build_lexicon notation =
  let aliases = Hashtbl.create 4 in
  List.iter (fun (spelling, token) -> Hashtbl.replace aliases spelling token) core_spellings;
  let literals = Notation.literals notation in
  let dotted = Hashtbl.create 4 in
  List.iter (fun literal -> if String.contains literal '.' then Hashtbl.replace dotted literal ()) literals;
  let known = Hashtbl.create 256 in
  List.iter (fun symbol -> Hashtbl.replace known symbol ()) (structural @ literals);
  let continuing = Hashtbl.create 64 in
  List.iter (fun (declaration : Mixfix.t) ->
      if declaration.mode <> Mixfix.Output then
        List.iteri (fun index spellings ->
            if index > 0 then List.iter (fun spelling -> Hashtbl.replace continuing spelling ()) spellings)
          (List.filter_map Mixfix.literal_spellings declaration.pattern))
    (Notation.mixfixes notation);
  { aliases; symbols = Lexer.symbols (structural @ literals); dotted;
    marking = List.filter (fun literal -> Ident.mark literal 0 > 0) literals; known; continuing }

(** A lexicon depends only on immutable notation, and is cached apart from
    the grammar: lexing a declaration needs no grammar, and a notation's
    lexicon outlives its grammar's eviction. Domain-local and keyed by the
    notation's identity, like {!compiled_tables}. *)
let lexicons : (Notation.t, lexicon) Identity_cache.t = Identity_cache.create ~capacity:16 ~same:(==)

let lexicon notation = Identity_cache.find_or_compute lexicons notation (fun () -> build_lexicon notation)

(** What reading needs of a notation, built once per notation state: the
    grammar, the declarations by canonical name, and the lexicon. *)
type tables = {
  grammar : grammar;
  sectioned : grammar Lazy.t;  (** The grammar with the operators' placeholder sections. *)
  declarations : string -> Mixfix.t option;
  lexicon : lexicon;
  words : (string, unit) Hashtbl.t;  (** The opening words, which are names too ({!opening_words}). *)
}

(** The grammars built last, by any domain, plain and with sections. The next
    one built extends it: the notations of a library's theories overlap
    almost entirely, so that a grammar is mostly what the last one was. What
    a grammar reads does not depend on the one it extends. *)
let latest = Atomic.make None

let latest_sectioned = Atomic.make None

let () = Domain_cache.register (fun () -> Atomic.set latest None; Atomic.set latest_sectioned None)

let extending latest ~sections ~otherwise notation =
  let earlier = match Atomic.get latest with Some _ as earlier -> earlier | None -> otherwise in
  let built = grammar ~sections ~earlier notation in
  Atomic.set latest (Some built);
  built

let build notation =
  let plain = extending latest ~sections:false ~otherwise:None notation in
  { grammar = plain;
    sectioned = lazy (extending latest_sectioned ~sections:true ~otherwise:(Some plain) notation);
    declarations = Notation.find notation; lexicon = lexicon notation;
    words = Hashtbl.of_seq (Seq.map (fun word -> word, ()) (List.to_seq (opening_words (read_declarations notation)))) }

(** Tables depend only on immutable notation. Keep a small domain-local
    cache keyed by the notation's identity; no parser state or source is
    cached. Notation tables may retain checked term captures. *)
let compiled_tables : (Notation.t, tables) Identity_cache.t = Identity_cache.create ~capacity:8 ~same:(==)

let compiled notation = Identity_cache.find_or_compute compiled_tables notation (fun () -> build notation)

let token_spelling lexicon spelling = Hashtbl.find_opt lexicon.aliases spelling

let lexicon_symbols lexicon = lexicon.symbols

let marking_literals lexicon = lexicon.marking

(* Spelling texts are valid UTF-8 where a notation gives them, but these are
   asked of whatever a caller composes, so invalid text is no token. *)
let lexes_apart notation left right =
  Option.is_none (Text.invalid_offset (left ^ right)) &&
  let source = Source.make ~uri:"memory:///spacing" ~version:0 (left ^ right) in
  match Lexer.scan ~symbols:(lexicon notation).symbols (Source.whole source) with
  | [| first; second |] -> Lexer.spelled first left && Lexer.spelled second right
  | _ -> false
  | exception Lexer.Error _ -> false

let begins_apart notation left right =
  Option.is_none (Text.invalid_offset (left ^ right)) &&
  let source = Source.make ~uri:"memory:///spacing" ~version:0 (left ^ right) in
  (* Only the first token is asked about: where [right] is the beginning of
     a longer text, cut in a literal, what fails after that token does not
     bear on it. *)
  let first = ref None in
  let on_failure tokens = if Array.length tokens > 0 then first := Some tokens.(0) in
  match Lexer.scan ~symbols:(lexicon notation).symbols ~on_failure (Source.whole source) with
  | tokens -> Array.length tokens > 0 && Lexer.spelled tokens.(0) left
  | exception Lexer.Error _ -> (match !first with Some token -> Lexer.spelled token left | None -> false)

let tokens ~cancelled lexicon input =
  let tokens = Dynarray.create () in
  let split_name (token : Lexer.token) name =
    let cursor = ref token.range.start in
    String.split_on_char '.' name |> List.iteri (fun index name ->
        let first = !cursor in
        cursor := first + String.length name + 1;
        if index > 0 then
          Dynarray.add_last tokens {Lexer.kind = Symbol "."; range = Source.range input.Source.source (first - 1) first};
        Dynarray.add_last tokens {Lexer.kind = Name name; range = Source.range input.Source.source first (!cursor - 1)}) in
  (* A token is copied only where an alias or its first character changes
     its kind; every other token is the scanner's own. *)
  let word (token : Lexer.token) ~was_named name =
    let canonical = match Hashtbl.find_opt lexicon.aliases name with Some name -> name | None -> name in
    let named = match canonical.[0] with 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false in
    Dynarray.add_last tokens
      (if canonical == name && named = was_named then token
       else if named then {token with kind = Lexer.Name canonical}
       else {token with kind = Lexer.Symbol canonical}) in
  Lexer.scan ~cancelled ~symbols:lexicon.symbols input |> Array.iter (fun (token : Lexer.token) -> match token.kind with
      | Name name when String.contains name '.' && not (Hashtbl.mem lexicon.dotted name) -> split_name token name
      | Name name -> word token ~was_named:true name
      | Symbol name -> word token ~was_named:false name
      | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ ->
          Dynarray.add_last tokens token);
  Dynarray.to_array tokens

(* The tokens a symbol token splits into when the longest match read it
   where the lexicon also spells its text as a shorter symbol followed by
   literals that each continue a notation, as [⁻¹[] is [⁻¹] and the [[]
   that closes an open interval: only such a split lets a notation already
   open go on. Each piece is the longest symbol at its place, as the lexer
   would read it without the whole spelling. [None] otherwise. *)
let shorter lexicon (token : Lexer.token) = match token.kind with
  | Symbol _ ->
      let text = Source.slice token.range in
      let length = String.length text in
      let boundary stop = stop = length || Char.code text.[stop] land 0xC0 <> 0x80 in
      let rec longest start stop =
        if stop <= start then None
        else if (start > 0 || stop < length) && boundary stop
                && Hashtbl.mem lexicon.known (String.sub text start (stop - start)) then Some stop
        else longest start (stop - 1) in
      let rec pieces start found =
        if start = length then Some (List.rev found)
        else Option.bind (longest start length) (fun stop -> pieces stop (String.sub text start (stop - start) :: found)) in
      (match pieces 0 [] with
       | Some (first :: (_ :: _ as rest)) when List.for_all (Hashtbl.mem lexicon.continuing) rest ->
           let offset = ref token.range.start in
           Some (Array.of_list (List.map (fun spelling ->
               let start = !offset in
               offset := start + String.length spelling;
               let canonical = Option.value ~default:spelling (Hashtbl.find_opt lexicon.aliases spelling) in
               {Lexer.kind = Lexer.Symbol canonical; range = Source.range token.range.source start !offset})
               (first :: rest)))
       | Some _ | None -> None)
  | Name _ | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

exception Oversized

(** The size of the largest term a syntax tree can be elaborated to, with
    the subtrees a notation's expansion uses several times counted at every
    use, stopping once it passes the limit: a choice is as large as its
    largest reading, which is measured once, so that the time taken is
    linear in the packed forest. What elaborating the alternatives costs is
    bounded as elaboration goes, by the same limit ({!parse_term}). *)
let bounded_size limit tree =
  let largest = Hashtbl.create 8 in
  let checked size = if size > limit then raise Oversized else size in
  let sum = List.fold_left (fun total size -> checked (total + size)) 0 in
  let rec typ (ty : typ) = checked (1 + match ty.type_node with
    | Type_variable _ | Type_sorted _ -> 0
    | Type_name (_, arguments) | Type_constructor (_, arguments) -> sum (List.map typ arguments)
    | Type_notated (_, _, inner) -> typ inner) in
  let binder (b : binder) = 1 + Option.fold ~none:0 ~some:typ b.annotation in
  (* Any form but a choice is a node; the inner match names each. *)
  let[@warning "-4"] rec term (tm : term) = match tm.node with
    | Choice {identity; readings} ->
        (match Hashtbl.find_opt largest identity with
         | Some size -> size
         | None ->
             let size = List.fold_left (fun size reading -> max size (term reading)) 0 readings in
             Hashtbl.add largest identity size;
             size)
    | node -> checked (1 + match node with
      | Choice _ | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ -> 0
      | Variable (_, ty) | Typed_constant (_, ty) -> typ ty
      | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f,x) | Pattern_when (f,x) -> sum [term f; term x]
      | Pattern_as (p,b) -> sum [term p; Option.fold ~none:0 ~some:typ b.annotation]
      | Abstraction (binders, body) -> sum (term body :: List.map binder binders)
      | Ascription (body, ty) -> sum [term body; typ ty]
      | Case (scrutinee, arms) -> sum (term scrutinee :: List.map (fun (pattern, body) -> sum [term pattern; term body]) arms)
      | Notated (_, _, inner) -> term inner) in
  ignore (match tree with Term_tree tm -> term tm | Type_tree ty -> typ ty)

(** A parse that stopped at the operator of a non-associative infix
    notation, as [≤] is, which the same operator at the same depth precedes,
    as in [a ≤ b ≤ c], failed because the chain does not associate, and says
    so rather than listing what could have followed. *)
let unassociated notation tokens (diagnostic : Diagnostic.t) =
  let operator (token : Lexer.token) = List.find_opt (fun (declaration : Mixfix.t) ->
      match declaration.pattern with
      | [first; middle; last] ->
          (match Mixfix.argument_precedence first, Mixfix.literal_spellings middle, Mixfix.argument_precedence last with
           | Some left, Some spellings, Some right ->
               left > declaration.precedence && right > declaration.precedence && List.exists (Lexer.spelled token) spellings
           | _ -> false)
      | _ -> false) (Notation.mixfixes notation) in
  let found = Array.find_index (fun (token : Lexer.token) ->
      token.range.start = diagnostic.primary.start && token.range.stop = diagnostic.primary.stop) tokens in
  match found with
  | Some index when diagnostic.code = Diagnostic.Parse_expected ->
      Option.bind (operator tokens.(index)) (fun (declaration : Mixfix.t) ->
          let same (token : Lexer.token) = match operator token with
            | Some other -> other == declaration
            | None -> false in
          (* Back from the operator to an earlier one at its depth, stopping
             at a bracket the operator is inside. *)
          let rec earlier position depth =
            if position < 0 then None
            else
              let token = tokens.(position) in
              match Lexer.spelling token with
              | ")" | "}" | "]" -> earlier (position - 1) (depth + 1)
              | "(" | "{" | "[" -> if depth = 0 then None else earlier (position - 1) (depth - 1)
              | _ when depth = 0 && same token -> Some token
              | _ -> earlier (position - 1) depth in
          Option.map (fun (first : Lexer.token) ->
              let spelling = Syntax_error.quoted (Lexer.spelling tokens.(index)) in
              {(Diagnostic.error ~code:Diagnostic.Parse_associativity ~phase:Diagnostic.Parsing diagnostic.primary
                  (spelling ^ " does not associate; add parentheses"))
               with related = [{range = first.range; message = "the chain begins with this " ^ spelling}]})
            (earlier (index - 1) 0))
  | _ -> None

(** A parse that stopped at an operator in backticks, which another
    precedes at the same depth, as in [a `f` b `g` c], failed because such
    operators do not associate, and says so. The lexer pairs backticks
    around a name, so going back, the first backtick at the depth closes
    the earlier operator and the next one opens it. *)
let unassociated_backtick tokens (diagnostic : Diagnostic.t) =
  let backtick index = Lexer.spelled tokens.(index) "`" in
  let found = Array.find_index (fun (token : Lexer.token) ->
      token.range.start = diagnostic.primary.start && token.range.stop = diagnostic.primary.stop) tokens in
  match found with
  | Some index when diagnostic.code = Diagnostic.Parse_expected && backtick index ->
      let rec closing position = if position >= Array.length tokens || backtick position then position else closing (position + 1) in
      let rec opening position = if position < 0 || backtick position then position else opening (position - 1) in
      let rec earlier position depth =
        if position < 0 then None
        else match Lexer.spelling tokens.(position) with
          | ")" | "}" | "]" -> earlier (position - 1) (depth + 1)
          | "(" | "{" | "[" -> if depth = 0 then None else earlier (position - 1) (depth - 1)
          | "`" when depth = 0 -> Some position
          | _ -> earlier (position - 1) depth in
      let close = closing (index + 1) in
      Option.bind (earlier (index - 1) 0) (fun earlier_close ->
          let earlier_open = opening (earlier_close - 1) in
          if close >= Array.length tokens || earlier_open < 0 then None
          else
            let span first last = Source.range diagnostic.primary.source tokens.(first).range.start tokens.(last).range.stop in
            Some {(Diagnostic.error ~code:Diagnostic.Parse_associativity ~phase:Diagnostic.Parsing (span index close)
                     "operators in backticks do not associate; add parentheses")
                  with related = [{range = span earlier_open earlier_close; message = "the chain begins with this operator"}]})
  | Some _ | None -> None

(** A parse that stopped at the placeholder [·], or at the bracket that
    closes a section holding nothing else, as in [(·)], failed because the
    placeholder stands for something other than an operand of an infix
    operator in a parenthesised section, as [(· ≤ n)], and says so. A second
    placeholder beside an operator, as [(· ≤ ·)], is the operator's own
    section, which is written [(≤)]. *)
let misplaced_placeholder notation tokens (diagnostic : Diagnostic.t) =
  let at (token : Lexer.token) = token.range.start = diagnostic.primary.start && token.range.stop = diagnostic.primary.stop in
  let placeholder_at index = Lexer.spelled tokens.(index) placeholder in
  let found = match Array.find_index (fun token -> at token && Lexer.spelled token placeholder) tokens with
    | Some index -> Some (index, true)
    | None ->
        match Array.find_index (fun token -> at token && Lexer.spelled token ")") tokens with
        | Some index when index > 0 && placeholder_at (index - 1) -> Some (index - 1, false)
        | Some _ | None -> None in
  match found with
  | Some (index, second) when diagnostic.code = Diagnostic.Parse_expected ->
      (* The tokens of the parenthesis the placeholder is in: from the
         bracket that opens its depth to the placeholder. *)
      let rec opening position depth =
        if position < 0 then None
        else match Lexer.spelling tokens.(position) with
          | ")" -> opening (position - 1) (depth + 1)
          | "(" -> if depth = 0 then Some position else opening (position - 1) (depth - 1)
          | _ -> opening (position - 1) depth in
      let spellings = List.map Lexer.spelling in
      let operator_of operator = List.exists (fun (declaration : Mixfix.t) ->
          Option.is_some (Mixfix.infix_operands declaration)
          && List.length (Mixfix.operator_literals declaration) = List.length operator
          && List.for_all2 (fun literal token -> List.mem token literal) (Mixfix.operator_literals declaration) (spellings operator))
          (Notation.mixfixes notation) in
      let alone = if not second then None else match opening (index - 1) 0 with
        | Some start when start + 2 < index && placeholder_at (start + 1) ->
            let operator = Array.to_list (Array.sub tokens (start + 2) (index - start - 2)) in
            if operator_of operator then Some ("(" ^ String.concat " " (spellings operator) ^ ")") else None
        | Some _ | None -> None in
      let message = match alone with
        | Some section -> Printf.sprintf "a section has one placeholder %s; the operator alone is written %s"
                            (Syntax_error.quoted placeholder) section
        | None -> Printf.sprintf "the placeholder %s stands for an operand of an operator in a parenthesised section, as (%s ≤ n)"
                    placeholder placeholder in
      Some {(Diagnostic.error ~code:Diagnostic.Parse_placeholder ~phase:Diagnostic.Parsing tokens.(index).range message)
            with related = diagnostic.related}
  | Some _ | None -> None

(** A parse that stopped at a numeral written with leading zeros, which no
    numeral is, says so. *)
let leading_zeros tokens (diagnostic : Diagnostic.t) =
  Array.find_map (fun (token : Lexer.token) -> match Lexer.numeral_text token.kind with
      | Some digits when diagnostic.code = Diagnostic.Parse_expected && token.range.start = diagnostic.primary.start
                            && String.length digits > 1 && digits.[0] = '0' ->
          let significant = ref 0 in
          while !significant < String.length digits - 1 && digits.[!significant] = '0' do incr significant done;
          let value = String.sub digits !significant (String.length digits - !significant) in
          Some {(Diagnostic.error ~code:Diagnostic.Parse_numeral ~phase:Diagnostic.Parsing diagnostic.primary
                   (Printf.sprintf "a numeral has no leading zeros; write %s" (Syntax_error.quoted value)))
                with suggestions = [{title = "Write " ^ value; edits = [{range = token.range; replacement = value}]}]}
      | Some _ | None -> None) tokens

(** A parse that stopped at a Greek letter where a type variable could
    have stood, the letter being a literal of a notation in scope, as [ε]
    is of the empty resource, failed because the notation claims the
    letter, and says so: such a letter is never a type variable. *)
let claimed_letter notation tokens ({diagnostic; expected_classes} : Earley.failure) =
  Array.find_map (fun (token : Lexer.token) ->
      let spelling = Lexer.spelling token in
      if diagnostic.code <> Diagnostic.Parse_expected || token.range.start <> diagnostic.primary.start
         || not (Lexer.type_variable spelling) || not (List.mem Earley.Type_variable expected_classes) then None
      else
        List.find_map (fun (declaration : Mixfix.t) ->
            if List.exists (fun item -> Option.fold ~none:false ~some:(List.mem spelling) (Mixfix.literal_spellings item)) declaration.pattern
            then Some {(Diagnostic.error ~code:Diagnostic.Parse_claimed_letter ~phase:Diagnostic.Parsing diagnostic.primary
                          (Printf.sprintf "%s is a literal of the notation %s in scope, so it is not a type variable here; write another letter"
                             (Syntax_error.quoted spelling) (Syntax_error.quoted (Ident.to_string declaration.name))))
                       with related = diagnostic.related}
            else None) (Notation.mixfixes notation)) tokens

(** A parse that stopped at a Greek letter where an identifier was expected,
    as in [λχ. f χ], wanted a term variable there, and says that such a
    letter is always a type variable. *)
let greek_term_variable tokens ({diagnostic; expected_classes} : Earley.failure) =
  Array.find_map (fun (token : Lexer.token) ->
      match Lexer.type_variable_text token.kind with
      | Some _
        when diagnostic.code = Diagnostic.Parse_expected && token.range.start = diagnostic.primary.start
             && List.mem Earley.Name expected_classes ->
          Some {(Diagnostic.error ~code:Diagnostic.Parse_greek_term_variable ~phase:Diagnostic.Parsing diagnostic.primary
                   Syntax_error.greek_term_variable) with related = diagnostic.related}
      | Some _ | None -> None) tokens

(** The forest of [input] read from the grammar category [start], or why
    it does not read, with the most nodes a tree read from it may expand
    to, the most derivations its packing may visit, and whether the input
    has an opening word ({!opening_words}), which may read as a name. *)
let forest ~cancelled notation start input =
  (* Lexing needs only the lexicon, cached apart from the grammar, so a
     cancelled parse stops before building a grammar it would not use. *)
  let tokens = tokens ~cancelled (lexicon notation) input in
  let tables = compiled notation in
  let tokens_for_budget = min Lexer.command_tokens (Array.length tokens) in
  (* A long equation bundle read where another declaration overloads its
     connective, as a first-order syntax's [∧] does, has two readings of
     each connective, each with the rest of the bundle as its operand, and
     the expansion bound counts that operand for both. Allow the same
     bounded amount per token for it, under the same ceiling. A literal is
     one token whose meaning grows with its text: each character of a
     string, and each digit of a numeral, expands to a bounded tree of its
     code's bits. So each byte of a literal's text, up to
     [literal_allowance] bytes, is allowed as much as a token, and a case by
     long string literals is bounded as the chain of tests over the same
     literals is. *)
  let literal_bytes = Array.fold_left (fun total (token : Lexer.token) -> match token.kind with
      | Lexer.String text | Numeral text -> total + String.length text
      | Name _ | Type_variable _ | Symbol _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> total) 0 tokens in
  let expansion = max max_expansion (120 * min Lexer.command_tokens (Array.length tokens + min literal_allowance literal_bytes)) in
  (* The forest of a long unambiguous input has a derivation for each
     precedence level an operand passes through, some fourteen a token for
     a long [else if] chain, so its packing needs a bounded amount per
     token too, under the same ceiling. *)
  let derivations = max 100_000 (40 * tokens_for_budget) in
  (* Only input with a placeholder reads with the sections' productions. *)
  let grammar = if Array.exists (fun (token : Lexer.token) -> Lexer.spelled token placeholder) tokens
    then Lazy.force tables.sectioned else tables.grammar in
  let parse allowance tokens = Earley.parse ~allowance ~cancelled ~unlisted:explicit_forms grammar.productions ~start input tokens in
  (* A reading that fails is read again with one symbol before the failure
     split as {!shorter} splits it, the latest first, keeping the first that
     parses; one that fails later still is split further. So [2⁻¹[] closes
     an open interval when the preimage's [⁻¹[] cannot. Each retry is a
     whole parse, and there are at most eight, which share the allowance of
     one: a retry that spends the last of it refuses the input. *)
  let retries = ref 8 in
  let retrying = lazy (Parse_allowance.for_tokens (Array.length tokens)) in
  let spent = ref None in
  let rec resplit tokens (failure : Earley.failure) =
    let reached = failure.diagnostic.primary.start in
    let candidates = ref [] in
    Array.iteri (fun index (token : Lexer.token) ->
        if token.range.start <= reached then
          Option.iter (fun split -> candidates := (index, split) :: !candidates) (shorter tables.lexicon token)) tokens;
    List.find_map (fun (index, split) ->
        if !retries <= 0 then None else (
          decr retries;
          let tokens = Array.concat [Array.sub tokens 0 index; split;
                                     Array.sub tokens (index + 1) (Array.length tokens - index - 1)] in
          match parse (Lazy.force retrying) tokens with
          | Ok forest -> Some forest
          | Error later when later.diagnostic.exhausted -> retries := 0; spent := Some later.diagnostic; None
          | Error later when later.diagnostic.primary.start > reached -> resplit tokens later
          | Error _ -> None)) !candidates in
  let worded = Hashtbl.length tables.words > 0 && Array.exists (fun (token : Lexer.token) -> match token.kind with
      | Lexer.Name name -> Hashtbl.mem tables.words name
      | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> false)
      tokens in
  match parse (Parse_allowance.for_tokens (Array.length tokens)) tokens with
  | Ok forest -> Ok (tables, forest, expansion, derivations, worded)
  | Error {diagnostic; _} when diagnostic.exhausted -> Error diagnostic
  | Error failure ->
      match resplit tokens failure, !spent with
      | Some forest, _ -> Ok (tables, forest, expansion, derivations, worded)
      | None, Some exhausted -> Error exhausted
      | None, None ->
          let diagnostic = failure.diagnostic in
          Error (match unassociated notation tokens diagnostic with
              | Some explained -> explained
              | None ->
                  match unassociated_backtick tokens diagnostic with
                  | Some explained -> explained
                  | None ->
                  match misplaced_placeholder notation tokens diagnostic with
                  | Some explained -> explained
                  | None ->
                  match claimed_letter notation tokens failure with
                  | Some explained -> explained
                  | None ->
                      match greek_term_variable tokens failure with
                      | Some explained -> explained
                      | None -> Option.value ~default:diagnostic (leading_zeros tokens diagnostic))

(** How many opening words ({!opening_words}) a derivation reads as names. *)
let reads_word_name (production : Form.t Earley.production) = if String.equal production.name word_name then 1 else 0

(** The forest with only the derivations of each node that read the fewest
    opening words as names: where a word reads both as the notation it
    opens and as a name, as [max (a)] would beside a notation
    [max(a)], the notation's reading is taken, deterministically, and a
    reader means the name by writing it in parentheses, [(max) (a)], or
    qualified. Every node keeps a derivation, and sharing is kept. *)
let fewest_word_names root =
  let costs = Hashtbl.create 64 and kept = Hashtbl.create 64 in
  let rec cost = function
    | Earley.Lexeme _ -> 0
    | Packed {identity; derivations; _} ->
        (match Hashtbl.find_opt costs identity with
         | Some cost -> cost
         | None ->
             let least = List.fold_left (fun least derivation -> min least (derivation_cost derivation)) max_int derivations in
             Hashtbl.add costs identity least;
             least)
  and derivation_cost (derivation : Form.t Earley.derivation) =
    List.fold_left (fun total child -> total + cost child) (reads_word_name derivation.production) derivation.children in
  let rec prune node = match node with
    | Earley.Lexeme _ -> node
    | Packed {identity; range; derivations} ->
        match Hashtbl.find_opt kept identity with
        | Some pruned -> pruned
        | None ->
            let least = cost node in
            let derivations = List.filter_map (fun (derivation : Form.t Earley.derivation) ->
                if derivation_cost derivation = least then Some {derivation with children = List.map prune derivation.children}
                else None) derivations in
            let pruned = Earley.Packed {identity; range; derivations} in
            Hashtbl.add kept identity pruned;
            pruned in
  prune root

(** The trees that read the fewest opening words as names, as
    {!fewest_word_names} keeps their derivations. *)
let fewest_word_name_trees trees =
  let rec count = function
    | Earley.Leaf _ -> 0
    | Branch {production; children; _} ->
        List.fold_left (fun total child -> total + count child) (reads_word_name production) children in
  let counted = List.map (fun tree -> count tree, tree) trees in
  let least = List.fold_left (fun least (count, _) -> min least count) max_int counted in
  List.filter_map (fun (count, tree) -> if count = least then Some tree else None) counted

let decoder ?(grouped = fun ~opening:_ ~closing:_ -> ()) tables cancelled expansion_limit = {
  declarations = tables.declarations; translation_work = 0; translation_depth = 0; terms = Hashtbl.create 64;
  expansion_limit; grouped;
  poll = (fun () -> if cancelled () then raise Control_exception.Cancelled; Work_budget.step ());
}

let bounded limit range tree =
  try bounded_size limit tree with Oversized ->
    raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Parsing range
      (Printf.sprintf "notation expansion exceeds its size limit of %d nodes" limit)))

let parse_term ?(cancelled = fun () -> false) ?grouped notation input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  try
    match forest ~cancelled notation "term" input with
    | Error diagnostic -> Error diagnostic
    | Ok (tables, forest, expansion, derivations, worded) ->
        match Earley.derivations ~max_work:derivations forest with
        | Error diagnostic -> Error diagnostic
        | Ok root ->
            let root = if worded then fewest_word_names root else root in
            let term = term (decoder ?grouped tables cancelled expansion) root in
            bounded expansion term.range (Term_tree term);
            Ok (term, expansion)
  with Lexer.Error diagnostic | Diagnostic.Rejected diagnostic -> Error diagnostic

(** A tree as a forest of its own, each node with its one derivation. *)
let packed tree =
  let count = ref 0 in
  let rec pack = function
    | Earley.Leaf token -> Earley.Lexeme token
    | Branch {production; range; children} ->
        incr count;
        Earley.Packed {identity = !count; range; derivations = [{production; children = List.map pack children}]} in
  pack tree

let parse ?(cancelled = fun () -> false) ?grouped notation category input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  try
    let start = match category with Term -> "term" | Match_pattern -> "match_pattern" | Type -> "type" | Type_atom -> "type_atom" in
    match forest ~cancelled notation start input with
    | Error diagnostic -> Error diagnostic
    | Ok (tables, forest, expansion, _, worded) ->
        match Earley.trees ~max_depth:4096 forest with
        | Error diagnostic -> Error diagnostic
        | Ok trees ->
            let trees = if worded then fewest_word_name_trees trees else trees in
            (* A tree has one derivation at every node, so it decodes to one
               reading, without choices. *)
            let decode tree =
              let decoder = decoder ?grouped tables cancelled expansion and root = packed tree in
              let decoded = match category, root with
                | (Term | Match_pattern), _ -> Term_tree (term decoder root)
                | (Type | Type_atom), _ -> (match typ decoder root with
                    | [ty] -> Type_tree ty
                    | _ -> malformed ()) in
              (match root with
               | Earley.Packed {range; _} -> bounded expansion range decoded
               | Lexeme token -> bounded expansion token.range decoded);
              decoded in
            Ok (surviving decode trees)
  with Lexer.Error diagnostic | Diagnostic.Rejected diagnostic -> Error diagnostic
