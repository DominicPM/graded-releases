[@@@warning "+4"]

(** Redundant grouping parentheses; see the interface. *)

type redundant = { opening : Source.range; closing : Source.range; removal : Diagnostic.edit list }

type reader = Packed | Trees of Math_syntax.category

(* The syntax a reading reads at exactly the offsets given, within it: a
   group's, whose range its parentheses extend. *)
let at start stop reading =
  let open Math_syntax in
  let covers (range : Source.range) = range.start <= start && stop <= range.stop in
  let rec typ (ty : typ) =
    if ty.range.start = start && ty.range.stop = stop then Some (Type_tree ty)
    else if not (covers ty.range) then None
    else match ty.type_node with
      | Type_variable _ | Type_sorted _ -> None
      | Type_name (_, arguments) | Type_constructor (_, arguments) -> List.find_map typ arguments
      | Type_notated (_, _, inner) -> typ inner in
  let annotated (binder : binder) = Option.bind binder.annotation typ in
  let rec term (tm : term) =
    if tm.range.start = start && tm.range.stop = stop then Some (Term_tree tm)
    else if not (covers tm.range) then None
    else match tm.node with
      | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ -> None
      | Variable (_, ty) | Typed_constant (_, ty) -> typ ty
      | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) ->
          (match term f with Some _ as found -> found | None -> term x)
      | Abstraction (binders, body) ->
          (match List.find_map annotated binders with Some _ as found -> found | None -> term body)
      | Ascription (body, ty) -> (match term body with Some _ as found -> found | None -> typ ty)
      | Pattern_as (pattern, bound) -> (match term pattern with Some _ as found -> found | None -> annotated bound)
      | Case (scrutinee, arms) ->
          List.find_map term (scrutinee :: List.concat_map (fun (pattern, body) -> [pattern; body]) arms)
      | Notated (_, _, inner) -> term inner
      | Choice {readings; _} -> List.find_map term readings in
  match reading with Term_tree tm -> term tm | Type_tree ty -> typ ty

(* Whether a notation binds as far right as it can, as a quantifier does:
   opening with a literal and ending at a slot read at 0. *)
let reaches (declaration : Mixfix.t) =
  let opens = match declaration.pattern with first :: _ -> Mixfix.is_literal first | [] -> false in
  let last = match List.rev declaration.pattern with last :: _ -> Mixfix.argument_precedence last = Some 0 | [] -> false in
  opens && last && declaration.precedence < Mixfix.application_precedence

(* The syntax directly within a term. *)
let children (tm : Math_syntax.term) = match tm.node with
  | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ | Variable _ | Typed_constant _ -> []
  | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) -> [f; x]
  | Abstraction (_, body) | Ascription (body, _) | Pattern_as (body, _) | Notated (_, _, body) -> [body]
  | Case (scrutinee, arms) -> scrutinee :: List.concat_map (fun (pattern, body) -> [pattern; body]) arms
  | Choice {readings; _} -> readings

(* The syntax a group holds as a reader of what is around it sees it: the
   notation it is read through, if any; how tightly it binds; whether it is
   an infix expression, written from an operand on its left to another
   after it, as [a + b] and [S ⊨ {P} c {Q}] are;
   whether it is a binder, a λ or a notation that reaches as far right as
   it can; and its family, the namespace
   its notation's declaration is named in, the theory or bundle whose author
   set its precedence against that of its siblings. An application binds
   as applications do; an operator in backticks is a relation of no
   family, applying its name to the operands on either side of it. *)
type shape = {
  declaration : string option;
  precedence : int;
  infix : bool;
  binder : bool;
  family : string list option;
}

let family (declaration : Mixfix.t) = match List.rev (Ident.components declaration.name) with
  | _ :: parents -> List.rev parents
  | [] -> []

(* The shapes of a term, one for each reading of a choice. *)
let shapes declared (tm : Math_syntax.term) =
  let shape (tm : Math_syntax.term) = match tm.node with
    | Notated (id, _, _) ->
        Option.map (fun (declaration : Mixfix.t) ->
            {declaration = Some id; precedence = declaration.precedence;
             infix = (match declaration.pattern with
                 | first :: rest -> Mixfix.is_argument first && List.exists Mixfix.is_argument rest
                 | [] -> false);
             binder = reaches declaration;
             family = Some (family declaration)})
          (declared id)
    | Abstraction _ ->
        Some {declaration = None; precedence = 0; infix = false; binder = true; family = None}
    | Application ({node = Application (operator, left); _}, right)
      when left.range.stop <= operator.range.start && operator.range.stop <= right.range.start ->
        Some {declaration = None; precedence = Math_syntax.backtick_precedence; infix = true; binder = false;
              family = None}
    | Application _ ->
        Some {declaration = None; precedence = Mixfix.application_precedence; infix = false; binder = false;
              family = None}
    | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _
    | Explicit_abstraction _ | Ascription _ | Bound _ | Pattern_or _ | Pattern_as _ | Pattern_when _ | Case _
    | Choice _ -> None in
  match tm.node with
  | Choice {readings; _} -> List.filter_map shape readings
  | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _
  | Application _ | Abstraction _ | Explicit_abstraction _ | Ascription _ | Bound _ | Pattern_or _ | Pattern_as _
  | Pattern_when _ | Case _ | Notated _ -> Option.to_list (shape tm)

(* Whether a notation opens a bracket straight after its operand on the
   left, as an update [f(x := y)], a subscript [a[i]] or a substitution
   [t[x := u]] does: a suffix, which a reader cannot tell from an argument
   of an application written before it, whether that application is its
   operand, as in [(f P)(x)], or it is that application's argument, as in
   [map ((g x)(i := a)) xs]. *)
let suffixed (declaration : Mixfix.t) = match[@warning "-4"] declaration.pattern with
  | Mixfix.Argument _ :: Literal (spelling :: _) :: _ ->
      (match Keywords.bracket ~squares:true [] spelling with Keywords.Opens _ -> true | Closes | Plain -> false)
  | _ -> false

(* Whether a reader needs the parentheses around syntax of the shape
   [inner] written as the operand of the notation [outer] at its left or
   right edge, though the grammar reads it the same without them. A reader
   knows the relative precedence of the notation of one family at
   different precedences; that a relation binds more loosely than
   operations and more tightly than connectives; that a binder reaches as
   far right as it can after a connective, as a quantifier does; and that
   an operator repeated at one precedence groups as it associates. A
   reader does not know how a relation reads as the operand of another
   relation, an infix expression or an application as a prefix operator's
   operand, the second of which reads as the operator applied to the
   function alone, as ↑f x may, where a binder written as the right
   operand of a relation or operation ends, as in
   (Σi ∈ s. f i) = (Σi ∈ s. g i), that an application before a bracket the
   notation opens ({!suffixed}), as the polynomial of (f P)(x), is not the
   bracket's neighbour alone, or how different operators at one
   precedence, of one family or of different families, or operators of
   different families at one rank, read together, as in (x mod p) ⋅ y. *)
let illegible (outer : Mixfix.t) ~left inner =
  let rank precedence = compare precedence Mixfix.relation_precedence in
  let infix = Option.is_some (Mixfix.infix_operands outer) and prefix = Option.is_some (Mixfix.prefix_operand outer) in
  let application = inner.declaration = None && inner.precedence = Mixfix.application_precedence in
  (outer.precedence = Mixfix.relation_precedence && inner.precedence = Mixfix.relation_precedence)
  || (not left && prefix && (inner.infix || application))
  || (not left && (infix || prefix) && rank outer.precedence >= 0 && inner.binder)
  || (left && suffixed outer && application)
  || (infix && inner.infix
      && inner.declaration <> Some (Ident.to_string outer.name)
      && rank inner.precedence = rank outer.precedence
      && not (inner.family = Some (family outer) && inner.precedence > outer.precedence))

(* The tokens of an input and the groups its reading found, indexed once
   by the offsets the passes below ask about at every turn, so that none of
   them scans the tokens or the groups for each group or notation it
   considers. Parentheses are matched, so groups nest or lie apart. *)
type frame = {
  tokens : Lexer.token array;
  groups : (Source.range * Source.range) list;
  index : (int, int) Hashtbl.t;  (* Where a token starts, to its position among the tokens. *)
  opened : (int, Source.range * Source.range) Hashtbl.t;  (* Where a group's opening parenthesis starts. *)
  closed : (int, Source.range * Source.range) Hashtbl.t;  (* Where a group's closing parenthesis stops. *)
  closings : (int, unit) Hashtbl.t;  (* Where a group's closing parenthesis starts. *)
  enclosing : (int * int, Source.range * Source.range) Hashtbl.t;
  (* The innermost group around a group, by where the group's text starts and stops. *)
}

(* The frame of [tokens] and of [groups], which are sorted outermost first. *)
let frame tokens groups =
  let index = Hashtbl.create (Array.length tokens) in
  Array.iteri (fun position (token : Lexer.token) ->
      if not (Hashtbl.mem index token.range.start) then Hashtbl.add index token.range.start position) tokens;
  let opened = Hashtbl.create 16 and closed = Hashtbl.create 16 and closings = Hashtbl.create 16 in
  let enclosing = Hashtbl.create 16 in
  (* The groups still open where the group in hand starts, innermost first. *)
  let around = ref [] in
  List.iter (fun (((opening : Source.range), (closing : Source.range)) as group) ->
      Hashtbl.add opened opening.start group;
      Hashtbl.add closed closing.stop group;
      Hashtbl.replace closings closing.start ();
      let rec nearest = function
        | ((outer : Source.range), (outer_closing : Source.range)) :: rest
          when not (outer.start < opening.start && closing.stop < outer_closing.stop) -> nearest rest
        | open_groups -> open_groups in
      around := nearest !around;
      (match !around with
       | outer :: _ -> Hashtbl.replace enclosing (opening.start, closing.stop) outer
       | [] -> ());
      around := group :: !around) groups;
  {tokens; groups; index; opened; closed; closings; enclosing}

(* The position of the first token that starts at or after the offset. *)
let first_from frame offset =
  let rec search low high =
    if low >= high then low
    else
      let middle = (low + high) / 2 in
      if frame.tokens.(middle).Lexer.range.start < offset then search (middle + 1) high else search low middle in
  search 0 (Array.length frame.tokens)

(* The groups a reading certainly needs, by the offsets of their text, each
   of which would read otherwise without its parentheses, so that none is
   read again: an application, abstraction or notation looser than an atom
   written as the argument of an application in the source, which takes an
   atom there, and a suffixed notation ({!suffixed}) written there, which a
   reader would take to suffix the application; a type constructor's
   argument that is itself applied; and the operand at either edge of a
   notation that its slot there cannot read bare, a notation or application
   looser than the slot's precedence, or a binder on the left, which would
   reach over the rest. An application a notation's expansion makes is headed by the constant its template names,
   or lies at the notation's text, and is not one written in the source,
   which lies between its function and its argument, within any
   parentheses around it. With them are the operands at a term notation's
   edges that a reader needs ({!illegible}). A group taken for needed is
   only left unread, so a mistake here loses a hint and never makes one. *)
let needed notation frame readings =
  let found = Hashtbl.create 16 in
  let note (range : Source.range) = Hashtbl.replace found (range.start, range.stop) () in
  let declared = Notation.find notation in
  (* How tightly a notation binds, and whether it is a binder. *)
  let notation id = Option.map (fun (declaration : Mixfix.t) -> declaration.precedence, reaches declaration)
      (declared id) in
  (* How tightly a group's syntax binds, and whether it is a binder. *)
  let binding = function
    | Math_syntax.Term_tree tm ->
        (match tm.node with
         | Notated (id, _, _) -> notation id
         | Application _ -> Some (Mixfix.application_precedence, false)
         | Abstraction _ -> Some (0, true)
         | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _
         | Explicit_abstraction _ | Ascription _ | Bound _ | Pattern_or _ | Pattern_as _ | Pattern_when _ | Case _
         | Choice _ -> None)
    | Type_tree ty ->
        (match ty.type_node with
         | Type_notated (id, _, _) -> notation id
         | Type_name (_, _ :: _) | Type_constructor (_, _ :: _) -> Some (Mixfix.application_precedence, false)
         | Type_name (_, []) | Type_constructor (_, []) | Type_variable _ | Type_sorted _ -> None) in
  (* Whether a term is, in some reading, written with a suffixed notation. *)
  let suffix tm = List.exists (fun shape ->
      match Option.bind shape.declaration declared with
      | Some declaration -> suffixed declaration
      | None -> false) (shapes declared tm) in
  (* Whether a reader needs a group's parentheses at an edge of a term
     notation; type syntax, whose few operators have their conventional
     precedence, is left to the grammar. *)
  let legible declaration ~left = function
    | Math_syntax.Term_tree tm -> not (List.exists (illegible declaration ~left) (shapes declared tm))
    | Type_tree _ -> true in
  (* The extent of syntax within the parentheses written around it, which
     its range takes in, as that of [lowb (inside v)] does in
     [f (lowb (inside v))]: its operands' edges lie there. *)
  let rec unparenthesised (range : Source.range) =
    let text = Source.text range.source in
    let blank = function ' ' | '\n' | '\t' | '\r' -> true | _ -> false in
    match List.find_opt (fun ((_ : Source.range), (closing : Source.range)) -> closing.stop = range.stop)
            (Hashtbl.find_all frame.opened range.start) with
    | Some ((opening : Source.range), (closing : Source.range)) ->
        let rec forward i = if i < closing.start && blank text.[i] then forward (i + 1) else i in
        let rec backward i = if i > opening.stop && blank text.[i - 1] then backward (i - 1) else i in
        unparenthesised (Source.range range.source (forward opening.stop) (backward closing.start))
    | None -> range in
  (* The groups at the edges of a notation's syntax that the slots there
     cannot read bare, or that a reader needs. *)
  let operands id (reading : Math_syntax.tree) (range : Source.range) =
    let range = unparenthesised range in
    Option.iter (fun (declaration : Mixfix.t) ->
        let operand ~left item =
          Option.iter (fun slot ->
              let edges = if left then Hashtbl.find_all frame.opened range.start else Hashtbl.find_all frame.closed range.stop in
              List.iter (fun ((opening : Source.range), (closing : Source.range)) ->
                  let edge = if left then closing.stop < range.stop else opening.start > range.start in
                  if edge then
                    Option.iter (fun group ->
                        let unreadable = match binding group with
                          | Some (precedence, binds) -> if binds then left else precedence < slot
                          | None -> false in
                        if unreadable || not (legible declaration ~left group) then
                          note (Source.range range.source opening.start closing.stop)) (at opening.start closing.stop reading)) edges)
            (Mixfix.argument_precedence item) in
        match declaration.pattern, List.rev declaration.pattern with
        | first :: _, last :: _ -> operand ~left:true first; operand ~left:false last
        | [], _ | _, [] -> ()) (declared id) in
  let rec typ (ty : Math_syntax.typ) = match ty.type_node with
    | Type_variable _ | Type_sorted _ -> ()
    | Type_name (_, arguments) | Type_constructor (_, arguments) ->
        List.iter (fun (argument : Math_syntax.typ) -> (match argument.type_node with
            | Type_name (_, _ :: _) | Type_constructor (_, _ :: _) -> note argument.range
            | Type_name (_, []) | Type_constructor (_, []) | Type_variable _ | Type_sorted _ | Type_notated _ -> ());
            typ argument) arguments
    | Type_notated (id, _, inner) -> operands id (Type_tree ty) ty.range; typ inner in
  let binder (binder : Math_syntax.binder) = Option.iter typ binder.annotation in
  let rec term (tm : Math_syntax.term) = match tm.node with
    | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ -> ()
    | Variable (_, ty) | Typed_constant (_, ty) -> typ ty
    | Application (f, x) ->
        let rec written (head : Math_syntax.term) = match head.node with
          | Application (g, _) -> written g
          | Constant _ | Captured _ -> false
          | Name _ | Abbreviation _ | Raw_constant _ | Variable _ | Typed_constant _ | Explicit_abstraction _
          | Abstraction _ | Ascription _ | Bound _ | Pattern_or _ | Pattern_as _ | Pattern_when _ | Case _
          | Notated _ | Choice _ -> true in
        if f.range.stop <= x.range.start && tm.range.start <= f.range.start && x.range.stop <= tm.range.stop && written f then
          (match binding (Term_tree x) with
           | Some (precedence, _) when precedence < Mixfix.atom_precedence -> note x.range
           | Some _ | None -> if suffix x then note x.range);
        term f; term x
    | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) -> term f; term x
    | Abstraction (binders, body) -> List.iter binder binders; term body
    | Ascription (body, ty) -> term body; typ ty
    | Pattern_as (pattern, bound) -> term pattern; binder bound
    | Case (scrutinee, arms) -> term scrutinee; List.iter (fun (pattern, body) -> term pattern; term body) arms
    | Notated (id, _, inner) -> operands id (Term_tree tm) tm.range; term inner
    | Choice {readings; _} -> List.iter term readings in
  List.iter (function Math_syntax.Term_tree tm -> term tm | Type_tree ty -> typ ty) readings;
  found

(* The groups around a binder, a λ or a notation that reaches as far right
   as it can, that a reader needs to see where its body ends, though the
   grammar ends it there without them: those that text follows within the
   input, other than the parenthesis closing a group around it or the
   literal closing the notation whose slot the group fills alone, as the
   [}] of [{x ∈ s | (∀y. P y)}] does. Without them, an ascription, a
   further operand or a closing bracket after the body would read as part
   of it. The binder's own body is decided by the notation around the
   group ({!illegible}). *)
let bodies notation frame readings =
  let tokens = frame.tokens in
  let declared = Notation.find notation in
  let binder (tm : Math_syntax.term) = List.exists (fun shape -> shape.binder) (shapes declared tm) in
  let index_of (paren : Source.range) = Hashtbl.find_opt frame.index paren.start in
  (* Whether a notation's literals stand on either side of the group, the
     one after it closing the notation. *)
  let rec fills (before : Source.range) (after : Source.range) (tm : Math_syntax.term) =
    (match tm.node with
     | Notated (_, literals, _) ->
         tm.range.stop = after.stop
         && List.exists (fun (literal : Source.range) -> literal.stop = before.stop) literals
         && List.exists (fun (literal : Source.range) -> literal.start = after.start) literals
     | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Bound _ | Variable _ | Typed_constant _
     | Application _ | Explicit_abstraction _ | Pattern_or _ | Pattern_when _ | Abstraction _ | Ascription _
     | Pattern_as _ | Case _ | Choice _ -> false)
    || List.exists (fills before after) (children tm) in
  let terms = List.filter_map (function Math_syntax.Term_tree tm -> Some tm | Type_tree _ -> None) readings in
  (* Pairs doubled around a group count as one with it, since their hints
     may all be applied. *)
  let rec widest first last =
    if first > 0 && last + 1 < Array.length tokens
       && List.exists (fun ((_ : Source.range), (outer_closing : Source.range)) ->
           outer_closing.start = tokens.(last + 1).range.start) (Hashtbl.find_all frame.opened tokens.(first - 1).range.start)
    then widest (first - 1) (last + 1) else first, last in
  List.filter (fun ((opening : Source.range), (closing : Source.range)) ->
      match index_of opening, index_of closing with
      | Some first, Some last ->
          let first, last = widest first last in
          let holds start stop = List.exists (function Math_syntax.Term_tree tm -> binder tm | Type_tree _ -> false)
              (List.filter_map (at start stop) readings) in
          (holds opening.start closing.stop || holds tokens.(first).range.start tokens.(last).range.stop)
          && last + 1 < Array.length tokens
          && (let (after : Lexer.token) = tokens.(last + 1) in
              not (Hashtbl.mem frame.closings after.range.start)
              && not (first > 0 && List.exists (fills tokens.(first - 1).range after.range) terms))
      | (Some _ | None), (Some _ | None) -> false) frame.groups

let find ?(cancelled = fun () -> false) ?(equated = false) ~notation ~reader ~delimited ~readings ~groups ~budget (input : Source.range) =
  let outermost ((left : Source.range), (left_closing : Source.range)) ((right : Source.range), (right_closing : Source.range)) =
    compare (left.start, - left_closing.stop) (right.start, - right_closing.stop) in
  let groups = List.sort_uniq outermost groups in
  if groups = [] || budget <= 0 then [], 0 else
  let text = Source.text input.source in
  let tokens = try Lexer.scan ~cancelled ~symbols:(Math_syntax.lexicon_symbols (Math_syntax.lexicon notation)) input
    with Lexer.Error _ -> [||] in
  let frame = frame tokens groups in
  let index_of (paren : Source.range) = Hashtbl.find_opt frame.index paren.start in
  (* A pair the reading certainly needs is not read again, unless it holds
     only another pair, as the outer of [f ((g x))] does; the pair it
     holds is then needed in its place, so that a reader keeps one. *)
  let needed = needed notation frame readings in
  let need ((opening : Source.range), (closing : Source.range)) = Hashtbl.replace needed (opening.start, closing.stop) () in
  List.iter need (bodies notation frame readings);
  let held (opening, (closing : Source.range)) = match index_of opening with
    | Some index when index + 1 < Array.length tokens && Lexer.spelled tokens.(index + 1) "(" ->
        List.find_opt (fun ((_ : Source.range), (inner_closing : Source.range)) ->
            inner_closing.stop <= closing.start
            && (let after = first_from frame inner_closing.stop in
                after >= Array.length tokens || tokens.(after).range.start >= closing.start))
          (Hashtbl.find_all frame.opened tokens.(index + 1).range.start)
    | Some _ | None -> None in
  let doubled group = Option.is_some (held group) in
  (* The right side of an equation the command writes is that equation's
     operand, and a relation there is another relation's operand. *)
  if equated then
    List.iter (fun (((opening : Source.range), (closing : Source.range)) as group) ->
        if index_of opening = Some 0 && index_of closing = Some (Array.length tokens - 1)
           && List.exists (function
               | Math_syntax.Term_tree tm ->
                   List.exists (fun shape -> shape.precedence = Mixfix.relation_precedence) (shapes (Notation.find notation) tm)
               | Type_tree _ -> false) (List.filter_map (at opening.start closing.stop) readings)
        then need group) groups;
  List.iter (fun (((opening : Source.range), (closing : Source.range)) as group) ->
      if Hashtbl.mem needed (opening.start, closing.stop) then Option.iter need (held group)) groups;
  let candidates = List.filter (fun (((opening : Source.range), (closing : Source.range)) as group) ->
      not (Hashtbl.mem needed (opening.start, closing.stop)) || doubled group) groups in
  let touching index (paren : Source.range) =
    if index < 0 || index >= Array.length tokens then None
    else
      let (token : Lexer.token) = tokens.(index) in
      if token.range.stop = paren.start || token.range.start = paren.stop then Some (Lexer.spelling token) else None in
  (* A parenthesis between two tokens it alone keeps apart becomes a blank. *)
  let removal (paren : Source.range) =
    let replacement = match index_of paren with
      | Some index ->
          (match touching (index - 1) paren, touching (index + 1) paren with
           | Some left, Some right when not (Math_syntax.lexes_apart notation left right) -> " "
           | Some _, Some _ | Some _, None | None, Some _ | None, None -> "")
      | None -> "" in
    {Diagnostic.range = paren; replacement} in
  (* The text from [start] to [stop] with the edits made, as a source of its own. *)
  let rewritten start stop edits =
    let edits = List.sort (fun (left : Diagnostic.edit) (right : Diagnostic.edit) -> compare left.range.start right.range.start) edits in
    let buffer = Buffer.create (stop - start) in
    let rest = List.fold_left (fun position (edit : Diagnostic.edit) ->
        Buffer.add_substring buffer text position (edit.range.start - position);
        Buffer.add_string buffer edit.replacement;
        edit.range.stop) start edits in
    Buffer.add_substring buffer text rest (stop - rest);
    Source.whole (Source.make ~uri:(Source.uri input.source) ~version:(Source.version input.source) (Buffer.contents buffer)) in
  let spent = ref 0 in
  let read parse = incr spent; parse () in
  (* Whether the whole input, with the edits made, reads as it did. *)
  let reads edits = read (fun () ->
      let range = rewritten input.start input.stop edits in
      match reader with
      | Packed ->
          (match Math_syntax.parse_term ~cancelled notation range with
           | Ok (term, _) -> List.equal Math_syntax.same_reading readings [Math_syntax.Term_tree term]
           | Error _ -> false)
      | Trees category ->
          (match Math_syntax.parse ~cancelled notation category range with
           | Ok trees -> List.equal Math_syntax.same_reading readings trees
           | Error _ -> false)) in
  (* A group's text is read as a term or type of its own, whatever is
     around it, so an edit within the innermost group around it is decided
     by reading that group's text alone: it must read, the one way, as what
     every reading read there. *)
  let within ((opening : Source.range), (closing : Source.range)) = Hashtbl.find_opt frame.enclosing (opening.start, closing.stop) in
  let reads_alone group edits = match within group with
    | None -> reads edits
    | Some ((outer : Source.range), (outer_closing : Source.range)) ->
        let found = List.map (at outer.start outer_closing.stop) readings in
        if List.mem None found then reads edits
        else match List.filter_map Fun.id found with
          | [] -> reads edits
          | first :: _ as found ->
              read (fun () ->
                  let range = rewritten outer.stop outer_closing.start edits in
                  let alone = match first, reader with
                    | Math_syntax.Term_tree _, Packed ->
                        Result.map (fun (term, _) -> [Math_syntax.Term_tree term]) (Math_syntax.parse_term ~cancelled notation range)
                    | Term_tree _, Trees _ -> Math_syntax.parse ~cancelled notation Math_syntax.Term range
                    | Type_tree _, (Packed | Trees _) -> Math_syntax.parse ~cancelled notation Math_syntax.Type range in
                  match alone with
                  | Ok [reading] -> List.for_all (Math_syntax.same_reading reading) found
                  | Ok _ | Error _ -> false) in
  let alone = List.filter_map (fun ((opening, closing) as group) ->
      if !spent >= budget then None
      else
        let removal = [removal opening; removal closing] in
        if delimited ~removed:[opening; closing] && reads_alone group removal then Some {opening; closing; removal} else None)
      candidates in
  (* Pairs each removable alone are almost always removable together, which
     one reading of the whole input confirms; where it does not, each is
     kept only together with those kept before it. *)
  let together found =
    let removed = List.concat_map (fun pair -> [pair.opening; pair.closing]) found in
    delimited ~removed && reads (List.concat_map (fun pair -> pair.removal) found) in
  let found = match alone with
    | [] | [_] -> alone
    | _ when !spent < budget && together alone -> alone
    | first :: rest ->
        List.rev (List.fold_left (fun found pair ->
            if !spent < budget && together (pair :: found) then pair :: found else found) [first] rest) in
  found, !spent
