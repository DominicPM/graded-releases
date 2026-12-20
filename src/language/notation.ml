(** The notation declarations in force, shared by the parser and the
    printer. *)

[@@@warning "+4"]

module Names = Stdlib.Set.Make (String)

type t = {
  mixfixes : Mixfix.t list;
  activated : Names.t;
  literals : Names.t;
  (** Every spelling of every literal of the declarations, kept with them
      since the readers ask of a token whether it is one at every turn. *)
}

let literal_spellings notation = List.concat (List.filter_map (function
    | Mixfix.Literal texts | Sequence (_, _, texts) -> Some texts
    | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None) notation.Mixfix.pattern)

let literal_set mixfixes =
  List.fold_left (fun set notation -> List.fold_left (fun set text -> Names.add text set) set (literal_spellings notation))
    Names.empty mixfixes

(** A table of these declarations, with their literals gathered. *)
let make mixfixes activated = { mixfixes; activated; literals = literal_set mixfixes }

let empty = make [] Names.empty

(** The lowercase Greek letters, in order, without [λ], the binder, [ο],
    which looks like Latin [o], and [ς], the final form of [σ]. *)
let greek =
  [ "\u{03B1}"; "\u{03B2}"; "\u{03B3}"; "\u{03B4}"; "\u{03B5}"; "\u{03B6}"; "\u{03B7}";
    "\u{03B8}"; "\u{03B9}"; "\u{03BA}"; "\u{03BC}"; "\u{03BD}"; "\u{03BE}";
    "\u{03C0}"; "\u{03C1}"; "\u{03C3}"; "\u{03C4}"; "\u{03C5}"; "\u{03C6}"; "\u{03C7}";
    "\u{03C8}"; "\u{03C9}" ]

(** Past [ω] the letters repeat with a subscript counting the rounds, as
    [α₁], which the lexer reads as one type variable. *)
let type_variable i =
  let n = List.length greek in
  let letter = List.nth greek (i mod n) in
  if i < n then letter
  else letter ^ String.concat "" (List.map (fun digit -> "\xE2\x82" ^ String.make 1 (Char.chr (0x80 + Char.code digit - Char.code '0')))
                                    (List.of_seq (String.to_seq (string_of_int (i / n)))))

let merge tables =
  make (Context_merge.named ~kind:"notation" ~key:(fun n -> Ident.to_string n.Mixfix.name)
          ~equal:Mixfix.equal (List.map (fun table -> table.mixfixes) tables))
    (List.fold_left (fun activated table -> Names.union activated table.activated) Names.empty tables)

let difference left right =
  make (Context_merge.named_difference ~key:(fun n -> Ident.to_string n.Mixfix.name) left.mixfixes right.mixfixes)
    (Names.diff left.activated right.activated)

let mixfixes state = state.mixfixes

(** The declarations of [notations] merged into the list, which is kept sorted
    by name, in one pass over the part of it they reach: the new declarations
    are sorted by name, and each name is compared once with the names of the
    list. A name already in the list is refused when [activate] is false;
    when it is true an identical declaration is harmless and a different one
    fails. The literals of the declarations that join the list are gathered
    with them. Installing [n] declarations one at a time would search the
    list [n] times. Names are compared as they are spelled, without
    writing them out. *)
let merge_mixfixes ~activate state notations =
  let keyed = List.stable_sort (fun (left, _) (right, _) -> String.compare left right)
      (List.map (fun notation -> (Ident.to_string notation.Mixfix.name, notation)) notations) in
  let refuse key = Refusal.refuse (if activate then "conflicting activated notation " ^ key
                                   else "notation " ^ key ^ " is already declared") in
  (* Several declarations under one name are the same declaration, or none. *)
  let rec distinct = function
    | (key, first) :: (other, second) :: rest when key = other ->
        if activate && Mixfix.equal first second then distinct ((key, first) :: rest) else refuse key
    | entry :: rest -> entry :: distinct rest
    | [] -> [] in
  let fresh = distinct keyed in
  let joined = ref [] in
  let rec merge existing fresh = match existing, fresh with
    | _, [] -> existing
    | [], (_, notation) :: rest -> joined := notation :: !joined; notation :: merge [] rest
    | old :: tail, (key, notation) :: rest ->
        let order = Ident.compare_spelling notation.Mixfix.name old.Mixfix.name in
        if order = 0 then
          if activate && Mixfix.equal old notation then old :: merge tail rest else refuse key
        else if order < 0 then (joined := notation :: !joined; notation :: merge existing rest)
        else old :: merge tail fresh in
  let mixfixes = merge state.mixfixes fresh in
  let literals = List.fold_left (fun set notation ->
      List.fold_left (fun set text -> Names.add text set) set (literal_spellings notation)) state.literals !joined in
  ({state with mixfixes; literals}, List.map fst fresh)

let add_mixfixes state notations = fst (merge_mixfixes ~activate:false state notations)

let add_mixfix state notation = add_mixfixes state [notation]

let map_origins relocate state =
  let moved = ref false in
  let mixfixes = List.map (fun notation -> match notation.Mixfix.origin with
      | None -> notation
      | Some origin ->
          let relocated = relocate origin in
          if relocated == origin then notation else (moved := true; Mixfix.locate relocated notation)) state.mixfixes in
  if !moved then {state with mixfixes} else state

let activate_mixfixes state notations =
  let state, keys = merge_mixfixes ~activate:true state notations in
  {state with activated = List.fold_left (fun activated key -> Names.add key activated) state.activated keys}

let activate_mixfix state notation = activate_mixfixes state [notation]

(** Preserve filtered table identity so the grammar cache can reuse compiled
    productions. Both keys are immutable. The bounded, domain-local cache holds
    no source buffers or proof states. Tables may retain checked term captures. *)
let scoped_tables : (Namespace.t * t, t) Identity_cache.t =
  Identity_cache.create ~capacity:16 ~same:(fun (scope, state) (scope', state') -> scope == scope' && state == state')

let in_scope scope state =
  if state.mixfixes = [] then state
  else
    Identity_cache.find_or_compute scoped_tables (scope, state) (fun () ->
        (* Case analysis is found by the constructors its arms name, which
           resolve through namespaces themselves, so it is always in scope. *)
        let visible notation = Names.mem (Ident.to_string notation.Mixfix.name) state.activated ||
          (match notation.Mixfix.expansion with
           | Cases _ -> true
           | Term _ | Type _ | Equations _ | Production _ | Pattern _ -> false) ||
          match List.rev (Ident.components notation.Mixfix.name) with
          | [_] -> true
          | _ :: parents -> Namespace.visible scope (Ident.make (List.rev parents))
          | [] -> assert false in
        let hidden = Namespace.hidden scope in
        let mixfixes = List.filter (fun notation ->
            visible notation && not (List.mem (Ident.to_string notation.Mixfix.name) hidden)) state.mixfixes in
        if List.length mixfixes = List.length state.mixfixes then state else make mixfixes state.activated)

let proximity scope notation =
  let current = List.rev (List.tl (List.rev (Ident.components (Namespace.qualify scope (Ident.of_string "x"))))) in
  match List.rev (Ident.components notation.Mixfix.name) with
  | [] | [_] -> 0
  | _ :: parents ->
      let namespace = List.rev parents in
      let rec prefix = function
        | [], _ -> true
        | x :: xs, y :: ys -> x = y && prefix (xs, ys)
        | _ :: _, [] -> false in
      if prefix (namespace, current) then 0
      else if Namespace.visible scope (Ident.make namespace) then 1
      else 2

(** The readable counterpart of a table is cached by identity, so checking
    displays does not rebuild the grammar each time. *)
let readable_tables : (t, t) Identity_cache.t = Identity_cache.create ~capacity:8 ~same:(==)

let readable state =
  if not (List.exists (fun notation -> notation.Mixfix.mode = Mixfix.Output) state.mixfixes) then state
  else Identity_cache.find_or_compute readable_tables state (fun () ->
      make (List.map Mixfix.readable state.mixfixes) state.activated)

let literals state = Names.elements state.literals

let is_literal state text = Names.mem text state.literals

let find table name = List.find_opt (fun notation -> Ident.to_string notation.Mixfix.name = name) (mixfixes table)
