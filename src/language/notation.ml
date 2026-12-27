(** The notation declarations in force, shared by the parser and the
    printer. *)

[@@@warning "+4"]

module Declared = Shared_table.Make (struct
    type t = Mixfix.t
    let same = ( == )
  end)

module Names = Shared_table.Make (struct
    type t = unit
    let same () () = true
  end)

type t = {
  declared : Declared.t;
  (** The declarations by canonical name. *)
  activated : Names.t;
}

(** Tables of the same declarations and activations are one object, so that
    the caches keyed by a table's identity, the compiled grammars among
    them, serve every theory that has it. *)
module Tables = Weak.Make (struct
    type nonrec t = t
    let equal left right = left.declared == right.declared && left.activated == right.activated
    let hash table = (Declared.digest table.declared * 31 + Names.digest table.activated) land max_int
  end)

let tables = Tables.create 1024

let tables_lock = Mutex.create ()

let make declared activated = Mutex.protect tables_lock (fun () -> Tables.merge tables {declared; activated})

(** [state] with these declarations and activations, itself where they are
    its own. *)
let with_tables state declared activated =
  if declared == state.declared && activated == state.activated then state else make declared activated

let empty = make Declared.empty Names.empty

let spelled notation = Ident.to_string notation.Mixfix.name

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
  let conflicts = ref [] in
  let keep_first name first later =
    if not (Mixfix.equal first later) then conflicts := name :: !conflicts;
    first in
  let merged = List.fold_left (fun merged table ->
      with_tables merged (Declared.union keep_first merged.declared table.declared)
        (Names.union (fun _ () () -> ()) merged.activated table.activated)) empty tables in
  match List.sort String.compare !conflicts with
  | [] -> merged
  | least :: _ -> Context_merge.refuse "notation" least

let difference left right =
  if left == right then with_tables left Declared.empty Names.empty else
  with_tables left (Declared.filter (fun name _ -> not (Declared.mem name right.declared)) left.declared)
    (Names.filter (fun name () -> not (Names.mem name right.activated)) left.activated)

let same_declarations left right =
  List.equal (fun (name, mixfix) (name', mixfix') -> String.equal name name' && Mixfix.equal mixfix mixfix')
    (Declared.bindings left.declared) (Declared.bindings right.declared)
  && List.equal (fun (name, ()) (name', ()) -> String.equal name name')
    (Names.bindings left.activated) (Names.bindings right.activated)

(** The declarations of a table in name order, which the printer and the
    elaborator read several times for each display. *)
let ordered : (t, Mixfix.t list) Identity_cache.t = Identity_cache.create ~capacity:16 ~same:(==)

let mixfixes state =
  if state.declared == Declared.empty then []
  else Identity_cache.find_or_compute ordered state (fun () -> List.map snd (Declared.bindings state.declared))

(** The declarations of [notations] added to the table, taken in the order
    of their names. A name already in the table is refused when [activate]
    is false; when it is true an identical declaration is harmless and a
    different one is refused. *)
let extend ~activate state notations =
  let keyed = List.stable_sort (fun (left, _) (right, _) -> String.compare left right)
      (List.map (fun notation -> (spelled notation, notation)) notations) in
  let refuse key = Refusal.refuse (if activate then "conflicting activated notation " ^ key
                                   else "notation " ^ key ^ " is already declared") in
  (* Several declarations under one name are the same declaration, or none. *)
  let rec distinct = function
    | (key, first) :: (other, second) :: rest when key = other ->
        if activate && Mixfix.equal first second then distinct ((key, first) :: rest) else refuse key
    | entry :: rest -> entry :: distinct rest
    | [] -> [] in
  let fresh = distinct keyed in
  let declared = List.fold_left (fun declared (key, notation) -> match Declared.find_opt key state.declared with
      | None -> Declared.add key notation declared
      | Some old when activate && Mixfix.equal old notation -> declared
      | Some _ -> refuse key) state.declared fresh in
  let activated = if activate then List.fold_left (fun activated (key, _) -> Names.add key () activated) state.activated fresh
    else state.activated in
  with_tables state declared activated

let add_mixfixes state notations = extend ~activate:false state notations

let add_mixfix state notation = add_mixfixes state [notation]

let map_origins relocate state =
  let declared = Declared.fold (fun name notation declared -> match notation.Mixfix.origin with
      | None -> declared
      | Some origin ->
          let relocated = relocate origin in
          if relocated == origin then declared else Declared.add name (Mixfix.locate relocated notation) declared)
      state.declared state.declared in
  with_tables state declared state.activated

let activate_mixfixes state notations = extend ~activate:true state notations

let activate_mixfix state notation = activate_mixfixes state [notation]

(** Preserve filtered table identity so the grammar cache can reuse compiled
    productions. Both keys are immutable. The bounded, domain-local cache holds
    no source buffers or proof states. Tables may retain checked term captures. *)
let scoped_tables : (Namespace.t * t, t) Identity_cache.t =
  Identity_cache.create ~capacity:16 ~same:(fun (scope, state) (scope', state') -> scope == scope' && state == state')

let in_scope scope state =
  if state.declared == Declared.empty then state
  else
    Identity_cache.find_or_compute scoped_tables (scope, state) (fun () ->
        let hidden = Hashtbl.create 8 in
        List.iter (fun name -> Hashtbl.replace hidden name ()) (Namespace.hidden scope);
        (* Case analysis is found by the constructors its arms name, which
           resolve through namespaces themselves, so it is always in scope. *)
        let visible key notation = Names.mem key state.activated ||
          (match notation.Mixfix.expansion with
           | Cases _ -> true
           | Term _ | Type _ | Equations _ | Production _ | Pattern _ -> false) ||
          match List.rev (Ident.components notation.Mixfix.name) with
          | [_] -> true
          | _ :: parents -> Namespace.visible scope (Ident.make (List.rev parents))
          | [] -> assert false in
        with_tables state (Declared.filter (fun key notation -> not (Hashtbl.mem hidden key) && visible key notation) state.declared)
          state.activated)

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

let readable state = Identity_cache.find_or_compute readable_tables state (fun () ->
    let declared = Declared.fold (fun name notation declared ->
        if notation.Mixfix.mode = Mixfix.Output then Declared.add name (Mixfix.readable notation) declared else declared)
        state.declared state.declared in
    with_tables state declared state.activated)

let literal_spellings notation = List.concat (List.filter_map (function
    | Mixfix.Literal texts | Sequence (_, _, texts) -> Some texts
    | Argument _ | Binder _ | Binders _ | Numeral _ | Character _ | Text _ | Category _ -> None) notation.Mixfix.pattern)

(** Every spelling of every literal of a table's declarations, which the
    readers ask of a token at every turn. *)
let spellings : (t, (string, unit) Hashtbl.t) Identity_cache.t = Identity_cache.create ~capacity:16 ~same:(==)

let literal_set state = Identity_cache.find_or_compute spellings state (fun () ->
    let set = Hashtbl.create 64 in
    Declared.fold (fun _ notation () -> List.iter (fun text -> Hashtbl.replace set text ()) (literal_spellings notation)) state.declared ();
    set)

let literals state = List.sort String.compare (Hashtbl.fold (fun text () texts -> text :: texts) (literal_set state) [])

let is_literal state text = Hashtbl.mem (literal_set state) text

let find state name = Declared.find_opt name state.declared
