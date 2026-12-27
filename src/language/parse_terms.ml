[@@@warning "+4"]

open Kernel
open Parse_types
open Parse_session
open Parse_inference

(** {2 Bars that separate, and bars that are notation}

    Where notation in scope spells [|], a bar between terms may be part of
    a term, as in [|s n - l| < e], so which bars separate alternatives is
    decided by the grammar, as {!Alternatives} describes: a term ends at
    the first bar at which it reads and after which the command's
    remaining alternatives read. Where no notation spells [|], no term
    contains a bar outside brackets, and every such bar separates. *)

let is st word i = spelling st i = Some word

(** The index of the closing [Eof]: the end of every command's alternatives. *)
let final st = Array.length st.lexed.tokens

(** Whether the tokens from [i] up to [e] read as a term. Only the grammar
    is consulted, not elaboration: which bars separate is a question of
    syntax. Tokens the parser gave up on are no verdict either way, so its
    refusal is the command's. *)
let complete session st i e =
  e > i && match Hashtbl.find_opt st.spans (i, e) with
  | Some known -> known
  | None ->
      let range = Source.range st.source (location st i).start (location st (e - 1)).stop in
      let known = match Math_syntax.parse_term ~cancelled:session.cancelled (Notation.in_scope st.scope session.notation) range with
        | Ok _ -> true
        | Error diagnostic when diagnostic.exhausted -> raise (Rejected diagnostic)
        | Error _ -> false in
      Hashtbl.add st.spans (i, e) known;
      known

(* Lookahead at the tokens that follow: only these shapes decide anything here. *)
let spellings stops = List.filter_map ((function Ident s | Sym s -> Some s | _ -> None) [@warning "-4"]) stops

let ends session st stops = Alternatives.ends ~cancelled:session.cancelled ~spelling:(spelling st) ~stops:(spellings stops)

(** A term running to a bar, one of [stops], or the end. *)
let term_piece session st stops = Alternatives.term ~ends:(ends session st stops) ~complete:(complete session st)

(** Alternatives each read by [piece], from an index to the end. *)
let alternatives st piece = Alternatives.alternatives ~bar:(is st "|") ~stop:(final st) piece

(** What follows a separating bar in each command. *)
let rules_rest session st =
  let rec label i k =
    if Pragma.starts st.lexed.tokens i then label (Pragma.extent st.lexed.tokens i) k
    else Option.is_some (word_text (token_at st i)) && is st ":" (i + 1) && k (i + 2) in
  alternatives st (Alternatives.sequence (Alternatives.optional label) (term_piece session st []))

let clauses_rest session st =
  let lhs i k =
    let e = Alternatives.stop ~cancelled:session.cancelled ~spelling:(spelling st) ~stops:["="] i in
    is st "=" e && complete session st i e && k (e + 1) in
  alternatives st (Alternatives.sequence lhs (term_piece session st []))

let obtains_rest session st =
  let token = Alternatives.token and sequence = Alternatives.sequence in
  let name i = match word_text (token_at st i) with Some _ -> true | _ -> false in
  let label = sequence (token (is st "(")) (sequence (token name) (token (is st ")"))) in
  let parameters i k =
    let e = Alternatives.stop ~cancelled:session.cancelled ~spelling:(spelling st) ~stops:["where"; "|"] i in
    is st "where" e && k (e + 1) in
  let condition = term_piece session st [Ident "and"] in
  let conditions = sequence condition (Alternatives.repeated (sequence (token (is st "and")) condition)) in
  alternatives st (sequence (Alternatives.optional label) (sequence parameters conditions))

let take_type_atom session st =
  let first = st.consumed in
  (match peek st with
   | Ident _ | Tyvar_tok _ -> advance st
   | Sym ("(" | "@ty" | "@tv") ->
       if peek st <> Sym "(" then advance st;
       expect st (Sym "(");
       ignore (take_until session st [Sym ")"]);
       expect st (Sym ")")
   (* A symbol some notation in scope spells, such as the [ℕ] of a type
      notation, is an atom for the type grammar to read. *)
   | Sym literal when Notation.is_literal (Notation.in_scope st.scope session.notation) literal -> advance st
   (* So is a numeral, which a type numeral notation reads. *)
   | Sym digits when digits <> "" && String.for_all (function '0' .. '9' -> true | _ -> false) digits -> advance st
   | Sym _ | Quoted _ | Eof -> wanted st "a type atom");
  fragment st first

(** The report that several well-typed readings mean different things:
    the notations each reading goes through that not all do, with the
    type each gives where [types] are known and differ, and the remedy:
    parentheses where the readings group the syntax differently, and
    otherwise an annotation or the constants the notation stands for. *)
let ambiguity ?unequal st ~range ~initial ~grouped readings =
  (* A notation declared where the text is read, as one drafted beside it
     is, goes by its own name: its canonical name would give the
     namespace of whatever theory the text continues. *)
  let shown name =
    let own = Ident.make [Ident.basename (Ident.of_string name)] in
    if Ident.to_string (Namespace.qualify st.scope own) = name then Ident.to_string own else name in
  let notations (state, _) =
    List.filter_map (fun observed ->
        let o = observed () in
        (* Only the kinds named here are reported. *)
        (match o.kind with
        | Notation name when not (List.memq observed initial.observed) -> Some (name, o.range)
        | _ -> None) [@warning "-4"]) state.observed
    |> List.sort_uniq (fun (left, _) (right, _) -> String.compare left right) in
  let used = List.map notations readings in
  let shared (name, _) = List.for_all (List.exists (fun (other, _) -> other = name)) used in
  let used = List.map (fun used ->
      List.filter_map (fun (name, range) -> if shared (name, range) then None else Some (shown name, range)) used) used in
  let types = List.map snd readings in
  let typed = List.compare_length_with (List.sort_uniq compare (List.filter_map Fun.id types)) 1 > 0 in
  let described = List.mapi (fun index (used, ty) ->
      Printf.sprintf "reading %d %s%s" (index + 1)
        (match used with
         | [] -> "uses no notation"
         | used -> "reads through " ^ String.concat ", " (List.map fst used))
        (match ty with Some ty when typed -> " at type " ^ ty | _ -> "")) (List.combine used types) in
  let related = List.concat (List.mapi (fun index used -> List.map (fun (name, range) ->
      {Diagnostic.range; message = Printf.sprintf "reading %d reads this through %s" (index + 1) name}) used) used) in
  let distinguished = List.exists (fun used -> used <> []) used in
  let readings = "(" ^ String.concat "; " described ^ ")" in
  let message =
    if not distinguished then "multiple well-typed readings; add an annotation or use the underlying qualified constants"
    else if grouped then "multiple well-typed readings group the syntax differently " ^ readings ^ "; add parentheses"
    else match unequal with
      | Some unequal ->
          "multiple well-typed readings of overloaded notation " ^ readings
          ^ ", and the preferred notation does not decide between readings that type the text unequally: "
          ^ unequal ^ "; add a type annotation, as a typed fixes does"
      | None ->
          "multiple well-typed readings of overloaded notation " ^ readings
          ^ "; add a type annotation or use the underlying qualified constants" in
  Rejected {(Diagnostic.error ~code:Diagnostic.Elaboration_ambiguous ~phase:Diagnostic.Elaboration range message)
            with related = if distinguished then related else []}

(** The notations in scope declared preferred, by canonical name. *)
let preferred_notations session st =
  List.filter_map (fun (declaration : Mixfix.t) ->
      if declaration.preferred then Some (Ident.to_string declaration.name) else None)
    (Notation.mixfixes (Notation.in_scope st.scope session.notation))

(** Whether the pretypes [specific] are, read together, an instance of
    [general]: a system variable of [general] may stand for any pretype,
    the same one wherever it occurs, and all else must agree. *)
let instance_of general specific =
  (* Every other pair of shapes is a mismatch. *)
  let rec go bound general specific = (match general, specific with
    | Stv n, _ -> (match List.assoc_opt n bound with
        | Some ty -> if ty = specific then Some bound else None
        | None -> Some ((n, specific) :: bound))
    | Utv a, Utv b when String.equal a b -> Some bound
    | Ptycon (c, xs), Ptycon (d, ys) when String.equal c d && List.compare_lengths xs ys = 0 -> all bound xs ys
    | _ -> None) [@warning "-4"]
  and all bound xs ys = List.fold_left2 (fun bound x y -> Option.bind bound (fun bound -> go bound x y)) (Some bound) xs ys in
  List.compare_lengths general specific = 0 && Option.is_some (all [] general specific)

let equally_general left right = instance_of left right && instance_of right left

(** The names written in the text that a reading read, each at its range
    with the type the reading gives it, solved as far as it solves it. *)
let written_types session ~initial (state : snapshot) =
  let rec since = function
    | names when names == initial.written_names -> []
    | [] -> []
    | name :: rest -> name :: since rest in
  let current = !(session.bindings) in
  session.bindings := state.solved;
  Fun.protect ~finally:(fun () -> session.bindings := current) (fun () ->
      List.fold_left (fun acc leaf ->
          let key = (leaf.written.Source.start, leaf.written.Source.stop) in
          if List.mem_assoc key acc then acc else (key, (leaf, resolve session leaf.leaf_type)) :: acc)
        [] (List.rev (since state.written_names)))

(** A preferred notation chooses only between readings that are equally
    general where they differ: the names written in the text it spans,
    which make up its operands, have the same types in each, up to the
    names of the type variables inference leaves open. Where one reading
    needs an operand type that another leaves more general, as a
    relational image needs [f : α → β → prop] where a function image takes
    [f : α → β], preferring it would silently change what the text says
    of [f], and so would preferring the other. Operands typed alike, as a
    relation's image [R[A]] is either way, leave the choice to the
    notation, and what the readings then make of the text around it, as
    the type of the set the image is compared with, follows from it.
    What tells two readings apart is said instead: the first written
    variable among the operands that the readings type differently, or
    failing one the first written name, with its type in each. *)
let generality session ~initial ~spans meanings =
  let typed = List.map (fun states -> written_types session ~initial (List.hd states)) meanings in
  let within (start, stop) = List.exists (fun (first, last) -> first <= start && stop <= last) spans in
  let shared = match typed with
    | [] -> []
    | first :: rest -> List.filter (fun (key, _) -> within key && List.for_all (List.mem_assoc key) rest) first
                       |> List.map fst |> List.sort compare in
  let vector names = List.map (fun key -> snd (List.assoc key names)) shared in
  let vectors = List.map vector typed in
  let rec pairs = function [] -> true | v :: rest -> List.for_all (equally_general v) rest && pairs rest in
  if pairs vectors then None
  else
    let types key = List.map (fun names -> snd (List.assoc key names)) typed in
    let differs key = let tys = types key in not (List.for_all (fun ty -> equally_general [ List.hd tys ] [ ty ]) tys) in
    (* A variable is what an annotation settles, so one is named before a
       constant whose instance the reading chose. *)
    let variable key = (fst (List.assoc key (List.hd typed))).variable in
    let key = match List.find_opt (fun key -> differs key && variable key) shared, List.find_opt differs shared with
      | Some key, _ | None, Some key -> key
      | None, None -> List.hd shared in
    let range = (fst (List.assoc key (List.hd typed))).written in
    (* Already solved, so read without the current bindings. *)
    let show ty =
      let rec written acc = function
        | Utv a -> if List.mem a acc then acc else a :: acc
        | Stv _ -> acc
        | Ptycon (_, args) -> List.fold_left written acc args in
      let rec letters name = function
        | Stv n -> Utv (name n)
        | Utv _ as ty -> ty
        | Ptycon (c, args) -> Ptycon (c, List.map (letters name) args) in
      show_pretype session (letters (namer session (written [] ty)) ty) in
    Some (Printf.sprintf "%s has type %s" (Source.slice range)
            (String.concat ", " (List.mapi (fun index ty -> Printf.sprintf "%s in reading %d" (show ty) (index + 1)) (types key))))

(** Of several meanings, each the states of the readings with it, the
    position of the one read through a preferred notation wherever any
    other is, and somewhere not every meaning is, when exactly one is and
    the meanings are equally general ({!generality}). A use is a notation
    at the text it spans, so of nested images [S[R[D]]] the reading that
    takes the outer one as the preferred notation is preferred, though
    every reading takes the inner one so. *)
let preferred_meaning session st ~initial meanings =
  match preferred_notations session st with
  | [] -> Undecided
  | preferred ->
      let through (state : snapshot) = List.filter_map (fun observed ->
          if List.memq observed initial.observed then None
          else
            let o = observed () in
            (* Only the kinds named here are reported. *)
            (match o.kind with
            | Notation name -> Some (name, (o.range.Source.start, o.range.Source.stop))
            | _ -> None) [@warning "-4"]) state.observed in
      let used = List.map (fun states -> List.sort_uniq compare (List.concat_map through states)) meanings in
      let distinguishing (name, span) = List.mem name preferred && not (List.for_all (List.mem (name, span)) used) in
      (* The meaning taken reads through a preferred notation at every
         place another meaning does, and at some place not all do: of
         [R[A] ⊎ B ≃ R[A]], the reading with both images relational,
         rather than one with only the first or only the second. *)
      let preferred_uses = List.map (List.filter distinguishing) used in
      let covers mine other = List.for_all (fun use -> List.mem use mine) other in
      match List.filter_map (fun (index, mine) ->
          if mine <> [] && List.for_all (covers mine) preferred_uses then Some index else None)
              (List.mapi (fun index mine -> index, mine) preferred_uses) with
      | [ index ] -> (
          (* A use is found at its literals; the notation spans its
             operands as well. *)
          let applied = List.concat_map (fun (state : snapshot) -> state.applied_notations) (List.nth meanings index) in
          let spans = List.concat_map (fun ((name, (first, last)) as use) ->
              if not (distinguishing use) then []
              else List.filter_map (fun (other, (range : Source.range)) ->
                  if other = name && range.start <= first && last <= range.stop then Some (range.start, range.stop) else None)
                  applied) (List.nth used index) in
          match generality session ~initial ~spans meanings with
          | None -> Preferred index
          | Some difference -> Unequal difference)
      | _ -> Undecided

(** Group readings by meaning, in the order each meaning is first met. *)
let meanings ~equal key readings =
  List.fold_left (fun groups reading ->
      let rec add = function
        | [] -> [ [ reading ] ]
        | (first :: _ as group) :: rest when equal (key first) (key reading) -> (group @ [ reading ]) :: rest
        | group :: rest -> group :: add rest in
      add groups) [] readings

(** Of readings in the order met, those not resting on an instance no
    import makes visible, by [hidden] of their keys, if any are; otherwise
    all of them ({!Parse_inference.rests_on_hidden}). *)
let standing hidden key readings =
  match List.filter (fun reading -> not (hidden (key reading))) readings with
  | [] -> readings
  | visible -> visible

(** Elaborate each candidate reading, from the same state, by
    [elaborate], which gives a value and a key that [equal] compares.
    Exactly one meaning must be well typed, or exactly one of them read
    through a preferred notation: the first reading with it is taken,
    and its state kept. A reading whose key is [hidden] counts only when
    every reading is. *)
let select session st ~range ~equal ?(hidden = fun _ -> false) elaborate candidates =
  let initial = snapshot session st in
  let successes, failures = List.fold_left (fun (successes, failures) syntax ->
      restore session st initial;
      match elaborate syntax with
      | value, key -> ((value, key, snapshot session st, syntax) :: successes, failures)
      | exception error ->
          match failures_of range error with
          | Some found -> successes, found @ failures
          | None -> raise error)
      ([], []) candidates in
  match standing hidden (fun (_, key, _, _) -> key) (List.rev successes) with
  | [] ->
      restore session st initial;
      raise (Rejected (most_specific range failures))
  | ((value, key, state, _) :: rest) as all ->
      if not (List.exists (fun (_, other, _, _) -> not (equal key other)) rest) then (restore session st state; value)
      else
        let groups = meanings ~equal (fun (_, key, _, _) -> key) all in
        match preferred_meaning session st ~initial (List.map (List.map (fun (_, _, state, _) -> state)) groups) with
        | Preferred index ->
            let value, _, state, _ = List.hd (List.nth groups index) in
            restore session st state;
            value
        | Unequal unequal ->
            restore session st initial;
            raise (ambiguity st ~range ~initial ~grouped:false ~unequal
                     (List.map (fun group -> let _, _, state, _ = List.hd group in state, None) groups))
        | Undecided ->
            restore session st initial;
            let grouped = Math_syntax.grouped_differently (List.map (fun (_, _, _, syntax) -> syntax) all) in
            raise (ambiguity st ~range ~initial ~grouped (List.map (fun (_, _, state, _) -> state, None) all))

(** The most times the whole of one fragment is elaborated to explore
    the readings of its choices. *)
let max_explorations = Math_syntax.max_readings

(** Elaborate packed syntax by [elaborate], which gives a value and a key
    that {!Kernel.alpha_equal} compares, choosing among the readings of its
    choices as {!choose} describes.

    The readings explored, depth first, are exactly those not ruled out by
    a reading that fails where it is met, and the readings that elaborate
    are exactly those a separate elaboration of every reading would find:
    so the outcome is the same, while each choice settled by its own
    readings' types costs only their trials, whatever the number of
    combinations. The exploration stops at the first reading meaning
    something other than the first did, which is reported, unless a
    preferred notation is in scope: then every reading is explored, and
    where exactly one meaning is read through a preferred notation that
    not every meaning reads through, its readings are taken; of readings
    all meaning the same, the one earliest in the grammar's order is
    taken, judged by the decisions of its choices from the outermost and
    leftmost. A reading resting on an instance no import makes visible
    ({!Parse_inference.rests_on_hidden}) counts only while every reading
    found does: it neither ends the exploration nor makes the text
    ambiguous, and once a reading that does not rest on one is found, those
    that do are set aside. More than {!max_explorations} elaborations of the whole are
    reported as too ambiguous. *)
let select_packed session st ~range elaborate ((packed : Math_syntax.term), allowance) =
  let enclosing = !(session.search) in
  session.decided := Int_map.empty;
  let initial = snapshot session st in
  let memories = Hashtbl.create 16 and choices = Hashtbl.create 16 and dropped = ref [] in
  let successes = ref [] and failures = ref [] and explorations = ref 0 and different = ref None in
  (* The first reading standing, which the next standing reading of
     another meaning is compared with, and whether it rests on a hidden
     instance. *)
  let first_standing = ref None in
  (* With a preferred notation in scope, a second meaning does not end the
     exploration: every meaning is needed to tell whether exactly one is
     read through a preferred notation. *)
  let exhaustive = preferred_notations session st <> [] in
  let rec explore forced counts =
    restore session st initial;
    incr explorations;
    let current = {forced; met = 0; found = []; trying = 0; deferred = 0; walked = 0; allowance; memories; choices; dropped} in
    session.search := Some current;
    (match elaborate packed with
     | value, key ->
         let state = snapshot session st in
         let hidden = Parse_inference.rests_on_hidden key in
         (match !first_standing with
          | None -> first_standing := Some (key, hidden)
          | Some (_, true) when not hidden -> first_standing := Some (key, false); different := None
          | Some (_, false) when hidden -> ()
          | Some (first, _) ->
              if Option.is_none !different && not (Kernel.alpha_equal first key) then different := Some state);
         successes := (value, key, state) :: !successes
     | exception error ->
         match failures_of range error with
         | Some found -> failures := found @ !failures
         | None -> raise error);
    let decisions = forced @ List.map (fun _ -> 0) current.found and counts = counts @ List.rev current.found in
    (* The next branch: the last choice with a reading left, advanced. *)
    let rec advance = function
      | [] -> None
      | (decision, count) :: earlier ->
          if decision + 1 < count then Some (List.rev ((decision + 1, count) :: earlier)) else advance earlier in
    let next = if Option.is_some !different && not exhaustive then None
      else advance (List.rev (List.combine decisions counts)) in
    match next with
    | None -> ()
    | Some next ->
        if !explorations >= max_explorations then
          raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_ambiguous ~phase:Diagnostic.Elaboration range
            (Printf.sprintf "more than %d readings remain where the types of the overloaded notation's operands do not settle it; add type annotations"
               max_explorations)));
        explore (List.map fst next) (List.map snd next) in
  let position identity = match Hashtbl.find_opt choices identity with
    | Some (choice : Math_syntax.term) -> (choice.range.start, - choice.range.stop, - identity)
    | None -> (max_int, 0, - identity) in
  let decisions (state : snapshot) =
    Int_map.bindings state.made
    |> List.map (fun (identity, (index, _)) -> position identity, index)
    |> List.sort compare in
  (* Of readings all meaning the same, the earliest in the grammar's order. *)
  let take readings =
    let value, _, state = List.fold_left (fun ((_, _, earliest) as chosen) ((_, _, state) as candidate) ->
        if compare (decisions state) (decisions earliest) < 0 then candidate else chosen) (List.hd readings) readings in
    restore session st state;
    session.decided := Int_map.empty;
    value in
  (* The readings of the one meaning read through a preferred notation. *)
  let preferred all =
    if not exhaustive then `Undecided else
    let groups = meanings ~equal:Kernel.alpha_equal (fun (_, key, _) -> key) all in
    match preferred_meaning session st ~initial (List.map (List.map (fun (_, _, state) -> state)) groups) with
    | Preferred index -> `Readings (List.nth groups index)
    | Unequal unequal -> `Unequal (unequal, List.map (fun group -> let _, _, state = List.hd group in state) groups)
    | Undecided -> `Undecided in
  Fun.protect ~finally:(fun () -> session.search := enclosing) (fun () ->
      (try explore [] [] with Oversized diagnostic -> restore session st initial; raise (Rejected diagnostic));
      match standing Parse_inference.rests_on_hidden (fun (_, key, _) -> key) (List.rev !successes), !different with
      | [], _ ->
          restore session st initial;
          raise (Rejected (most_specific range (!failures @ !dropped)))
      | ((_, _, first) :: _ as all), Some other -> (
          match preferred all with
          | `Readings readings -> take readings
          | `Unequal (unequal, representatives) ->
              restore session st initial;
              raise (ambiguity st ~range ~initial ~grouped:false ~unequal (List.map (fun state -> state, None) representatives))
          | `Undecided ->
              restore session st initial;
              (* The readings part at the outermost, leftmost choice they
                 decide differently; there each gives its own type. *)
              let parting = Int_map.bindings first.made
                |> List.filter_map (fun (identity, (index, ty)) -> match Int_map.find_opt identity other.made with
                    | Some (other_index, other_ty) when other_index <> index ->
                        Some (position identity, identity, (index, ty), (other_index, other_ty))
                    | _ -> None)
                |> List.sort (fun (left, _, _, _) (right, _, _, _) -> compare left right) in
              (* A type inference left open says nothing about the reading. *)
              let shown (state : snapshot) ty =
                let current = !(session.bindings) in
                session.bindings := state.solved;
                Fun.protect ~finally:(fun () -> session.bindings := current) (fun () ->
                    let rec closed = function Stv _ -> false | Utv _ -> true | Ptycon (_, arguments) -> List.for_all closed arguments in
                    let ty = resolve session ty in
                    if closed ty then Some (show_pretype session ty) else None) in
              let grouped, types = match parting with
                | (_, identity, (index, ty), (other_index, other_ty)) :: _ ->
                    (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
                    (match Hashtbl.find_opt choices identity with
                     | Some {Math_syntax.node = Choice {readings; _}; _} ->
                         Math_syntax.grouped_differently
                           [Term_tree (List.nth readings index); Term_tree (List.nth readings other_index)]
                     | _ -> false) [@warning "-4"],
                    [shown first ty; shown other other_ty]
                | [] -> false, [None; None] in
              raise (ambiguity st ~range ~initial ~grouped (List.combine [first; other] types)))
      | all, None -> take all)

(** {2 Grouping parentheses} *)

(** The index of the token that begins at an offset, if one does. *)
let token_starting st offset =
  let tokens = st.lexed.tokens in
  let rec search low high =
    if low >= high then None
    else
      let middle = (low + high) / 2 in
      let start = tokens.(middle).Lexer.range.start in
      if start = offset then Some middle else if start < offset then search (middle + 1) high else search low middle in
  search 0 (Array.length tokens)

(** The index of the token that ends at an offset, if one does. *)
let token_ending st offset =
  let tokens = st.lexed.tokens in
  let rec search low high =
    if low >= high then None
    else
      let middle = (low + high) / 2 in
      let stop = tokens.(middle).Lexer.range.stop in
      if stop = offset then Some middle else if stop < offset then search (middle + 1) high else search low middle in
  search 0 (Array.length tokens)

(** Words and separators that end a fragment of some command or proof
    where they stand outside brackets. *)
let separating = [Sym ","; Sym "|"; Sym ";"; Ident "and"; Ident "where"; Ident "when"; Ident "by"; Ident "via";
                  Ident "for"; Ident "default"; Ident "deriving"; Ident "satisfying"; Ident "using"; Ident "from";
                  Ident "with"; Ident "proof"; Ident "is"; Ident "if"; Ident "then"; Ident "else"; Ident "of"; Ident "in"]

(** What ends some fragment of a command where it stands outside brackets:
    the separating words and symbols, and the symbols a declaration's left
    side or a quotient's host is taken up to. *)
let ending = Sym "=" :: Sym "/" :: Sym ":" :: separating

(** Whether the fragment at [range] still ends where it does with the
    parentheses [removed]. Where the stop it was taken to within its input
    is recorded ({!delimited}), it is scanned again as it was taken,
    without them, and must end exactly where it did, as it must as written.
    A fragment that is the whole of its input was also delimited by
    whatever handed it over, and one whose stop is not recorded by
    something unknown: the parentheses may be what delimits it, as those
    of an instantiation's argument [[of (f x)]] are, so a pair around the
    whole of such a fragment is never removed; and no token another pair
    kept within brackets may come to stand outside every bracket of the
    fragment where it is a token that ends a fragment: [separating] for a
    whole input, whose outer syntax reads mathematics up to such words, and
    any of [ending] where nothing is recorded. Nor may a bar come to stand
    there in any fragment: where notation spells one, the grammar decides
    which bars separate a command's alternatives. *)
let still_delimited session st (range : Source.range) =
  match token_starting st range.start, token_ending st range.stop with
  | Some first, Some last when first <= last ->
      let count = last + 1 - first in
      let recorded = match Hashtbl.find_opt st.delimiters (range.start, range.stop) with
        | Some (taken, stop) when taken = first -> Some stop
        | Some _ | None -> None in
      let whole = first = 0 && last = Array.length st.lexed.tokens - 1 in
      let forbidden = match recorded with None -> ending | Some _ -> if whole then separating else [Sym "|"] in
      (* The indices of the tokens kept, and the depth of brackets each
         stands at, the opening and closing brackets at their outer depth. *)
      let kept gone = List.filter (fun index -> not gone.(index - first)) (List.init count (( + ) first)) |> Array.of_list in
      let depths kept =
        let depth = ref 0 in
        Array.map (fun index -> match spelling st index with
            | Some ("(" | "{") -> incr depth; !depth - 1
            | Some (")" | "}") -> decr depth; !depth
            | Some _ | None -> !depth) kept in
      let ends kept = match recorded with
        | None -> true
        | Some stop ->
            let at index = if index < Array.length kept then kept.(index) else last + 1 + index - Array.length kept in
            match Fragment.scan ~cancelled:session.cancelled ~spelling:(fun index -> spelling st (at index))
                    ~stop:(fun ~arms index -> stop ~arms (at index)) 0 with
            | Stopped index -> index = Array.length kept
            | Unclosed _ | Unexpected _ -> false in
      let all = kept (Array.make count false) in
      let before = depths all in
      let delimited = ends all in
      fun ~removed ->
        let indices = List.filter_map (fun (paren : Source.range) -> token_starting st paren.start) removed in
        delimited && List.compare_lengths indices removed = 0
        && List.for_all (fun index -> first <= index && index <= last) indices
        && not ((Option.is_none recorded || whole) && List.mem first indices && List.mem last indices)
        &&
        let gone = Array.make count false in
        List.iter (fun index -> gone.(index - first) <- true) indices;
        let kept = kept gone in
        let after = depths kept in
        ends kept
        && Array.for_all Fun.id (Array.mapi (fun position index ->
            after.(position) > 0 || before.(index - first) = 0 || not (List.mem (token_at st index) forbidden)) kept)
  | Some _, Some _ | Some _, None | None, _ -> fun ~removed:_ -> false

(** A fragment read with grouping parentheses is reported with what finds
    those it reads the same without ({!Parentheses.find}), as the right side
    of an equation where an [=] of the command's syntax precedes it, unless
    the session reads a rewritten source, whose fragments are another's. *)
let parenthesised session st reader (range : Source.range) readings groups =
  if groups <> [] && Option.is_none session.probe then
    let notation = Notation.in_scope st.scope session.notation in
    (* A fragment after an [=] of the command's own syntax, as a
       definition's right side or an abbreviation's meaning is, is the right
       side of the equation it writes. *)
    let equated = match token_starting st range.start with
      | Some first -> first > 0 && token_at st (first - 1) = Sym "="
      | None -> false in
    occurrence session range (Parentheses (fun ~delimited:outer ~budget ->
        let inner = still_delimited session st range in
        let delimited ~removed = inner ~removed && outer ~removed in
        Parentheses.find ~cancelled:session.cancelled ~equated ~notation ~reader ~delimited ~readings ~groups ~budget range))

let syntax session st category range =
  let groups = ref [] in
  let grouped ~opening ~closing = groups := (opening, closing) :: !groups in
  match Math_syntax.parse ~cancelled:session.cancelled ~grouped (Notation.in_scope st.scope session.notation) category range with
  | Ok candidates -> parenthesised session st (Parentheses.Trees category) range candidates !groups; candidates
  | Error diagnostic -> raise (Rejected diagnostic)

(** The term category's readings, packed. *)
let packed_syntax session st range =
  let groups = ref [] in
  let grouped ~opening ~closing = groups := (opening, closing) :: !groups in
  match Math_syntax.parse_term ~cancelled:session.cancelled ~grouped (Notation.in_scope st.scope session.notation) range with
  | Ok ((term, _) as packed) -> parenthesised session st Parentheses.Packed range [Math_syntax.Term_tree term] !groups; packed
  | Error diagnostic -> raise (Rejected diagnostic)

let type_fragment session st category range =
  (* The category asked for fixes which kind of tree comes back. *)
  select session st ~range ~equal:(=) ((function
      | Math_syntax.Type_tree tree -> let ty = elaborate_type session st tree in ty, resolve session ty
      | Math_syntax.Term_tree _ -> Internal_error.violated "a type category parsed as a term")) (syntax session st category range)

let parse_ty session st = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"; Sym ")"])

(** A declaration's type, which a [default] clause may follow. *)
let parse_header_ty session st = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"; Ident "default"; Sym ")"])

(** [default γ = α + β, δ = ℕ]: defaults for type variables of the type
    just read, or nothing where no such clause follows it. *)
let read_defaults session st =
  if peek st <> Ident "default" then []
  else (
    advance st;
    let rec more acc =
      let variable = match type_variable_text (peek st) with
        | Some variable -> advance st; variable
        | _ -> wanted st "a type variable to give a default" in
      expect st (Sym "=");
      let value = type_fragment session st Math_syntax.Type (take_until session st [Sym ","; Ident "where"]) in
      let acc = (variable, value) :: acc in
      if peek st = Sym "," then (advance st; more acc) else List.rev acc in
    more [])

(** Record the defaults a declaration of [id] at [signature] gives, checked
    against it, for {!defaulted}. *)
let declare_defaults session id signature written =
  if written <> [] then (
    let name = namer session (List.fold_left (fun acc (_, value) -> user_tyvars session value acc) (user_tyvars session signature []) written) in
    let defaults = List.map (fun (variable, value) -> {Type_default.variable; value = to_type session name value}) written in
    Type_default.check (to_type session name signature) defaults;
    session.declared_defaults := Some (id, defaults))

(** The command read, carrying the defaults its header gave. *)
let defaulted session command =
  match !(session.declared_defaults) with
  | Some (constant, defaults) -> Command.Defaulted {command; constant; defaults}
  | None -> command

let parse_tyatom session st = type_fragment session st Math_syntax.Type_atom (take_type_atom session st)

(** A constraint inference has not pinned down, with exactly one dictionary
    of its class in scope, can only mean that one. This is how a class's own
    laws are read: they are written of the operations they are about, and
    nothing else in them names the type. Defaulting waits until the whole
    fragment has been elaborated, so that what the term itself determines
    wins over what the scope merely offers. *)
let default_dictionaries session st pt =
  let open_class ty = match resolve session ty with
    | Ptycon (_, [argument]) -> (match resolve session argument with Stv _ -> true | Utv _ | Ptycon _ -> false)
    | Utv _ | Stv _ | Ptycon _ -> false in
  (* A dictionary of a subclass answers for one of its superclasses, so a
     scope offering an order settles the type a preorder is wanted at. *)
  let carrier class_ (_, candidate) = match resolve session candidate with
    | Ptycon (c, [ carrier ])
      when Class_registry.coercion session.classes ~from:(Ident.of_string c) ~into:(Ident.of_string class_) <> Class_registry.Unreachable ->
        Some (resolve session carrier)
    | Utv _ | Stv _ | Ptycon _ -> None in
  let rec go pt = match pt with
    | Pvar _ | Pconst _ -> ()
    | Pcomb (f, x, _) -> go f; go x
    | Pabs (v, b) -> go v; go b
    | Pmatch (s, arms, _, _) -> go s; List.iter (fun(p,b) -> List.iter go (pattern_terms p); go b) arms
    | Pdict (class_, ty, bound, _) when open_class ty ->
        (match List.sort_uniq compare (List.filter_map (carrier class_) (bound @ st.frees)) with
         | [ carrier ] -> ignore (unifies session ty (Ptycon (class_, [ carrier ])))
         | _ -> ())
    | Pdict _ -> () in
  go pt

(** Elaborate a term fragment at the type [expected]. A definition's left
    side, whose arguments are patterns, is elaborated one reading at a
    time; any other term's readings are chosen among as
    {!select_packed} describes. A fragment that is one of several typed
    together, as a statement's assumptions and conclusion are, is elaborated
    with [~default:false], and its dictionaries are defaulted once all of
    them have been. *)
let term_fragment session st ?expected ?(lhs = false) ?(default = true) range =
  let elaborate elaborate_term tree =
    let term = elaborate_term st tree in
    Option.iter (unify session (pretype_of term)) expected;
    if default then default_dictionaries session st term;
    term, to_term session ~lenient:true ~defaults:default ~state:st (namer session (preterm_tyvars session term (abbreviation_types session st))) term in
  if lhs then
    select session st ~range ~equal:Kernel.alpha_equal ~hidden:Parse_inference.rests_on_hidden (function
        | Math_syntax.Term_tree tree -> elaborate (elaborate_lhs session) tree
        | Type_tree _ -> Internal_error.violated "a term category parsed as something other than a term")
      (syntax session st Math_syntax.Term range)
  else
    (* A mismatch is the fragment's, wherever in it the type is checked. *)
    let expected = Option.map (fun ty -> ty, fun term -> located range (fun () -> unify session (pretype_of term) ty)) expected in
    select_packed session st ~range (elaborate (fun st -> elaborate_term session ?expected st)) (packed_syntax session st range)

(** Read and elaborate a term that ends at a bar or one of [stops]. [rest]
    says whether what follows a bar reads as the command's remaining
    alternatives; by default nothing does, and a bar can only be the
    term's own. The term itself must also elaborate, at the type
    [expected]: as with ambiguous notation, the types decide between
    readings the grammar alone allows, so in [bounded |n| | bounded m] the
    first rule is not [bounded] alone, which is no proposition. Each trial
    leaves no trace in the inference state, and the term that ends where
    a trial chose is not elaborated again: its trial's result and state
    are kept. When no end qualifies, the first end whose syntax reads and
    after which the command's alternatives read is the one whose failure
    is reported, as an ambiguity or a type error there; a term with no
    such end ends at the first bar, where reading it reports what is
    wrong. *)
let parse_term session st ?expected ?(rest = fun _ -> false) ?(stops = []) ?default () =
  let first = st.consumed in
  let candidates =
    if Notation.is_literal (Notation.in_scope st.scope session.notation) "|" then ends session st stops first else [] in
  let trials = Hashtbl.create 4 in
  let elaborates i e =
    complete session st i e &&
    let saved = snapshot session st in
    let range = Source.range st.source (location st i).start (location st (e - 1)).stop in
    (* The grammar ended it before the token at [e], a bar only a reading
       tells from the bars of notation; a bar among the arms of a case
       expression is one of its arms, which ends nothing. *)
    delimited st i (fun ~arms index ->
        (index >= e || List.mem (token_at st index) stops) && not (arms && token_at st index = Sym "|")) range;
    let outcome = match term_fragment session st ?expected ?default range with
      | value -> Ok (value, snapshot session st)
      | exception (Rejected _ | Diagnostic.Rejected _ | Refusal.Refused _ as error) -> Error error in
    restore session st saved;
    Hashtbl.replace trials (i, e) outcome;
    Result.is_ok outcome in
  let elaborated range = match Hashtbl.find_opt trials (first, st.consumed) with
    | Some (Ok (value, after)) -> restore session st after; value
    | Some (Error error) -> raise error
    | None -> term_fragment session st ?expected ?default range in
  match candidates with
  | _ :: _ :: _ ->
      (match Alternatives.extent ~ends:(fun _ -> candidates) ~complete:elaborates ~bar:(is st "|") ~rest first with
       | Some e ->
           while st.consumed < e do advance st done;
           elaborated (fragment st first)
       | None ->
           (* Only this combination of outcomes has anything to report. *)
           let failed e = (match Hashtbl.find_opt trials (first, e) with
             | Some (Error error) when not (is st "|" e) || rest (e + 1) -> Some error
             | _ -> None) [@warning "-4"] in
           match List.find_map failed candidates with
           | Some error -> raise error
           | None -> elaborated (take_until session st (Sym "|" :: stops)))
  | _ -> term_fragment session st ?expected ?default (take_until session st (Sym "|" :: stops))

(** Declaration framing errors use the cursor; mathematical errors already
    carry the more precise offending syntax range. *)
let diagnose st action =
  try action () with Refusal.Refused {reason = message; _} ->
    raise (Rejected (Diagnostic.error ~code:Diagnostic.Parse_input ~phase:Diagnostic.Parsing (cursor st) message))

let parse_type_in session ?scope pending s =
  let st = state_of session ?scope ~pending s in
  diagnose st (fun () ->
      let ty = parse_ty session st in
      expect st Eof;
      to_type session (namer session (user_tyvars session ty [])) ty)

let parse_types_in session ?scope pending s =
  let st = state_of session ?scope ~pending s in
  diagnose st (fun () ->
      let rec atoms acc = if peek st = Eof then List.rev acc else atoms (parse_tyatom session st :: acc) in
      let tys = atoms [] in
      let name = namer session (List.fold_left (fun acc t -> user_tyvars session t acc) [] tys) in
      List.map (to_type session name) tys)

let read_term session ?scope ?(fixed = []) ?assumptions ?abbreviations ?expected s =
  let st = state_of session ?scope ?abbreviations ~avoid:fixed ?assumptions s in
  let names = Hashtbl.create 16 in
  st.bound <- List.map (fun variable ->
      if not (Signature.admits_term session.signature variable) then
        invalid_arg "fixed parameter belongs to a different signature";
      let name, ty = Syntax.destruct_variable variable in
      if Hashtbl.mem names name then invalid_arg ("duplicate fixed parameter " ^ name);
      Hashtbl.add names name ();
      name, of_type ty) fixed;
  diagnose st (fun () ->
      let expected = Option.map of_type expected in
      let pt = parse_term session st ?expected () in
      expect st Eof;
      (* A type variable the term leaves open is named apart from the
         fixed parameters' types too, as a local statement's are, so that
         a generic constant read on its own is not taken to be at them. *)
      let used = List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc) (abbreviation_types session st) st.bound in
      to_term session ~state:st (namer session (preterm_tyvars session pt used)) pt)

let read_local session ?scope ?(fixed = []) ?assumptions ?thesis ?(abbreviations = []) (claim : Proof_statement.t) range =
  let abbreviations = match thesis with None -> abbreviations | Some thesis ->
    ("thesis", thesis) :: ("case", thesis) :: List.filter (fun (name, _) -> name <> "thesis" && name <> "case") abbreviations in
  let st = state_of session ?scope ~abbreviations ~avoid:fixed ?assumptions range in
  diagnose st (fun () ->
    let inherited = List.map (fun v ->
        if not (Signature.admits_term session.signature v) then
          invalid_arg "Parse_terms.read_local: a fixed parameter of another signature";
        let name, ty = Syntax.destruct_variable v in name, of_type ty) fixed in
    let parameters = List.map (fun (name, annotation) ->
        let ty = match annotation with None -> fresh session () | Some range -> type_fragment session st Math_syntax.Type range in
        name, ty) claim.parameters in
    let names = List.map fst (parameters @ inherited) in
    if List.length names <> List.length (List.sort_uniq String.compare names) then
      refused range "local parameters must have fresh, distinct names";
    st.bound <- parameters @ inherited;
    let proposition (label, range) =
      label, term_fragment session st ~expected:(Ptycon ("prop", [])) ~default:false range in
    let premises = List.map proposition claim.assumptions in
    let conclusions = List.map proposition claim.conclusions in
    (* The claim is typed as a whole, as a statement is: a type one clause
       leaves open is settled by another before the dictionaries in scope
       are offered, so in [obtain V where P V and V ⊆ S] the type [S]
       gives [V] is not first taken from a dictionary of the scope at
       another type. *)
    List.iter (fun (_, pt) -> default_dictionaries session st pt) (premises @ conclusions);
    List.iter (fun (_, pt) -> take_type_defaults session pt) (premises @ conclusions);
    let used = List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc) (abbreviation_types session st) (parameters @ inherited) in
    let used = List.fold_left (fun used (_, body) -> preterm_tyvars session body used) used (premises @ conclusions) in
    let names = namer session used in
    let issued = ref [] in
    let names n = let name = names n in if not (List.mem name !issued) then issued := name :: !issued; name in
    let convert (label, body) = label, to_term session ~state:st names body in
    let premises = List.map convert premises and conclusions = List.map convert conclusions in
    let parameters = List.map (fun (name, ty) -> make_variable (name, to_type session names ty)) parameters in
    let whole = Syntax.make_conjunctions (List.map snd (premises @ conclusions)) in
    let implicit = (Statement.make ~fixed:(fixed @ parameters) whole).parameters in
    let issued = List.map make_type_variable !issued in
    let open_types = List.filter (fun ty -> Syntax.type_member ty issued)
        (term_type_variables (Syntax.make_iterated_forall (parameters, whole))) in
    Statement.{parameters; implicit_parameters = implicit; premises; conclusions; open_types})
