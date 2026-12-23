[@@@warning "+4"]

(** The call matrix of a recursive definition and the lexicographic orders
    it admits; see the interface. *)

open Kernel
open Syntax
open Conversion

type relation = Less | Equal | Unknown

type matrix = {
  positions : (string * simple_type) list;
  calls : Recursive_expression.call list;
  entries : relation array array;
}

(** The guards that take a value apart: [l = c fields] with [c] a
    registered constructor, each with the fields that are recursive, of
    the value's own type, and those that are nested arguments, with their
    nestings at the value's type. *)
let decompositions environment (call : Recursive_expression.call) =
  let datatypes = Environment.datatypes environment in
  List.filter_map (fun guard ->
      if not (is_equation guard) then None
      else
        let value, shape = destruct_equation guard in
        (* Only a constructor application has subterms. *)
        match[@warning "-4"] strip_applications shape with
        | Constant (symbol, _), fields when Datatype_registry.is_constructor datatypes symbol.name ->
            let datatype = Datatype_registry.datatype_of_constructor datatypes (Ident.of_string symbol.name) in
            let constructor = Internal_error.expected "the constructor in its datatype"
                (List.find_opt (fun (constructor : Datatype_registry.constructor) ->
                     fst (destruct_constant constructor.constant) = symbol.name) datatype.constructors) in
            if List.length fields <> List.length constructor.arguments then None
            else
              let types = type_match datatype.ty (type_of value) [] in
              let recursive = List.concat (List.map2 (fun argument field -> match argument with
                  | Datatype_registry.Rec -> [ field ]
                  | Nested _ | Field _ -> []) constructor.arguments fields) in
              let nested = List.concat (List.map2 (fun argument field -> match argument with
                  | Datatype_registry.Nested nesting -> [ field, Datatype_registry.instantiate_nesting types nesting ]
                  | Rec | Field _ -> []) constructor.arguments fields) in
              Some (value, shape, recursive, nested)
        | _ -> None) call.guards

(** The term the case analysis knows a term to be: a constructor
    application it took apart becomes the value it took apart, inside out,
    so that a rebuilt argument is recognised as the input's own. *)
let rec canonical decompositions term =
  let head, arguments = strip_applications term in
  let term = if arguments = [] then term else make_applications (head, List.map (canonical decompositions) arguments) in
  match List.find_opt (fun (_, shape, _, _) -> alpha_equal shape term) decompositions with
  | Some (value, _, _, _) -> canonical decompositions value
  | None -> term

let known environment call assumed term =
  let decompositions = decompositions environment call in
  (* Every decomposition is read from a guard the call assumes. *)
  let guard value shape = Internal_error.expected "the guard of a decomposition"
      (List.find_opt (fun theorem -> alpha_equal (conclusion theorem) (make_equation (value, shape))) assumed) in
  let rec go term =
    let head, arguments = strip_applications term in
    let proof = List.fold_left (fun proof argument -> application_congruence proof (go argument)) (reflexive head) arguments in
    let rebuilt = right_side (conclusion proof) in
    match List.find_opt (fun (_, shape, _, _) -> alpha_equal shape rebuilt) decompositions with
    | Some (value, shape, _, _) -> transitivity proof (transitivity (sym (guard value shape)) (go value))
    | None -> proof in
  go term

(** The values strictly inside [projection], each with the value it is a
    recursive field of: the recursive fields of its decomposition, and
    theirs in turn. The guards come outermost first, so one pass in order
    reaches every depth. *)
let inside decompositions projection =
  List.fold_left (fun (known, below) (value, _, recursive, _) ->
      if List.exists (alpha_equal value) known then known @ recursive, below @ List.map (fun field -> field, value) recursive
      else known, below) ([ projection ], []) decompositions
  |> snd

(** The steps from a value inside [projection] up to it. *)
let rec ascent below projection value =
  if alpha_equal value projection then []
  else
    match List.find_opt (fun (child, _) -> alpha_equal child value) below with
    | Some (_, parent) -> (value, parent) :: ascent below projection parent
    | None -> Internal_error.violated "a value outside the argument"

let membership_facts environment assumed =
  match List.filter (fun law -> Option.is_some (as_implication (snd (strip_forall (conclusion law)))))
          (Environment.recursion_laws environment) with
  | [] -> []
  | laws ->
      (* A law reads a value by its shape, as [(t, v) ∈ zip ts us], where a
         guard names it, as [p ∈ zip ts us] with [p = (t, v)]: the guards
         are also stated with the variables they take apart replaced, to a
         fixed point, by the shapes, and each law is applied to each guard
         it matches, at the guard's types, as the search does not
         instantiate a law's type variables. *)
      let decompositions = List.fold_left (fun found guard ->
          let statement = conclusion guard in
          if is_equation statement && is_variable (left_side statement)
             && not (List.exists (fun other -> alpha_equal (left_side (conclusion other)) (left_side statement)) found)
          then found @ [ guard ] else found) [] assumed in
      let rec shaped rounds fact =
        let rewritten = substitution_rule decompositions fact in
        if rounds = 0 || alpha_equal (conclusion rewritten) (conclusion fact) then fact else shaped (rounds - 1) rewritten in
      let others = List.filter (fun guard -> not (List.memq guard decompositions)) assumed in
      let rewritten = if decompositions = [] then [] else
          List.filter_map (fun fact ->
              let rewritten = shaped (List.length decompositions) fact in
              if alpha_equal (conclusion rewritten) (conclusion fact) then None else Some rewritten) others in
      let guards = rewritten @ List.filter (fun guard -> not (is_equation (conclusion guard))) others in
      let applied = List.concat_map (fun law ->
          List.filter_map (fun guard ->
              match Rewrite.match_mp law guard with
              | consequence -> Some consequence
              | exception (Refusal.Refused _ | Matching.Match_miss _) -> None) guards) laws in
      (* A consequence may name a further operation's result, as [t ∈
         reverse l] in [t ∈ reverse l ∨ t ∈ r] does: each law is also
         instantiated at the memberships the consequences state, alone or
         as parts of conjunctions and disjunctions, as [t ∈ reverse l ⇒ t ∈
         l], for the search to apply in each case, a few rounds deep. *)
      let rec atoms statement =
        if is_disjunction statement then List.concat_map atoms (strip_disjunctions statement)
        else if is_conjunction statement then List.concat_map atoms (strip_conjunctions statement)
        else [ statement ] in
      let instances atom = List.filter_map (fun law ->
          match Rewrite.match_mp law (assumption atom) with
          | consequence -> Some (Logic.discharge atom consequence)
          | exception (Refusal.Refused _ | Matching.Match_miss _) -> None) laws in
      let rec chained rounds known found frontier =
        if rounds = 0 || frontier = [] then found
        else
          let instantiated = List.concat_map instances frontier in
          let fresh = List.fold_left (fun fresh atom ->
              if List.exists (alpha_equal atom) (known @ fresh) then fresh else fresh @ [ atom ]) []
              (List.concat_map (fun fact -> atoms (snd (destruct_implication (conclusion fact)))) instantiated) in
          chained (rounds - 1) (known @ fresh) (found @ instantiated) fresh in
      let consequences = List.concat_map (fun fact -> atoms (conclusion fact)) applied in
      let guarded = List.map conclusion guards in
      let frontier = List.fold_left (fun fresh atom ->
          if List.exists (alpha_equal atom) (guarded @ fresh) then fresh else fresh @ [ atom ]) [] consequences in
      (* Only the laws' instances: a law left universal is chained
         backwards by the search through every operation it names, as
         [t ∈ l] from [t ∈ reverse l], from [t ∈ reverse (reverse l)], and
         so on, which explodes where no law reaches the source. *)
      rewritten @ applied @ chained 3 (guarded @ frontier) [] frontier

(** [Γ ⊢ member component field] by the call's guards [Γ] together, read
    with the access paths of the values they take apart and the membership
    laws registered [[recursion]], such as [(a, b) ∈ zip xs ys ⇒ a ∈ xs ∧ b
    ∈ ys], when [component] is read from a value they mention: the value
    itself, or a projection of an element, as [snd p] with [p ∈ field]. *)
let membership (call : Recursive_expression.call) ~assumed ~facts component (field, (nesting : Datatype_registry.nesting)) =
  if not (List.exists (fun variable -> List.exists (is_free_in variable) call.guards) (free_variables component)) then None else
  match Container_proof.derive (reflexive component :: assumed @ Subterm.projections nesting.paths assumed
                                @ Lazy.force facts)
          (Subterm.membership (type_of component) nesting component field) with
  | member -> Some member
  | exception Refusal.Refused _ -> None

(** Whether [component] is stored in a nested argument [field]: reached
    from it by an access path, or a member of it by one of the call's
    guards, or by the guards together: an element of a map over a value
    stored in it, such as [q] with [q ∈ fst p] and [p ∈ field], or a field
    of such an element taken apart. *)
let stored_in (call : Recursive_expression.call) ~assumed ~facts component (field, (nesting : Datatype_registry.nesting)) =
  (match Datatype_registry.path nesting ~field component with Some (_ :: _) -> true | Some [] | None -> false)
  || List.exists (alpha_equal (Subterm.membership (type_of component) nesting component field)) call.guards
  || Option.is_some (membership call ~assumed ~facts component (field, nesting))

(** Whether [component] is stored in one of the [nested] arguments of a
    constructor, which one the guards do not say: an element of the
    concatenation of two of them, by a membership law concluding a
    disjunction. A constructor's subterms are those of all its arguments,
    so its subterm relation needs no more. *)
let stored_among (call : Recursive_expression.call) ~assumed ~facts component nested =
  match nested with
  | [] | [ _ ] -> false
  | _ ->
      List.exists (fun variable -> List.exists (is_free_in variable) call.guards) (free_variables component)
      &&
      let paths = List.concat_map (fun (_, (nesting : Datatype_registry.nesting)) -> nesting.paths) nested in
      let stored = make_disjunctions (List.map (fun (field, nesting) ->
          Subterm.membership (type_of component) nesting component field) nested) in
      match Container_proof.derive (reflexive component :: assumed @ Subterm.projections paths assumed @ Lazy.force facts)
              stored with
      | _ -> true
      | exception Refusal.Refused _ -> false

(* The guards' decompositions are read once for a comparison, and the
   membership facts, which apply every registered law to every guard, at
   most once for a descent, whichever nested fields it tries. *)
let descent_in environment (call : Recursive_expression.call) decompositions component projection =
  let assumed = List.map assumption call.guards in
  let facts = lazy (membership_facts environment assumed) in
  let stored_in = stored_in call ~assumed ~facts and stored_among = stored_among call ~assumed ~facts in
  let component = canonical decompositions component in
  let below = inside decompositions projection in
  let known value = alpha_equal value projection || List.exists (fun (child, _) -> alpha_equal child value) below in
  if alpha_equal component projection then None
  else if List.exists (fun (child, _) -> alpha_equal child component) below then Some (ascent below projection component)
  else
    List.find_map (fun (value, _, _, nested) ->
        if known value && (List.exists (stored_in component) nested || stored_among component nested)
        then Some ((component, value) :: ascent below projection value) else None) decompositions

let descent environment call component projection = descent_in environment call (decompositions environment call) component projection

let compare environment component projection call =
  let decompositions = decompositions environment call in
  if alpha_equal (canonical decompositions component) projection then Equal
  else if Option.is_some (descent_in environment call decompositions component projection) then Less
  else Unknown

let matrix environment ~tuple analysis =
  let module T = (val tuple : Tuple.S) in
  let positions = Well_founded_definition.positions analysis in
  let count = List.length positions in
  let calls = Well_founded_definition.calls analysis in
  let component (call : Recursive_expression.call) index =
    right_side (conclusion (T.projection_conversion (T.project count index call.argument))) in
  let entries = Array.of_list (List.map (fun call ->
      Array.of_list (List.mapi (fun index (_, projection) ->
          compare environment (component call index) projection call) positions)) calls) in
  { positions = List.map (fun (name, projection) -> name, type_of projection) positions; calls; entries }

let select ?(admissible = fun _ -> true) matrix =
  let width = List.length matrix.positions in
  let rec choose remaining chosen =
    if remaining = [] then Some (List.rev chosen)
    else
      let qualifies position =
        admissible position && not (List.mem position chosen)
        && List.for_all (fun row -> matrix.entries.(row).(position) <> Unknown) remaining
        && List.exists (fun row -> matrix.entries.(row).(position) = Less) remaining in
      match List.find_opt qualifies (List.init width Fun.id) with
      | None -> None
      | Some position ->
          choose (List.filter (fun row -> matrix.entries.(row).(position) <> Less) remaining) (position :: chosen) in
  choose (List.init (Array.length matrix.entries) Fun.id) []

(* The number of characters of a UTF-8 string, for aligning columns. *)
let display_width text =
  let count = ref 0 in
  String.iter (fun character -> if Char.code character land 0xC0 <> 0x80 then incr count) text;
  !count

let explain matrix =
  let symbol = function Less -> "<" | Equal -> "=" | Unknown -> "?" in
  let labels = List.mapi (fun index _ -> "call " ^ string_of_int (index + 1)) matrix.calls in
  let label_width = List.fold_left (fun width label -> max width (display_width label)) 0 labels in
  let pad width text = text ^ String.make (max 0 (width - display_width text)) ' ' in
  let widths = List.map (fun (name, _) -> max 1 (display_width name)) matrix.positions in
  let row label cells = "  " ^ pad label_width label ^ String.concat "" (List.map2 (fun width cell -> "  " ^ pad width cell) widths cells) in
  let header = row "" (List.map fst matrix.positions) in
  let rows = List.mapi (fun index label ->
      row label (Array.to_list (Array.map symbol matrix.entries.(index)))) labels in
  let rec trailing line =
    let length = String.length line in
    if length > 0 && line.[length - 1] = ' ' then trailing (String.sub line 0 (length - 1)) else line in
  String.concat "\n" (List.map trailing (header :: rows) @ [ "  (< smaller, = unchanged, ? unknown)" ])
