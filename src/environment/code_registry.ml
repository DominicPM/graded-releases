[@@@warning "+4"]

open Kernel

type kind = Plain | Structural | Well_founded of thm | Corecursive of thm list
type origin = Declaration | Code_equations
type entry = {
  symbol : constant symbol;
  constant : term;
  presentation : Match_spec.t;
  equations : thm;
  kind : kind;
  witnesses : thm list;
  origin : origin;
  oracle : bool;
}

let copatterns = function Corecursive theorems -> theorems | Plain | Structural | Well_founded _ -> []
let induction = function Well_founded theorem -> [theorem] | Plain | Structural | Corecursive _ -> []

let validate signature entry =
  let refuse message = Refusal.refuse ("code registry: " ^ message) in
  if not (Signature.admits_term signature entry.constant) then refuse "foreign declaration";
  let symbol = constant_symbol signature (Ident.to_string entry.presentation.name) in
  if not (symbol_equal symbol entry.symbol) then refuse "declaration identity mismatch";
  if not (type_equal (type_of entry.constant) entry.presentation.signature) then refuse "presentation type mismatch";
  List.iter (fun theorem ->
      if not (Signature.admits signature theorem) then refuse "foreign equation or witness")
    (entry.equations :: entry.witnesses @ copatterns entry.kind @ induction entry.kind);
  if not (List.is_empty (hypotheses entry.equations)) then refuse "equations have undischarged hypotheses";
  if not (List.is_empty (context entry.equations)) then refuse "equations have a nonempty context";
  List.iter (fun theorem ->
      if not (List.is_empty (hypotheses theorem) && List.is_empty (context theorem)) then
        refuse "the functional induction principle is not closed")
    (induction entry.kind);
  (* Only a constant head can be the function. *)
  let[@warning "-4"] headed term = match fst (Syntax.strip_applications term) with
    | Constant (head, _) -> symbol_equal symbol head
    | _ -> false in
  let rec equation proposition =
    if Syntax.is_forall proposition then equation (snd (Syntax.destruct_forall proposition))
    else if Syntax.is_conjunction proposition then (
      let left, right = Syntax.destruct_conjunction proposition in equation left; equation right)
    else if Syntax.is_implication proposition then equation (snd (Syntax.destruct_implication proposition))
    else if Syntax.is_equation proposition then
      (if not (headed (Syntax.left_side proposition)) then refuse "an equation has a different head")
    else refuse "expected defining equations" in
  equation (conclusion entry.equations);
  let rec observation proposition =
    if Syntax.is_forall proposition then observation (snd (Syntax.destruct_forall proposition))
    else if Syntax.is_implication proposition then observation (snd (Syntax.destruct_implication proposition))
    else if Syntax.is_equation proposition then
      (* Anything else does not observe the function. *)
      match[@warning "-4"] Syntax.strip_applications (Syntax.left_side proposition) with
      | Constant _, observed :: _ when headed observed -> ()
      | _ -> refuse "a copattern equation does not observe the function"
    else refuse "expected copattern equations" in
  List.iter (fun theorem ->
      if not (List.is_empty (hypotheses theorem)) then refuse "copattern equations have undischarged hypotheses";
      if not (List.is_empty (context theorem)) then refuse "copattern equations have a nonempty context";
      observation (conclusion theorem))
    (copatterns entry.kind);
  List.iter (fun (clause : Match_spec.clause) ->
      List.iter (fun term -> if not (Signature.admits_term signature term) then refuse "foreign presentation term")
        (clause.body :: Option.to_list clause.guard @ List.concat_map Match_spec.terms clause.arguments))
    entry.presentation.clauses

let make ?(origin = Declaration) ?(oracle = false) signature ~presentation ~equations ~kind ~witnesses =
  let name = Ident.to_string presentation.Match_spec.name in
  let entry = {symbol = constant_symbol signature name;
    constant = Kernel.make_constant_at_type signature (name, presentation.signature);
    presentation; equations; kind; witnesses; origin; oracle} in
  validate signature entry;
  entry

type instance = {instance_symbol : constant symbol; call : term; instance_equations : thm}

let make_instance signature ~call ~equations =
  let refuse message = Refusal.refuse ("code registry: " ^ message) in
  let[@warning "-4"] symbol = match fst (Syntax.strip_applications call) with
    | Constant (symbol, _) -> symbol
    | _ -> refuse "an instance presentation is not of a constant" in
  if not (Signature.admits_term signature call) then refuse "foreign declaration";
  if not (List.is_empty (free_variables call)) then refuse "the dictionaries of an instance presentation are not closed";
  if not (Signature.admits signature equations) then refuse "foreign equation";
  if not (List.is_empty (hypotheses equations)) then refuse "equations have undischarged hypotheses";
  if not (List.is_empty (context equations)) then refuse "equations have a nonempty context";
  let rec equation proposition =
    if Syntax.is_forall proposition then equation (snd (Syntax.destruct_forall proposition))
    else if Syntax.is_conjunction proposition then (
      let left, right = Syntax.destruct_conjunction proposition in equation left; equation right)
    else if Syntax.is_equation proposition then
      let rec applies term = term_equal term call || (Syntax.is_application term && applies (fst (Syntax.destruct_application term))) in
      (if term_equal (Syntax.left_side proposition) call || not (applies (Syntax.left_side proposition)) then
         refuse "an equation does not apply the instance to arguments")
    else refuse "expected unconditional equations" in
  equation (conclusion equations);
  {instance_symbol = symbol; call; instance_equations = equations}

(* Keyed by stamp, which is unique to a declaration, so that registries
   holding the same symbols have one shape and a join passes over what its
   registries share. The stamp orders nothing a client reads: entries are
   listed, and conflicts refused, in the order of {!Kernel.symbol_compare}. *)
module Symbols = Canonical_map.Make (struct type t = constant symbol let index (symbol : t) = symbol.stamp end)
type t = {presentations : entry Symbols.t; instances : instance list Symbols.t}
let empty = {presentations = Symbols.empty; instances = Symbols.empty}
let entries state =
  List.sort (fun left right -> symbol_compare left.symbol right.symbol)
    (Symbols.fold (fun _ entry entries -> entry :: entries) state.presentations [])
let find state symbol = Symbols.find_opt symbol state.presentations
let instances state symbol = Option.value ~default:[] (Symbols.find_opt symbol state.instances)
let same left right =
  let kind left right = match left, right with
    | Corecursive left, Corecursive right -> List.equal (fun a b -> Syntax.compare_thm a b = 0) left right
    | Well_founded left, Well_founded right -> Syntax.compare_thm left right = 0
    | Plain, Plain | Structural, Structural -> true
    | (Plain | Structural | Well_founded _ | Corecursive _), _ -> false in
  left.origin = right.origin && left.oracle = right.oracle && kind left.kind right.kind && Syntax.compare_thm left.equations right.equations = 0
  && type_equal left.presentation.signature right.presentation.signature
  && List.equal (fun a b -> String.equal (Ident.to_string a) (Ident.to_string b)) left.presentation.context right.presentation.context
  && List.equal (fun (a : Match_spec.clause) (b : Match_spec.clause) ->
      List.equal Match_spec.equal a.arguments b.arguments
      && Option.equal term_equal a.guard b.guard && term_equal a.body b.body)
       left.presentation.clauses right.presentation.clauses
  && List.equal (fun a b -> Syntax.compare_thm a b = 0) left.witnesses right.witnesses
(* Of two entries at one constant, the one kept: code equations replace a
   declaration's presentation, and otherwise only one entry may be held. An
   oracle stays one whatever equations present it. *)
let prevailing previous entry =
  if previous == entry || same previous entry then Some previous
  else match previous.origin, entry.origin with
    | Declaration, Code_equations -> Some (if previous.oracle then {entry with oracle = true} else entry)
    | Code_equations, Declaration -> Some (if entry.oracle then {previous with oracle = true} else previous)
    | Declaration, Declaration | Code_equations, Code_equations -> None

let register state entry = match find state entry.symbol with
  | None -> {state with presentations = Symbols.add entry.symbol entry state.presentations}
  | Some previous ->
      match prevailing previous entry with
      | Some kept when kept == previous -> state
      | Some kept -> {state with presentations = Symbols.add entry.symbol kept state.presentations}
      | None -> Refusal.refuse ("code registry: conflicting presentations for " ^ entry.symbol.name)

(* Instance code equations at one dictionary prefix are one presentation:
   the same equations coalesce, and different ones conflict, for which the
   join is [None]. *)
let join_instances held added =
  List.fold_left (fun held (instance : instance) ->
      Option.bind held (fun held ->
          match List.find_opt (fun (previous : instance) -> term_equal previous.call instance.call) held with
          | None -> Some (held @ [instance])
          | Some previous when previous == instance
                               || Syntax.compare_thm previous.instance_equations instance.instance_equations = 0 ->
              Some held
          | Some _ -> None)) (Some held) added

let register_instance state instance =
  let held = instances state instance.instance_symbol in
  match join_instances held [instance] with
  | None -> Refusal.refuse ("code registry: conflicting instance presentations for " ^ instance.instance_symbol.name)
  | Some joined when joined == held -> state
  | Some joined -> {state with instances = Symbols.add instance.instance_symbol joined state.instances}

let code_equations state symbol = match find state symbol with
  | Some {origin = Code_equations; equations; _} -> Some equations
  | Some {origin = Declaration; _} | None -> None
(* As registering every state's entries in turn, and then its instance
   code equations: the first state's entry is kept for a symbol several
   register, and the first conflict refused is the least symbol of the first
   state to conflict, among its presentations and then among its instance
   code equations. A state physically equal to one joined already adds
   nothing. Where the join so far holds the next state's very entries and
   instances, the join is unchanged; where the next state holds those of the
   join so far, each instance list extending the join's, as an import's
   registry holds those of what it imported, the join is that state, as it
   is. Otherwise the joined maps share what the union leaves unchanged, and
   the union offers each pair of entries once, in an order that does not
   decide which conflict is refused. *)
let merge states =
  let distinct = List.rev (List.fold_left (fun distinct state ->
      if List.memq state distinct then distinct else state :: distinct) [] states) in
  let presentations_within small large =
    Symbols.includes (fun _ held entry -> held == entry) large.presentations small.presentations in
  (* Joining [later] into [result] leaves [result] unchanged. *)
  let absorbs result later =
    presentations_within later result
    && Symbols.includes (fun _ held added -> List.for_all (fun instance -> List.memq instance held) added)
      result.instances later.instances in
  (* Joining [later] into [result] gives [later]'s entries and instances in
     [later]'s order: each of [result]'s instance lists begins [later]'s. *)
  let rec begins earlier later = match earlier, later with
    | [], _ -> true
    | first :: earlier, held :: later -> first == held && begins earlier later
    | _ :: _, [] -> false in
  let extends later result =
    presentations_within result later
    && Symbols.includes (fun _ held earlier -> begins earlier held) later.instances result.instances in
  let refuse_least message = function
    | [] -> ()
    | conflicts -> Refusal.refuse (message ^ (List.hd (List.sort symbol_compare conflicts)).name) in
  match distinct with
  | [] -> empty
  | first :: rest ->
      List.fold_left (fun result state ->
          if absorbs result state then result else if extends state result then state else
          let conflicts = ref [] in
          let presentations = Symbols.union (fun symbol previous entry ->
              match prevailing previous entry with
              | Some kept -> kept
              | None -> conflicts := symbol :: !conflicts; previous) result.presentations state.presentations in
          refuse_least "code registry: conflicting presentations for " !conflicts;
          let instances = Symbols.union (fun symbol held added ->
              match join_instances held added with
              | Some joined -> joined
              | None -> conflicts := symbol :: !conflicts; held) result.instances state.instances in
          refuse_least "code registry: conflicting instance presentations for " !conflicts;
          {presentations; instances}) first rest
