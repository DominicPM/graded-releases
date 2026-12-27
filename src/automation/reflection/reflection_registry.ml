[@@@warning "+4"]

open Kernel

type entry = {
  name : Ident.t;
  handler : string;
  carrier : simple_type;
  checker : term;
  interpretation : term;
  soundness : thm;
  terms : (string * term) list;
  facts : (string * thm) list;
  equations : thm list;
  origin : Source.range option;
  procedure : Reflective.t;
  bytes : int;
}

let refuse message = Refusal.refuse ("reflection interface: " ^ message)
let require condition message = if not condition then refuse message
let max_bytes = 16 * 1024 * 1024
let max_syntax = 100_000

let head = function
  | Type_application (symbol, _, _) -> symbol.stamp
  | Type_variable _ -> refuse "the carrier needs a type-constructor head"

let text ~limit kind value =
  require (value <> "" && String.length value <= limit)
    (kind ^ " must contain 1 to " ^ string_of_int limit ^ " bytes")

(* A bound on the expanded syntax also bounds subsequent structural
   comparisons of independently shared DAGs. Traversal uses an explicit work
   list, never a native recursive walk over user-supplied term depth. *)
type node = Term of term | Type of simple_type
let bounded control nodes =
  let count = ref 0 and strings = ref 0 and todo = ref [] in
  let add depth node =
    Search_control.step control;
    incr count;
    if depth > 128 || !count > max_syntax then
      Search_control.exceeded "reflection interface exceeds 100000 syntax nodes or depth 128";
    todo := (depth, node) :: !todo in
  let label value =
    let bytes = String.length value in
    if bytes > max_bytes - !strings then
      Search_control.exceeded "reflection evidence labels exceed 16 MiB";
    strings := !strings + bytes in
  List.iter (add 0) nodes;
  let rec drain () = match !todo with
    | [] -> ()
    | (depth, node) :: rest ->
        Search_control.step control;
        todo := rest;
        let add node = add (depth + 1) node in
        (match node with
         | Type (Type_variable name) -> label name
         | Type (Type_application (symbol, arguments, _)) ->
             label symbol.name; List.iter (fun ty -> add (Type ty)) arguments
         | Term (Variable { var_name = name; var_ty = ty; _ }) -> label name; add (Type ty)
         | Term (Constant (symbol, ty)) -> label symbol.name; add (Type ty)
         | Term (Application (left, right, _)) -> add (Term right); add (Term left)
         | Term (Abstraction (left, right, _)) -> add (Term right); add (Term (var_term left)));
        drain () in
  drain ();
  !count, !strings

let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  require (Signature.admits_type signature entry.carrier) "the carrier is foreign to this signature";
  List.iter (fun value -> Search_control.step control;
      require (Signature.admits_term signature value) "a term is foreign to this signature")
    (entry.checker :: entry.interpretation :: List.map snd entry.terms);
  List.iter (fun theorem -> Search_control.step control;
      require (Signature.admits signature theorem) "a fact is foreign to this signature")
    (entry.soundness :: List.map snd entry.facts @ entry.equations)

let entry ?control ?(equations = []) ?(definitions = []) signature ~name ~handler ~carrier ~checker ~interpretation ~soundness
    ~terms ~facts ?origin () =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let named = Ident.to_string name in
  text ~limit:4096 "name" named;
  text ~limit:200 "handler" handler;
  ignore (head carrier);
  let roles_left = ref Reflection_spec.max_roles in
  let count values = List.iter (fun _ ->
      Search_control.step control;
      require (!roles_left > 0)
        ("more than " ^ string_of_int Reflection_spec.max_roles ^ " vocabulary roles");
      decr roles_left) values in
  count terms; count facts;
  let equation_count = ref 0 in
  List.iter (fun _ -> Search_control.step control; incr equation_count;
      require (!equation_count <= 128) "more than 128 computation equations") equations;
  let roles kind values =
    let used = Hashtbl.create 16 in
    List.iter (fun (role, _) ->
        Search_control.step control;
        text ~limit:200 "role" role;
        require (not (Hashtbl.mem used role)) ("duplicate " ^ kind ^ " role " ^ role);
        Hashtbl.add used role ()) values in
  roles "term" terms; roles "fact" facts;
  let theorems = soundness :: List.map snd facts @ equations in
  List.iter (fun theorem ->
      require (context theorem = [] && hypotheses theorem = []) "facts must be closed without hypotheses") theorems;
  let nodes = Type carrier :: List.map (fun term -> Term term) (checker :: interpretation :: List.map snd terms)
    @ List.map (fun theorem -> Term (conclusion theorem)) theorems in
  let count, labels = bounded control nodes in
  List.iter (fun (_, value) ->
      require (free_variables value = []) "quotation terms must be closed") terms;
  let procedure = Reflective.create ~equations ~definitions ~signature ~checker ~interpretation ~soundness () in
  let exported = List.fold_left (fun count (_, theorems) -> count + List.length theorems) 0 definitions in
  let strings = String.length named + String.length handler
    + List.fold_left (fun size (role, _) -> size + String.length role) 0 terms
    + List.fold_left (fun size (role, _) -> size + String.length role) 0 facts in
  let entry = {name; handler; carrier; checker; interpretation; soundness; terms; facts; equations; origin; procedure;
               bytes = 256 + strings + labels + 64 * (count + exported)} in
  if entry.bytes > max_bytes then
    Search_control.exceeded "reflection metadata exceeds its 16 MiB registry reservation";
  validate ~control signature entry;
  entry

let procedure entry = entry.procedure
let term entry role = match List.assoc_opt role entry.terms with
  | Some term -> term | None -> refuse ("missing term role " ^ role)
let fact entry role = match List.assoc_opt role entry.facts with
  | Some fact -> fact | None -> refuse ("missing fact role " ^ role)

module Names = Map.Make (String)
module Slots = Map.Make (struct type t = string * int let compare = Stdlib.compare end)
type t = { names : entry Names.t; slots : entry list Slots.t; bytes : int }
let empty = {names = Names.empty; slots = Slots.empty; bytes = 0}
let entries state = List.map snd (Names.bindings state.names)
let find state name = Names.find_opt (Ident.to_string name) state.names
let reserved_bytes state = state.bytes
let sources state = Names.fold (fun _ entry found ->
    Work_budget.step ();
    match entry.origin with None -> found | Some origin -> origin.source :: found) state.names []

let same left right =
  left == right || (left.handler = right.handler && type_equal left.carrier right.carrier
    && term_equal left.checker right.checker && term_equal left.interpretation right.interpretation
    && Judgement.equal left.soundness right.soundness
    && List.equal (fun (a, x) (b, y) -> a = b && term_equal x y) left.terms right.terms
    && List.equal (fun (a, x) (b, y) -> a = b && Judgement.equal x y) left.facts right.facts
    && List.equal Judgement.equal left.equations right.equations)

(* Scheme tags keep identically named variables in independent interfaces
   apart. Constraints retain original type nodes: overlap admission does not
   build a most-general type instance or expand substituted type trees. *)
module Carrier_variables = Map.Make (struct
  type t = int * string
  let compare (side, name) (other, value) =
    match Int.compare side other with 0 -> String.compare name value | order -> order
end)

let carrier_hash ty = term_hash (make_variable ("reflection_carrier", ty))
(* Memoisation identifies original DAG nodes physically. Calling structural
   type equality here would itself perform unpolled work on shared types. *)
let tagged_type_equal (side, ty) (other, value) = side = other && ty == value
let tagged_type_hash (side, ty) = Hashtbl.hash (side, carrier_hash ty)
module Carrier_nodes = Hashtbl.Make (struct
  type t = int * simple_type
  let equal = tagged_type_equal
  let hash = tagged_type_hash
end)
module Carrier_pairs = Hashtbl.Make (struct
  type t = (int * simple_type) * (int * simple_type)
  let equal (left, right) (first, second) = tagged_type_equal left first && tagged_type_equal right second
  let hash (left, right) = Hashtbl.hash (tagged_type_hash left, tagged_type_hash right)
end)

exception Incompatible_carriers

let unify_carriers control ~both_flexible left right =
  let remaining = ref max_syntax and bindings = ref Carrier_variables.empty and ordered = ref [] in
  let step () =
    Search_control.step control;
    if !remaining = 0 then
      Search_control.exceeded "reflection carrier comparison exceeds its bounded work allowance";
    decr remaining in
  let resolve value =
    let rec follow path ((side, ty) as value) =
      step ();
      match ty with
      | Type_variable name ->
          let key = side, name in
          (match Carrier_variables.find_opt key !bindings with
           | Some following -> follow (key :: path) following
           | None -> value, path)
      | Type_application _ -> value, path in
    let resolved, path = follow [] value in
    List.iter (fun key -> step (); bindings := Carrier_variables.add key resolved !bindings) path;
    resolved in
  let occurs key value =
    let seen = Carrier_nodes.create 16 in
    let rec visit = function
      | [] -> false
      | current :: rest ->
          step ();
          let ((side, ty) as current) = resolve current in
          match ty with
          | Type_variable name -> (side, name) = key || visit rest
          | Type_application (_, arguments, _) ->
              if Carrier_nodes.mem seen current then visit rest else begin
                Carrier_nodes.add seen current ();
                visit (List.fold_left (fun rest argument -> step (); (side, argument) :: rest) rest arguments)
              end in
    visit [value] in
  let bind ((side, _) as variable) name value =
    let key = side, name in
    (match snd value with
     | Type_variable _ -> ()
     | Type_application _ -> if occurs key value then raise Incompatible_carriers);
    bindings := Carrier_variables.add key value !bindings;
    if not both_flexible then ordered := variable :: !ordered in
  let seen = Carrier_pairs.create 16 in
  let arguments side xs other ys rest =
    let rec collect found xs ys =
      step ();
      match xs, ys with
      | [], [] -> found
      | x :: xs, y :: ys -> collect (((side, x), (other, y)) :: found) xs ys
      | _ -> raise Incompatible_carriers in
    List.fold_left (fun rest pair -> step (); pair :: rest) rest (collect [] xs ys) in
  let rec solve = function
    | [] -> ()
    | (left, right) :: rest ->
        step ();
        let ((side, ty) as left) = resolve left and ((other, value) as right) = resolve right in
        (* Any other pairing has incompatible carriers. *)
        match[@warning "-4"] ty, value with
        | Type_variable name, Type_variable variable when side = other && name = variable -> solve rest
        | Type_variable name, _ when side = 0 || both_flexible -> bind left name right; solve rest
        | _, Type_variable name when other = 0 || both_flexible -> bind right name left; solve rest
        | Type_application (symbol, xs, _), Type_application (head, ys, _) when symbol.stamp = head.stamp ->
            if Carrier_pairs.mem seen (left, right) then solve rest else begin
              Carrier_pairs.add seen (left, right) ();
              solve (arguments side xs other ys rest)
            end
        | _ -> raise Incompatible_carriers in
  try
    solve [((0, left), (1, right))];
    if both_flexible then Some [] else Some (List.map (fun variable ->
        step ();
        let side, replacement = resolve variable in
        require (side = 1) "carrier matching escaped its actual type scope";
        replacement, to_type_variable (snd variable)) !ordered)
  with Incompatible_carriers -> None

let add_slot entry slots =
  let key = entry.handler, head entry.carrier in
  let previous = Option.value ~default:[] (Slots.find_opt key slots) in
  Slots.add key (entry :: previous) slots

let register ?control state entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let name = Ident.to_string entry.name in
  match Names.find_opt name state.names with
  | Some previous when same previous entry -> state
  | Some _ -> refuse ("conflicting evidence for " ^ name)
  | None ->
      if entry.bytes > max_bytes - state.bytes then
        Search_control.exceeded "reflection metadata exceeds its 16 MiB registry reservation";
      let slot = entry.handler, head entry.carrier in
      List.iter (fun previous ->
          Search_control.step control;
          require (Option.is_none (unify_carriers control ~both_flexible:true previous.carrier entry.carrier))
            "the handler has overlapping carrier interfaces")
        (Option.value ~default:[] (Slots.find_opt slot state.slots));
      {names = Names.add name entry state.names; slots = add_slot entry state.slots; bytes = state.bytes + entry.bytes}

let select ?control state ~handler carrier =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  match carrier with
  | Type_variable _ -> None
  | Type_application (symbol, _, _) ->
      match Slots.find_opt (handler, symbol.stamp) state.slots with
      | None -> None
      | Some candidates ->
          ignore (bounded control [Type carrier]);
          List.fold_left (fun selected entry ->
              Search_control.step control;
              match unify_carriers control ~both_flexible:false entry.carrier carrier with
              | None -> selected
              | Some substitution ->
                  require (Option.is_none selected) "ambiguous instantiated carrier interfaces";
                  Some (entry, substitution)) None candidates

let merge ?control states =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let states = List.filter (fun state -> not (Names.is_empty state.names)) states in
  match states with
  | [] -> empty
  | first :: rest when List.for_all (( == ) first) rest -> first
  | _ ->
      let entries = Context_merge.named ~kind:"reflection interface"
          ~key:(fun entry -> Ident.to_string entry.name) ~equal:same (List.map entries states) in
      List.fold_left (register ~control) empty entries

let difference left right =
  if left == right then empty else if Names.is_empty right.names then left else
  let control = Search_control.start Search_control.default in
  Search_control.observe control @@ fun () ->
  let names = Names.filter (fun name _ ->
      Search_control.step control; not (Names.mem name right.names)) left.names in
  Names.fold (fun _ entry state -> register ~control state entry) names empty

let same_names left right = List.equal String.equal (List.map fst (Names.bindings left.names)) (List.map fst (Names.bindings right.names))

let map_origins relocate state =
  let changed = ref false in
  let names = Names.map (fun entry -> Work_budget.step (); match entry.origin with
      | None -> entry
      | Some origin ->
          let mapped = relocate origin in
          if mapped == origin then entry else (changed := true; {entry with origin = Some mapped})) state.names in
  if not !changed then state else
  {state with names; slots = Names.fold (fun _ entry slots -> add_slot entry slots) names Slots.empty}
