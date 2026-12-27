[@@@warning "+4"]

open Kernel

type bindings = { terms : (string * term) list; facts : (string * thm) list }

type registration = {
  name : Ident.t;
  type_class : Ident.t option;
  handler : string;
  terms : (string * term) list;
  facts : (string * thm) list;
}

(* Every term closed and admitted, and every fact a closed, admitted fact
   without hypotheses, each role named once. *)
let check_vocabulary signature ~owner ~terms ~facts =
  let distinct kind roles =
    if List.length (List.sort_uniq String.compare roles) <> List.length roles then
      Refusal.refuse (owner ^ ": a role has two " ^ kind) in
  distinct "terms" (List.map fst terms);
  distinct "facts" (List.map fst facts);
  List.iter (fun (role, value) ->
      if free_variables value <> [] || not (Signature.admits_term signature value) then
        Refusal.refuse (owner ^ ": the term for " ^ role ^ " is not closed in this signature")) terms;
  List.iter (fun (role, theorem) ->
      if context theorem <> [] || hypotheses theorem <> [] || not (Signature.admits signature theorem) then
        Refusal.refuse (owner ^ ": the fact for " ^ role ^ " is not a closed checked fact in this signature")) facts

let registration signature ~name ~type_class ~handler ~terms ~facts =
  check_vocabulary signature ~owner:("derivation " ^ Ident.to_string name) ~terms ~facts;
  { name; type_class; handler; terms; facts }

let term registration role =
  match List.assoc_opt role registration.terms with
  | Some value -> value
  | None -> Refusal.refuse ("derivation " ^ Ident.to_string registration.name ^ " binds nothing to " ^ role)

let fact registration role =
  match List.assoc_opt role registration.facts with
  | Some value -> value
  | None -> Refusal.refuse ("derivation " ^ Ident.to_string registration.name ^ " has no fact for " ^ role)

let instance_role = "instance"

let conditional ~parameters ~condition = parameters <> [] || not (alpha_equal condition Syntax.truth_term)

type opened = {
  parameters : term list;
  condition : term;
  opened_terms : (string * term) list;
  opened_facts : (string * thm) list;
}

let opened registration =
  let parameters, condition = Syntax.strip_abstractions (term registration instance_role) in
  let at term = Matching.beta_norm (Syntax.make_applications (term, parameters)) in
  { parameters; condition;
    opened_terms = List.filter_map (fun (role, term) -> if role = instance_role then None else Some (role, at term))
        registration.terms;
    opened_facts = registration.facts }

type result = {
  derivation : Ident.t;
  datatype : Ident.t;
  instance : Ident.t option;
  operations : (string * term) list;
  laws : (string * thm) list;
}

let result_owner ~derivation ~datatype =
  "derivation " ^ Ident.to_string derivation ^ " at " ^ Ident.to_string datatype

let result signature ~derivation ~datatype ~instance ~operations ~laws =
  check_vocabulary signature ~owner:(result_owner ~derivation ~datatype) ~terms:operations ~facts:laws;
  { derivation; datatype; instance; operations; laws }

module Names = Map.Make (String)

type state = { registrations : registration Names.t; results : result Names.t }

let empty = { registrations = Names.empty; results = Names.empty }

let same_name left right = Ident.to_string left = Ident.to_string right

let same_terms = List.equal (fun (a, x) (b, y) -> a = b && term_equal x y)
let same_facts = List.equal (fun (a, x) (b, y) -> a = b && Syntax.compare_thm x y = 0)

let same left right =
  same_name left.name right.name && Option.equal same_name left.type_class right.type_class
  && left.handler = right.handler && same_terms left.terms right.terms && same_facts left.facts right.facts

let same_result (left : result) (right : result) =
  Option.equal same_name left.instance right.instance && same_terms left.operations right.operations
  && same_facts left.laws right.laws

let key (registration : registration) = Ident.to_string registration.name

let result_key result = Ident.to_string result.derivation ^ " at " ^ Ident.to_string result.datatype

let register state registration =
  let key = key registration in
  match Names.find_opt key state.registrations with
  | None -> { state with registrations = Names.add key registration state.registrations }
  | Some other when same other registration -> state
  | Some _ -> Refusal.refuse ("the derivation " ^ key ^ " is already registered differently")

let instance_name result = Option.fold ~none:"no instance" ~some:Ident.to_string result.instance

let record state result =
  let key = result_key result in
  match Names.find_opt key state.results with
  | None -> { state with results = Names.add key result state.results }
  | Some other when same_result other result -> state
  | Some other when Option.equal same_name other.instance result.instance ->
      Refusal.refuse ("the derivation " ^ key ^ " was already made, with other operations")
  | Some other ->
      Refusal.refuse ("the derivation " ^ key ^ " was already made, as " ^ instance_name other
                ^ ", and cannot also be " ^ instance_name result)

let find state name = Names.find_opt (Ident.to_string name) state.registrations

let of_class state type_class =
  Names.fold (fun _ registration found ->
      match found, registration.type_class with
      | None, Some name when same_name name type_class -> Some registration
      | _ -> found) state.registrations None

let made state ~derivation ~datatype =
  Names.find_opt (Ident.to_string derivation ^ " at " ^ Ident.to_string datatype) state.results

let made_by state ~handler ~datatype =
  List.find_map (fun (_, (result : result)) ->
      match find state result.derivation with
      | Some registration when registration.handler = handler && same_name result.datatype datatype ->
          Some (registration, result)
      | _ -> None) (Names.bindings state.results)

let registrations state = List.map snd (Names.bindings state.registrations)
let results state = List.map snd (Names.bindings state.results)

let validate_registration signature (entry : registration) =
  ignore (registration signature ~name:entry.name ~type_class:entry.type_class ~handler:entry.handler
            ~terms:entry.terms ~facts:entry.facts)

let validate_result signature (entry : result) =
  check_vocabulary signature ~owner:(result_owner ~derivation:entry.derivation ~datatype:entry.datatype)
    ~terms:entry.operations ~facts:entry.laws

let validate signature state =
  List.iter (validate_registration signature) (registrations state);
  List.iter (validate_result signature) (results state)

let merge states =
  let registrations = Context_merge.named ~kind:"derivation" ~key ~equal:same (List.map registrations states) in
  let results = Context_merge.named ~kind:"derivation result" ~key:result_key
      ~equal:same_result
      ~conflict:(fun left right ->
          if Option.equal same_name left.instance right.instance then result_key left ^ " is made twice, differently"
          else result_key left ^ " is made as both " ^ instance_name left ^ " and " ^ instance_name right)
      (List.map results states) in
  List.fold_left record (List.fold_left register empty registrations) results

let difference left right =
  if left == right then {registrations = Names.empty; results = Names.empty} else
  { registrations = Names.filter (fun name _ -> not (Names.mem name right.registrations)) left.registrations;
    results = Names.filter (fun name _ -> not (Names.mem name right.results)) left.results }

let same_names left right =
  let keys table = List.map fst (Names.bindings table) in
  List.equal String.equal (keys left.registrations) (keys right.registrations)
  && List.equal String.equal (keys left.results) (keys right.results)
