[@@@warning "+4"]

open Graded
open Kernel
open Syntax

module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)
module Theorems = Set.Make (struct type t = thm let compare = compare_thm end)
(* The very theorem values already visited: a fact visible in several
   retained contexts is the same value in each, and recognising it costs no
   structural comparison. *)
module Visited = Hashtbl.Make (struct type t = thm let equal = ( == ) let hash theorem = term_hash (conclusion theorem) end)
type instance_evidence = {instance : Theory.instance_reduction; operation : term; theorem : thm; retained_theory : Theory_name.t}
type instance_rule = instance_evidence
type evidence = {fact : Ident.t; retained_theory : Theory_name.t;
                 origin : Source.range option; theorem : thm}
type candidate = {equation : thm; evidence : evidence}
type transformation = Constructor_projection | Instance_dispatch | Named_alias_eta
                    | Instance_dispatch_and_alias_eta
type t = {control : Search_control.t; signature : signature; bound : World.t;
          datatypes : Datatype_registry.state;
          available : Theorems.t;
          instance_rules : instance_rule list Symbols.t;
          equations : candidate list Symbols.t;
          selectors : term list Symbols.t}
type receipt = {entry : Equation_bundle.entry; evidence : evidence list;
                transformation : transformation;
                original : Equation_bundle.entry option;
                implementation : (string * Equation_bundle.origin) option;
                instance_steps : instance_rule list}
exception Refused of Problem.t
let entry receipt = receipt.entry
let original receipt = receipt.original
let evidence receipt = receipt.evidence
let instance_evidence receipt = receipt.instance_steps
let dispatch_label receipt = "checked instance computations: " ^ String.concat ", "
    (List.map (fun step -> Ident.to_string step.instance.instance_name) receipt.instance_steps |> List.sort_uniq String.compare)
let label receipt = match receipt.transformation with
  | Constructor_projection -> receipt.entry.origin.label
  | Named_alias_eta -> "checked first-order named function alias"
  | Instance_dispatch -> dispatch_label receipt
  | Instance_dispatch_and_alias_eta -> dispatch_label receipt ^ "; checked first-order named function alias"
let json receipt =
  let module J = Graded_wire.Json in
  let kind = match receipt.transformation with Constructor_projection -> "constructor-projection"
    | Instance_dispatch -> "instance-dispatch" | Named_alias_eta -> "named-function-alias-eta"
    | Instance_dispatch_and_alias_eta -> "instance-dispatch-alias-eta" in
  J.Object ["kind", J.String kind;
    "source", Symbol_reference.json receipt.entry.constant;
    "equationGroups", J.integer (List.length receipt.entry.equations);
    "evidence", J.Array (List.map (fun item -> J.Object [
      "fact", J.String (Ident.to_string item.fact);
      "retainedTheory", J.String (Theory_name.to_string item.retained_theory);
      "world", J.String (World_name.name (grade item.theorem));
      "location", Option.fold ~none:J.Null ~some:Problem.location_json item.origin]) receipt.evidence);
    "originalEquationGroups", Option.fold ~none:J.Null ~some:(fun (entry : Equation_bundle.entry) -> J.integer (List.length entry.equations)) receipt.original;
    "instances", J.Array (List.map (fun step -> J.Object [
      "instance", Symbol_reference.json step.instance.instance_constant;
      "operation", Symbol_reference.json step.operation;
      "retainedTheory", J.String (Theory_name.to_string step.retained_theory);
      "fact", J.String (Ident.to_string step.instance.instance_name ^ ".unfoldings (canonical computation)");
      "world", J.String (World_name.name (grade step.theorem));
      "location", Option.fold ~none:J.Null ~some:Problem.location_json step.instance.declaration_origin]) receipt.instance_steps)]
let closed theorem = List.is_empty (hypotheses theorem) && List.is_empty (context theorem)
let admitted signature bound theorem =
  closed theorem && Signature.admits signature theorem && World.leq (grade theorem) bound

(* Quantifiers are restored after splitting: specialising a vacuous quantifier
   and forgetting it could manufacture a presentation over an empty field type. *)
let split control theorem =
  let rec visit theorem =
    Search_control.step control;
    let proposition = conclusion theorem in
    if is_forall proposition then
      let rec count proposition =
        Search_control.step control;
        if is_forall proposition then count (snd (destruct_forall proposition)) in
      count proposition;
      let variables, specialised = Logic.specialise_all_variables [] theorem in
      List.map (Logic.generalise_list variables) (visit specialised)
    else if is_conjunction proposition then
      visit (Logic.left_conjunct theorem) @ visit (Logic.right_conjunct theorem)
    else if is_equation proposition then [theorem] else [] in
  visit theorem

let equation_head theorem =
  let rec body proposition =
    if is_forall proposition then body (snd (destruct_forall proposition)) else proposition in
  fst (strip_applications (left_side (body (conclusion theorem))))

(* The constructor heading the sole argument of a unary equation, if any. *)
let argument_head theorem =
  let rec body proposition =
    if is_forall proposition then body (snd (destruct_forall proposition)) else proposition in
  match snd (strip_applications (left_side (body (conclusion theorem)))) with
  | [argument] -> (match[@warning "-4"] fst (strip_applications argument) with Constant (symbol, _) -> Some symbol | _ -> None)
  | _ -> None

(* Only two constants can be the same one. *)
let[@warning "-4"] same_constant first second = match first, second with
  | Constant (first, _), Constant (second, _) -> symbol_equal first second
  | _ -> false

let instance_rules control signature bound contexts =
  List.fold_left (fun index theory ->
      List.fold_left (fun index (instance : Theory.instance_reduction) ->
          Search_control.step control;
          if not (Signature.admits_term signature instance.instance_constant)
             || List.length instance.operation_constants <> List.length instance.computation_equations then index
          else List.fold_left2 (fun index operation theorem ->
              Search_control.step control;
              if not (Signature.admits_term signature operation && admitted signature bound theorem) then index else
              try
                let rec quantifiers proposition =
                  Search_control.step control;
                  if is_forall proposition then quantifiers (snd (destruct_forall proposition)) in
                quantifiers (conclusion theorem);
                let variables, equation = Logic.specialise_all_variables [] theorem in
                if not (is_equation (conclusion equation)) then index else
                let head, arguments = strip_applications (left_side (conclusion equation)) in
                (* Only a constant applied to a dictionary is indexed. *)
                match[@warning "-4"] head, arguments with
                | Constant (symbol, _), [dictionary] when same_constant head operation ->
                    let nominal, parameters = strip_applications dictionary in
                    if not (same_constant nominal instance.instance_constant)
                       || not (List.for_all is_variable parameters)
                       || List.length (List.sort_uniq term_compare parameters) <> List.length parameters
                       || List.length parameters <> List.length variables
                       || not (List.for_all (fun variable -> List.exists (term_equal variable) parameters) variables)
                    then index else
                    let previous = Option.value ~default:[] (Symbols.find_opt symbol index) in
                    if List.exists (fun (step : instance_rule) -> compare_thm step.theorem theorem = 0) previous then index else
                      Symbols.add symbol ({instance; operation = head; theorem; retained_theory = Theory.name theory} :: previous) index
                | _ -> index
              with Kernel.Refused _ | Refusal.Refused _ -> index) index instance.operation_constants instance.computation_equations)
        index (Theory.instance_reductions theory)) Symbols.empty contexts

(* Indexing every fact of a theory and its contexts is the bulk of a
   catalogue's cost, and one request asks for the same catalogue again at
   each recursion certificate, recovery and reification. The theories are
   immutable, so the most recent catalogues are remembered for their request
   control, theory, contexts and world, and a repeat charges one step. A new
   request indexes and charges afresh. The control is held weakly, so a
   finished request's catalogues are released with it. *)
type key = {theory : Theory.t; contexts : Theory.t list; world : World.t}
let catalogues : (Search_control.t, key * t) Ephemeron.K1.t list Atomic.t = Atomic.make []
let capacity = 16
let same_key first second = first.theory == second.theory && World.equal first.world second.world
  && List.equal ( == ) first.contexts second.contexts
let remembered control key = List.find_map (fun catalogue ->
    match Ephemeron.K1.query catalogue control with
    | Some (other, catalogue) when same_key key other -> Some catalogue
    | _ -> None) (Atomic.get catalogues)
let rec remember control key catalogue =
  let current = Atomic.get catalogues in
  let updated = List.filteri (fun position _ -> position < capacity)
      (Ephemeron.K1.make control (key, catalogue) :: current) in
  if not (Atomic.compare_and_set catalogues current updated) then remember control key catalogue

let index control world contexts theory =
  let signature = Theory.signature theory and bound = world in
  let visited = Visited.create 4096 in
  let seen = ref Theorems.empty and available = ref Theorems.empty and selectors = ref Symbols.empty in
  let add ~fact ~retained_theory ~origin index theorem =
    Search_control.step control;
    if Visited.mem visited theorem then index else begin
    Visited.replace visited theorem ();
    if Theorems.mem theorem !seen then index else begin
    seen := Theorems.add theorem !seen;
    if not (admitted signature bound theorem) then index else begin
    available := Theorems.add theorem !available;
    let evidence = {fact; retained_theory; origin; theorem} in
    List.fold_left (fun index equation ->
        (* Only a constant head is indexed. *)
        match[@warning "-4"] equation_head equation with
        | Constant (symbol, _) as head ->
            let previous = Option.value ~default:[] (Symbols.find_opt symbol index) in
            if List.exists (fun previous -> compare_thm previous.equation equation = 0) previous then index
            else begin
              (match argument_head equation with
               | Some constructor ->
                   let heads = Option.value ~default:[] (Symbols.find_opt constructor !selectors) in
                   if not (List.exists (same_constant head) heads) then
                     selectors := Symbols.add constructor (head :: heads) !selectors
               | None -> ());
              Symbols.add symbol ({equation; evidence} :: previous) index
            end
        | _ -> index) index (split control theorem)
    end
    end
    end in
  (* A distinctness rule's left side is an equation of two constructions,
     never a constant's computation or selector law, so a datatype's rules
     derived where first cited are not derived to index them. *)
  let equations = List.fold_left (fun index context ->
      List.fold_left (fun index (fact : Theory.fact) ->
          List.fold_left (add ~fact:fact.name ~retained_theory:(Theory.name context) ~origin:(List.nth_opt fact.origins 0))
            index fact.theorems)
        index (Theory.facts ~distinctness:false context)) Symbols.empty (theory :: contexts) in
  (* A class's operations record is internal to the class, so its selector
     laws are no published fact; they are what reads a dictionary's
     operations, and they are kernel theorems like any other. *)
  let equations = List.fold_left (fun index (name, (_ : Class_registry.t)) ->
      match Theory.find_type_class theory name with
      | None -> index
      | Some class_ ->
          let record = class_.Type_class.operations_record in
          List.fold_left (add ~fact:(Ident.make (Ident.components record.name @ ["simps"]))
                            ~retained_theory:(Theory.name theory) ~origin:None)
            index record.simps)
      equations (Class_registry.classes (Theory.syntax theory).classes) in
  let environment = Environment.create (Theory.environment theory) in
  {control; signature; bound; available = !available;
   instance_rules = instance_rules control signature bound (theory :: contexts);
   datatypes = Environment.datatypes environment; equations; selectors = !selectors}

let create ?control ?(world = World.intuitionistic) ~contexts theory =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let key = {theory; contexts; world} in
  match remembered control key with
  | Some catalogue -> Search_control.step control; catalogue
  | None ->
      let catalogue = index control world contexts theory in
      remember control key catalogue;
      catalogue

let default_projection catalog constant =
  let problem code message = Error [Problem.make code message] in
  Search_control.observe catalog.control @@ fun () ->
  if not (is_constant constant && Signature.admits_term catalog.signature constant) then
    problem Problem.NormalisationSource "source computation recovery requires an actual constant in the current signature"
  else if not (World.leq (term_support constant) catalog.bound) then
    problem Problem.NormalisationGrade "source computation exceeds the selected world"
  else match as_function_type (type_of constant) with
  | None -> Ok None
  | Some (input, _) ->
    Search_control.step catalog.control;
    let datatype = match Datatype.at_type catalog.datatypes input with
      | Some instance when type_equal instance.ty input && Signature.admits catalog.signature instance.cases
                           && World.leq (grade instance.cases) catalog.bound -> Some instance
      | _ -> None in
    match datatype with
    | None -> Ok None
    | Some datatype ->
        let symbol = Syntax.symbol_of_constant constant in
        let candidates = Option.value ~default:[] (Symbols.find_opt symbol catalog.equations) in
        let instances = List.filter_map (fun candidate ->
            Search_control.step catalog.control;
            try
              let equation = Rewrite.types_apart_from [constant] candidate.equation in
              let substitution = type_match (type_of (equation_head equation)) (type_of constant) [] in
              let equation = instantiate_type_variables substitution equation in
              let variables, specialised = Logic.specialise_all_variables [constant] equation in
              let head, arguments = strip_applications (left_side (conclusion specialised)) in
              match arguments with
              | [argument] when term_equal head constant ->
                  let constructor, fields = strip_applications argument in
                  if not (List.exists (fun (item : Datatype.constructor) -> term_equal item.constant constructor
                      && List.length item.arguments = List.length fields) datatype.constructors)
                     || not (List.for_all is_variable fields)
                     || List.length (List.sort_uniq term_compare fields) <> List.length fields
                     || List.length variables <> List.length fields
                     || not (List.for_all (fun variable -> List.exists (term_equal variable) fields) variables)
                     || not (List.exists (term_equal (right_side (conclusion specialised))) fields)
                  then None
                  else Some (constructor, equation, candidate.evidence)
              | _ -> None
            with Kernel.Refused _ | Refusal.Refused _ -> None) candidates in
        let rec cover found = function
          | [] -> Some (List.rev found)
          | (constructor : Datatype.constructor) :: rest ->
              let matches = List.filter (fun (head, _, _) -> term_equal head constructor.constant) instances in
              (* Duplicate citations of the same equation are harmless. Different
                 field laws are refused instead of relying on fact-table order. *)
              let matches = List.sort_uniq (fun (_, first, _) (_, second, _) -> compare_thm first second) matches in
              (match matches with [(_, equation, evidence)] -> cover ((equation, evidence) :: found) rest | _ -> None) in
        match cover [] datatype.constructors with
        | None | Some [] -> Ok None
        | Some covered ->
            let equations, evidence = List.split covered in
            let origin = {Equation_bundle.label = "checked constructor projections: " ^
                String.concat ", " (List.map (fun item -> Ident.to_string item.fact) evidence);
              source = List.find_map (fun item -> item.origin) evidence} in
            Result.map (fun entry -> Some {entry; evidence; transformation = Constructor_projection;
                original = None; implementation = None; instance_steps = []})
              (Equation_bundle.entry catalog.signature ~constant ~equations ~origin)

let projection_slot receipt =
  match receipt.transformation, receipt.entry.equations with
  | Constructor_projection, [equation] ->
      (try
         let _, specialised = Logic.specialise_all_variables [] equation in
         let _, arguments = strip_applications (left_side (conclusion specialised)) in
         match arguments with
         | [argument] ->
             let _, fields = strip_applications argument in
             List.find_index (term_equal (right_side (conclusion specialised))) fields
         | _ -> None
       with Kernel.Refused _ | Refusal.Refused _ -> None)
  | (Constructor_projection | Instance_dispatch | Named_alias_eta | Instance_dispatch_and_alias_eta), _ -> None

let constructor_projections catalog constructor =
  let problem code message = Error [Problem.make code message] in
  Search_control.observe catalog.control @@ fun () ->
  if not (is_constant constructor && Signature.admits_term catalog.signature constructor) then
    problem Problem.NormalisationSource "record projection recovery requires an actual constructor in the current signature"
  else
    (* Only a function type has a result to descend into. *)
    let[@warning "-4"] rec result ty = match ty with
      | Type_application (symbol, [_; range], _) when symbol_equal symbol function_symbol -> result range
      | _ -> ty in
    let instance = result (type_of constructor) in
    Search_control.step catalog.control;
    let datatype = match Datatype.at_type catalog.datatypes instance with
      | Some datatype when type_equal datatype.ty instance -> Some datatype
      | _ -> None in
    match datatype with
    | Some {Datatype.constructors = [sole]; _} when term_equal sole.constant constructor && sole.arguments <> [] ->
        let symbol = Syntax.symbol_of_constant constructor in
        let heads = Option.value ~default:[] (Symbols.find_opt symbol catalog.selectors) in
        let rec recover found = function
          | [] -> Ok (List.rev found)
          | head :: rest ->
              Search_control.step catalog.control;
              let selector = try
                  let input, _ = destruct_function_type (type_of head) in
                  Some (instantiate (type_match input instance []) head)
                with Kernel.Refused _ | Refusal.Refused _ -> None in
              match selector with
              | None -> recover found rest
              | Some selector -> match default_projection catalog selector with
                | Error problems -> Error problems
                | Ok None -> recover found rest
                | Ok (Some receipt) -> match projection_slot receipt with
                  | Some slot -> recover ((slot, (selector, receipt)) :: found) rest
                  | None -> recover found rest in
        Result.map (fun recovered ->
            let slots = List.length sole.arguments in
            let covering slot = List.filter (fun (index, _) -> index = slot) recovered in
            let rec presentation slot =
              if slot = slots then Some []
              else match covering slot with
                | [(_, projection)] -> Option.map (List.cons projection) (presentation (slot + 1))
                | _ -> None in
            presentation 0) (recover [] heads)
    | _ -> Ok None

(* Rewrite every instance-operation application by its canonical computation
   equation, recording each rule used. *)
let dispatch catalog used =
  let refuse code message = raise (Refused (Problem.make code message)) in
  let top term =
    Search_control.step catalog.control;
    let head, _ = strip_applications term in
    (* Only a constant has instance rules. *)
    let[@warning "-4"] rules = match head with Constant (symbol, _) ->
        Option.value ~default:[] (Symbols.find_opt symbol catalog.instance_rules) | _ -> [] in
    let rec attempt = function
      | [] -> Refusal.refuse "no canonical instance computation applies"
      | (step : instance_rule) :: rest ->
          let equation = Rewrite.types_apart_from [term] step.theorem in
          let rewritten = try Some (Rewrite.top_rewrite_conversion equation term) with Kernel.Refused _ | Refusal.Refused _ -> None in
          match rewritten with
          | None -> attempt rest
          | Some rewritten ->
              if not (World.leq (grade rewritten) catalog.bound) then
                refuse Problem.NormalisationGrade "canonical instance computation exceeds the selected world";
              if not (List.exists (fun (previous : instance_rule) -> compare_thm previous.theorem step.theorem = 0) !used) then used := step :: !used;
              rewritten in
    attempt rules in
  Conversion.top_depth_conversion ~control:catalog.control top

let dispatch_conversion catalog term =
  Search_control.observe catalog.control @@ fun () ->
  if not (Signature.admits_term catalog.signature term && World.leq (term_support term) catalog.bound) then
    Error [Problem.make Problem.NormalisationSource "canonical dispatch requires a term admitted in the current signature and world"]
  else try
    let used = ref [] in
    let conversion = dispatch catalog used term in
    Ok (if !used = [] then None else Some conversion)
  with Refused problem -> Error [problem]
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.NormalisationProof message]

let rewrite_entry catalog ?implementation (original : Equation_bundle.entry) =
  let refuse code message = raise (Refused (Problem.make code message)) in
  Search_control.observe catalog.control @@ fun () ->
  try
    let used = ref [] in
    let rewrite = dispatch catalog used in
    let rec equation term =
      Search_control.step catalog.control;
      if is_forall term then Conversion.binder_conversion equation term
      else if is_conjunction term then Conversion.binary_operands_conversion equation term
      else if is_equation term then Conversion.operand_conversion rewrite term
      else refuse Problem.NormalisationSource "canonical dispatch requires unconditional source equations" in
    if not (Signature.admits_term catalog.signature original.constant)
       || not (List.for_all (admitted catalog.signature catalog.bound) original.equations) then
      refuse Problem.NormalisationSource "original selected equations are not closed and admitted in the current world";
    let equations = List.map (Conversion.conversion_rule equation) original.equations in
    if !used = [] then Ok None else
      Result.map (fun entry -> Some {entry; evidence = []; transformation = Instance_dispatch;
          original = Some original; implementation; instance_steps = List.rev !used})
        (Equation_bundle.entry catalog.signature ~constant:original.constant ~equations ~origin:original.origin)
  with Refused problem -> Error [problem]
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.NormalisationProof message]

let eta_expand_alias catalog (original : Equation_bundle.entry) =
  Search_control.observe catalog.control @@ fun () ->
  if not (Signature.admits_term catalog.signature original.constant
      && List.for_all (admitted catalog.signature catalog.bound) original.equations) then
    Error [Problem.make Problem.NormalisationSource "alias equations are not closed and admitted in the current world"]
  else
    let rec first_order ty =
      Search_control.step catalog.control;
      match ty with
      | Type_application (symbol, _, _) when symbol_equal symbol function_symbol -> false
      | Type_application (_, arguments, _) -> List.for_all first_order arguments
      | Type_variable _ -> true in
    let rec arguments found ty =
      Search_control.step catalog.control;
      (* Only a function type has a result to descend into. *)
      match[@warning "-4"] ty with
      | Type_application (symbol, [input; output], _) when symbol_equal symbol function_symbol ->
          if List.length found >= 1024 then raise (Search_control.Resource_limit "named alias exceeds 1024 arguments");
          if first_order input then arguments (input :: found) output else None
      | _ -> if first_order ty then Some (List.rev found) else None in
    let rec closed_application = function
      | [] -> true
      | term :: pending ->
          Search_control.step catalog.control;
          match term with
          | Constant _ -> Signature.admits_term catalog.signature term && closed_application pending
          | Application (f, x, _) -> closed_application (f :: x :: pending)
          | Variable _ | Abstraction _ -> false in
    match original.equations, arguments [] (type_of original.constant) with
    | [theorem], Some (_ :: _ as types) when is_equation (conclusion theorem) ->
        let left, right = destruct_equation (conclusion theorem) in
        if not (term_equal left original.constant && closed_application [right]
            && type_equal (type_of right) (type_of original.constant)
            && Signature.admits_term catalog.signature right) then Ok None else
        let variables = List.mapi (fun index ty -> make_variable ("argument" ^ string_of_int (index + 1), ty)) types in
        let applied = List.fold_left Conversion.apply_to_theorem theorem variables |> Logic.generalise_list variables in
        Result.map (fun entry -> Some {entry; evidence = []; transformation = Named_alias_eta;
            original = Some original; implementation = None; instance_steps = []})
          (Equation_bundle.entry catalog.signature ~constant:original.constant ~equations:[applied] ~origin:original.origin)
    | _ -> Ok None

let validate catalog ~constant receipt =
  let available (evidence : evidence) =
      Search_control.step catalog.control;
      Theorems.mem evidence.theorem catalog.available in
  let original = Option.fold ~none:true ~some:(fun (entry : Equation_bundle.entry) ->
      term_equal constant entry.constant && List.for_all (admitted catalog.signature catalog.bound) entry.equations) receipt.original in
  let instances = List.for_all (fun (step : instance_rule) ->
      Search_control.step catalog.control;
      admitted catalog.signature catalog.bound step.theorem
      (* Only a constant step can be current. *)
      && match[@warning "-4"] step.operation with
      | Constant (symbol, _) -> List.exists (fun current ->
          term_equal current.instance.instance_constant step.instance.instance_constant
          && compare_thm current.theorem step.theorem = 0)
          (Option.value ~default:[] (Symbols.find_opt symbol catalog.instance_rules))
      | _ -> false) receipt.instance_steps in
  if not (term_equal constant receipt.entry.constant) || not original || not instances
     || not (List.for_all (admitted catalog.signature catalog.bound) receipt.entry.equations)
     || not (List.for_all available receipt.evidence) then
    Error [Problem.make Problem.NormalisationReceipt
        "source computation receipt does not match the current source, signature, world or retained evidence"]
  else Ok ()

let eta_expand_after_dispatch catalog receipt =
  if receipt.transformation <> Instance_dispatch || Option.is_some receipt.implementation then Ok None else
  match validate catalog ~constant:receipt.entry.constant receipt with
  | Error problems -> Error problems
  | Ok () -> Result.map (Option.map (fun expanded ->
      {receipt with entry = expanded.entry; transformation = Instance_dispatch_and_alias_eta}))
      (eta_expand_alias catalog receipt.entry)

let validate_selection catalog ~constant ~equations ~implementation receipt =
  let origin_equal (first : Equation_bundle.origin) (second : Equation_bundle.origin) =
    String.equal first.label second.label && match first.source, second.source with
    | None, None -> true | Some first, Some second -> Source.compare_range first second = 0 | _ -> false in
  let choice_equal = match implementation, receipt.implementation with
    | None, None -> true
    | Some (first, first_origin), Some (second, second_origin) -> String.equal first second && origin_equal first_origin second_origin
    | _ -> false in
  if not choice_equal || List.length equations <> List.length receipt.entry.equations
     || not (List.for_all2 (fun first second -> compare_thm first second = 0) equations receipt.entry.equations) then
    Error [Problem.make Problem.NormalisationBinding "normalisation receipt conflicts with the selected source equations or implementation"]
  else validate catalog ~constant receipt
