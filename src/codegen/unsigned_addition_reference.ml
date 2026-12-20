[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module R = Native_mapping_registry
module M = Native_natural_model
module A = Natural_reference.Addition
module S = Source_specialisation
module Alias = Source_addition_reference
type t = {operation : term; source : Source_selection.receipt; entry : R.entry; world : World.t;
          specialisation : S.receipt option;
          normalisation : Source_normalisation.receipt option; reference : A.t; addition_alias : Alias.t option; rule : thm}
let operation receipt = receipt.operation
let source receipt = receipt.source
let specialisation receipt = receipt.specialisation
let entry receipt = receipt.entry
let world receipt = receipt.world
let normalisation receipt = receipt.normalisation
let reference receipt = receipt.reference
let addition_alias receipt = receipt.addition_alias
let rule receipt = receipt.rule
let evidence receipt =
  receipt.source.equations @ A.evidence receipt.reference @
  Option.fold ~none:[] ~some:Alias.evidence receipt.addition_alias @
  [receipt.entry.certificate.theorem; receipt.entry.width_equality;
   receipt.entry.representation_definition; receipt.entry.representation_laws; receipt.rule] @
  Option.fold ~none:[] ~some:(fun receipt -> (S.entry receipt).equations @
      List.concat_map (fun dictionary -> List.concat_map (fun (instance : Theory.instance_reduction) ->
          instance.computation_equations) (Source_dictionary.instances dictionary)) (S.dictionaries receipt)) receipt.specialisation @
  Option.fold ~none:[] ~some:(fun normalisation ->
      (Source_normalisation.entry normalisation).equations @
      List.map (fun (item : Source_normalisation.evidence) -> item.theorem) (Source_normalisation.evidence normalisation) @
      List.map (fun (item : Source_normalisation.instance_evidence) -> item.theorem)
        (Source_normalisation.instance_evidence normalisation)) receipt.normalisation

exception Refused of Problem.t list
(* A definitive refusal of the candidate itself: its source equation does not
   have the addition shape, it has none to select, or its checked proof fails.
   Every other refusal is [Refused], [Kernel.Refused] or [Refusal.Refused]. *)
exception Shape of string
exception Not_candidate of Problem.t list
type refusal = Not_addition of Problem.t list | Failed of Problem.t list
let shape message = raise (Shape message)
let refused_candidate = function Ok value -> value | Error problems -> raise (Not_candidate problems)
let problem ?primary message = Problem.make ?primary Problem.ReferenceUnsignedAddition message
let take = function Ok value -> value | Error problems -> raise (Refused problems)
let align control first second = transitivity (M.beta_normalise ~control first)
    (Conversion.sym (M.beta_normalise ~control second))

let addition_candidates control term =
  let binary = make_function_type (nat_type, make_function_type (nat_type, nat_type)) in
  let rec collect result = function
    | [] -> result
    | term :: pending ->
        Search_control.step control;
        (* Only a constant of the binary type is collected. *)
        match[@warning "-4"] term with
        | Constant _ when type_equal (type_of term) binary -> collect (term :: result) pending
        | Application (f, x, _) -> collect result (f :: x :: pending)
        | Abstraction (_, body, _) -> collect result (body :: pending)
        | _ -> collect result pending in
  List.sort_uniq (fun first second -> Search_control.step control; term_compare first second) (collect [] [term])
let inspect_original control constant equations =
  let rec scan self = function
    | [] -> ()
    | term :: pending ->
        Search_control.step control;
        (* Only this constant can be the self reference. *)
        match[@warning "-4"] term with
        | Constant (name, _) when self && (match constant with Constant (other, _) -> symbol_equal name other | _ -> false) ->
            shape "original unsigned source body refers to its own declaration"
        | Application (f, x, _) -> scan self (f :: x :: pending)
        | Abstraction (_, body, _) -> scan self (body :: pending)
        | _ -> scan self pending in
  let theorem = match equations with [theorem] -> theorem
    | _ -> shape "unsigned addition requires exactly one original selected equation" in
  scan false [conclusion theorem];
  let rec rhs term = if is_forall term then rhs (snd (destruct_forall term))
    else right_side term in
  scan true [rhs (conclusion theorem)]

let body control operation ty equations =
  let equation = match equations with
    | [equation] -> equation
    | _ -> shape "unsigned addition requires exactly one selected equation" in
  let variables, equation = Logic.specialise_all_variables [] equation in
  if not (is_equation (conclusion equation)) then shape "unsigned addition requires an unconditional equation";
  let variables, equation = if variables = [] && term_equal (left_side (conclusion equation)) operation then
      let variables = [make_variable ("left", ty); make_variable ("right", ty)] in
      variables, List.fold_left Conversion.apply_to_theorem equation variables
    else variables, equation in
  let normalise = Conversion.redepth_conversion ~control Conversion.beta_conversion in
  let equation = Conversion.conversion_rule (Conversion.operand_conversion normalise) equation in
  (* Any other shape is refused. *)
  match[@warning "-4"] variables, left_side (conclusion equation) with
  | [_; _], Application (Application (head, first, _), second, _)
      when term_equal head operation && is_variable first && is_variable second
      && not (term_equal first second)
      && List.for_all (fun variable -> List.exists (term_equal variable) [first; second]) variables ->
      first, second, equation
  | _ -> shape "unsigned addition requires exactly two distinct variable inputs at its actual source head"

let attempt ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty)
    ?(contexts = []) theory ~entry operation =
  let control = Search_control.resolve control in
  let origin = ref entry.R.origin in
  Search_control.observe control @@ fun () -> try
    R.admit ~control ~bound:(world) (Theory.signature theory) entry;
    let binary = make_function_type (entry.source_type, make_function_type (entry.source_type, entry.source_type)) in
    if not (type_equal (type_of operation) binary) then shape "source addition does not have this package's binary source type";
    let constant, prefix = strip_applications operation in
    let source, original, specialisation = if prefix = [] then
        let source = refused_candidate (Source_selection.resolve
            (Source_selection.create ~control ~world ~implementations ~contexts theory) constant) in
        origin := source.origin.source;
        if source.dictionary_classes <> [] then shape "source operation has an unapplied declared dictionary prefix";
        inspect_original control constant source.equations;
        source, take (Equation_bundle.entry (Theory.signature theory) ~constant ~equations:source.equations ~origin:source.origin), None
      else let receipt = refused_candidate (S.specialise (S.create ~control ~world ~implementations ~contexts theory) operation) in
        let source = S.source receipt in
        origin := source.origin.source;
        inspect_original control constant source.equations;
        source, S.entry receipt, Some receipt in
    let catalog = Source_normalisation.create ~control ~world ~contexts:(Option.to_list source.context @ contexts) theory in
    let normalisation = take (Source_normalisation.rewrite_entry catalog ?implementation:source.implementation original) in
    let equations = Option.fold ~none:original.equations
        ~some:(fun receipt -> (Source_normalisation.entry receipt).equations) normalisation in
    let first, second, selected = body control operation entry.source_type equations in
    let sum = make_applications (M.addition entry.model,
        [make_application (entry.encode, first); make_application (entry.encode, second)]) in
    let expected = make_application (entry.decode, sum) in
    let expansion = M.beta_normalise ~control expected in
    let reference = take (A.create ~control ~world theory ~model:entry.model) in
    let actual = right_side (conclusion selected) in
    let selected, addition_alias = if alpha_equal actual (right_side (conclusion expansion)) then
        transitivity selected (Conversion.sym expansion), None
      else
        let matched = List.find_map (fun candidate ->
            let applied = make_applications (candidate,
                [make_application (entry.encode, first); make_application (entry.encode, second)]) in
            let expansion = M.beta_normalise ~control (make_application (entry.decode, applied)) in
            if alpha_equal actual (right_side (conclusion expansion)) then Some (candidate, applied, expansion) else None)
            (addition_candidates control actual) in
        let candidate, applied, expansion = match matched with Some value -> value
          | None -> shape "selected unsigned body has no exact encoded-input addition shape" in
        let proof = refused_candidate (Alias.create ~control ~world ~implementations ~contexts theory ~reference candidate) in
        let equations = Option.fold ~none:(Alias.source proof).equations
            ~some:(fun receipt -> (Source_normalisation.entry receipt).equations) (Alias.normalisation proof) in
        let equation = match equations with [equation] -> equation | _ -> raise (Refused [problem ?primary:!origin "addition alias has no single checked equation"]) in
        let result = Conversion.apply_to_term entry.decode (Rewrite.top_rewrite_conversion equation applied) in
        transitivity (transitivity selected (Conversion.sym expansion)) result, Some proof in
    let roundtrip = match Logic.conjuncts entry.representation_laws with
      | [_; _; roundtrip; _] -> Logic.specialise sum roundtrip
      | _ -> raise (Refused [problem ?primary:!origin "unsigned package has no actual encoded abstraction law"]) in
    let encoded = Conversion.apply_to_term entry.encode selected in
    let projected = transitivity (transitivity encoded
        (align control (right_side (conclusion encoded)) (left_side (conclusion roundtrip)))) roundtrip in
    let modulus = Conversion.apply_to_term (M.powers_of_two entry.model) entry.width_equality in
    let width = Conversion.apply_to_term (make_application (M.remainder entry.model, sum)) modulus in
    let rule = transitivity (transitivity projected
        (align control (right_side (conclusion projected)) (left_side (conclusion width)))) width
        |> Logic.generalise_list [first; second] in
    if context rule <> [] || hypotheses rule <> []
       || not (Signature.admits (Theory.signature theory) rule && World.leq (grade rule) (world)) then
      raise (Refused [problem ?primary:!origin "derived unsigned addition equation is not closed in the current signature and world"]);
    Ok {operation; source; entry; world; specialisation; normalisation; reference; addition_alias; rule}
  with Shape message -> Error (Not_addition [problem ?primary:!origin message])
     | Not_candidate problems -> Error (Not_addition problems)
     | Refused problems -> Error (Failed problems)
     | Kernel.Refused message | Refusal.Refused message -> Error (Failed [problem ?primary:!origin message])

let create ?control ?world ?implementations ?contexts theory ~entry operation =
  Result.map_error (function Not_addition problems | Failed problems -> problems)
    (attempt ?control ?world ?implementations ?contexts theory ~entry operation)

let validate ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty)
    ?(contexts = []) theory ~entry receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  if entry != receipt.entry || not (World.equal world receipt.world) then
    Error [problem ?primary:receipt.source.origin.source "unsigned addition package or selected world has changed"]
  else
    Result.bind (Source_selection.validate
        (Source_selection.create ~control ~world ~implementations ~contexts theory) receipt.source) (fun () ->
      let specialised = match receipt.specialisation with None -> Ok () | Some proof ->
        S.validate (S.create ~control ~world ~implementations ~contexts theory) proof in
      Result.bind specialised (fun () ->
      let alias = Option.fold ~none:(Ok ()) ~some:(Alias.validate ~control ~world ~implementations ~contexts theory) receipt.addition_alias in
      Result.bind alias (fun () ->
      Result.bind (create ~control ~world ~implementations ~contexts theory ~entry receipt.operation) (fun current ->
        if Option.equal (fun left right -> Source_normalisation.json left = Source_normalisation.json right)
            current.normalisation receipt.normalisation
           && List.equal (fun left right -> Search_control.step control; compare_thm left right = 0)
            (evidence current) (evidence receipt) then Ok ()
        else Error [problem ?primary:receipt.source.origin.source "unsigned addition evidence differs from its current reconstruction"]))))
