[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)
type t = {control : Search_control.t; signature : signature; bound : World.t;
          registered : Theory.instance_reduction Symbols.t}
type receipt = {value : term; instances : Theory.instance_reduction list}
let value receipt = receipt.value
let instances receipt = receipt.instances
let admitted signature bound theorem = Signature.admits signature theorem
  && List.is_empty (hypotheses theorem) && List.is_empty (context theorem)
  && World.leq (grade theorem) bound
let create ?control ?(world = World.intuitionistic) ~contexts theory =
  let control = Search_control.resolve control and signature = Theory.signature theory in
  let bound = world in
  Search_control.observe control @@ fun () ->
  let registered = List.fold_left (fun found context ->
      List.fold_left (fun found (instance : Theory.instance_reduction) ->
          Search_control.step control;
          (* Only a constant in the signature is an instance. *)
          match[@warning "-4"] instance.instance_constant with
          | Constant (symbol, _) when Signature.admits_term signature instance.instance_constant
              && World.leq (term_support instance.instance_constant) bound
              && List.length instance.operation_constants = List.length instance.computation_equations
              && List.for_all (Signature.admits_term signature) instance.operation_constants
              && List.for_all (admitted signature bound) instance.computation_equations ->
              if Symbols.mem symbol found then found else Symbols.add symbol instance found
          | _ -> found) found (Theory.instance_reductions context)) Symbols.empty (theory :: contexts) in
  {control; signature; bound; registered}
exception Refused of Problem.t
let admit catalog value =
  let refuse message = raise (Refused (Problem.make Problem.Dictionary message)) in
  Search_control.observe catalog.control @@ fun () -> try
    let rec preflight = function
      | [] -> ()
      | term :: pending ->
          Search_control.step catalog.control;
          (* A dictionary must be closed. *)
          match[@warning "-4"] term with
          | Constant _ -> preflight pending
          | Application (f, x, _) -> preflight (f :: x :: pending)
          | _ -> refuse "dictionary must be closed and contain only registered instance applications" in
    preflight [value];
    if not (Signature.admits_term catalog.signature value) then refuse "dictionary belongs to another signature";
    if not (World.leq (term_support value) catalog.bound) then refuse "dictionary exceeds the selected world";
    let used = ref Symbols.empty in
    let rec visit value =
      Search_control.step catalog.control;
      let head, arguments = strip_applications value in
      (* A dictionary must be a registered instance. *)
      let[@warning "-4"] symbol = match head with Constant (symbol, _) -> symbol
        | _ -> refuse "dictionary must be an actual registered instance application" in
      let instance = match Symbols.find_opt symbol catalog.registered with
        | Some instance -> instance
        | None -> refuse "dictionary is not an available actual declared instance" in
      let rec arity count ty =
        Search_control.step catalog.control;
        if count > 1024 then raise (Search_control.Resource_limit "dictionary instance exceeds 1024 parameters");
        (* Only a function type has a result to descend into. *)
        match[@warning "-4"] ty with
        | Type_application (symbol, [_; output], _) when symbol_equal symbol function_symbol -> arity (count + 1) output
        | _ -> count in
      if arity 0 (type_of head) <> List.length arguments then refuse "dictionary instance is not saturated";
      used := Symbols.add symbol instance !used;
      List.iter visit arguments in
    visit value;
    Ok {value; instances = List.map snd (Symbols.bindings !used)}
  with Refused problem -> Error [problem]
let validate catalog receipt =
  Result.bind (admit catalog receipt.value) (fun current ->
      let same (first : Theory.instance_reduction) (second : Theory.instance_reduction) =
        term_equal first.instance_constant second.instance_constant
        && List.equal term_equal first.operation_constants second.operation_constants
        && List.equal (fun first second -> compare_thm first second = 0)
             first.computation_equations second.computation_equations in
      if List.equal same receipt.instances current.instances then Ok () else
        Error [Problem.make Problem.DictionaryReceipt "retained dictionary registration evidence has changed"])
let ground_instances catalog ty =
  Symbols.fold (fun _ (instance : Theory.instance_reduction) found ->
      Search_control.step catalog.control;
      if type_equal (type_of instance.instance_constant) ty then instance.instance_constant :: found else found)
    catalog.registered [] |> List.rev
let computation_conversion catalog =
  let rules = Symbols.fold (fun _ (instance : Theory.instance_reduction) rules ->
      List.fold_left (fun rules theorem ->
          let rec body term = if is_forall term then body (snd (destruct_forall term)) else term in
          (* Only a constant head starts a rule. *)
          match[@warning "-4"] strip_applications (left_side (body (conclusion theorem))) with
          | Constant (symbol, _), _ ->
              Symbols.update symbol (fun known -> Some (theorem :: Option.value ~default:[] known)) rules
          | _ -> rules
          | exception (Kernel.Refused _ | Refusal.Refused _) -> rules) rules instance.computation_equations) catalog.registered Symbols.empty in
  let top term =
    Search_control.step catalog.control;
    (* Only a constant head has an instance computation. *)
    match[@warning "-4"] fst (strip_applications term) with
    | Constant (symbol, _) ->
        let candidates = Option.value ~default:[] (Symbols.find_opt symbol rules) in
        (match List.find_map (fun theorem ->
             try Some (Rewrite.top_rewrite_conversion (Rewrite.types_apart_from [term] theorem) term)
             with Kernel.Refused _ | Refusal.Refused _ -> None) candidates with
         | Some rewritten -> rewritten
         | None -> Refusal.refuse "no instance computation applies")
    | _ -> Refusal.refuse "no instance computation applies" in
  Conversion.top_depth_conversion ~control:catalog.control top
