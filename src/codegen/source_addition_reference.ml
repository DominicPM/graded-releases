[@@@warning "+4"]

open Graded
open Kernel
open Syntax

module Addition = Natural_reference.Addition
type t = {source : Source_selection.receipt; reference : Addition.t;
          normalisation : Source_normalisation.receipt option; world : World.t; rule : thm}
let source receipt = receipt.source
let reference receipt = receipt.reference
let world receipt = receipt.world
let normalisation receipt = receipt.normalisation
let rule receipt = receipt.rule
let evidence receipt = receipt.source.equations @ Addition.evidence receipt.reference @
    Option.fold ~none:[] ~some:(fun receipt -> (Source_normalisation.entry receipt).equations) receipt.normalisation @ [receipt.rule]

exception Refused of string
exception Problems of Problem.t list
let refuse message = raise (Refused message)
let take = function Ok value -> value | Error problems -> raise (Problems problems)

(* Charge traversal before destructing quantifiers or comparing source bodies.
   The same request observer covers selection, model validation and inference. *)
let reject_self control constant theorem =
  let name = Syntax.symbol_of_constant constant in
  let rec scan term =
    Search_control.step control;
    (* Only a constant can refer back. *)
    match[@warning "-4"] term with
    | Constant (other, _) when symbol_equal name other -> refuse "original source addition body refers to its own declaration"
    | Application (f, x, _) -> scan f; scan x
    | Abstraction (_, body, _) -> scan body
    | _ -> () in
  (* A pattern-defined function's selection is the conjunction of its
     equations: not the one equation an alias or saturated body has. *)
  let rec rhs term = if is_forall term then rhs (snd (destruct_forall term))
    else if is_equation term then right_side term
    else refuse "source addition requires exactly one selected equation" in
  scan (rhs (conclusion theorem))

let create ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty)
    ?(contexts = []) theory ~reference constant =
  let control = Search_control.resolve control in
  let selected = ref None in
  let problem message = Problem.make
      ?primary:(Option.bind !selected (fun (source : Source_selection.receipt) -> source.origin.source))
      Problem.ReferenceSourceAddition message in
  Search_control.observe control @@ fun () -> try
    let selection = Source_selection.create ~control ~world ~implementations ~contexts theory in
    Result.bind (Source_selection.resolve selection constant) (fun source ->
        selected := Some source;
        Result.bind (Addition.validate ~control ~world theory reference) (fun () ->
            if source.dictionary_classes <> [] then refuse "source addition does not admit dictionary constraints";
            let binary = make_function_type (nat_type, make_function_type (nat_type, nat_type)) in
            if not (type_equal (type_of constant) binary) then
              refuse "source addition requires the actual natural binary function type";
            let equation = match source.equations with
              | [equation] -> equation
              | _ -> refuse "source addition requires exactly one selected equation" in
            Retained_size.charge control [conclusion equation];
            reject_self control constant equation;
            let normalisation = if Option.is_some source.implementation then None else
              let original = take (Equation_bundle.entry (Theory.signature theory) ~constant
                  ~equations:source.equations ~origin:source.origin) in
              let catalog = Source_normalisation.create ~control ~world ~contexts:(Option.to_list source.context @ contexts) theory in
              take (Source_normalisation.eta_expand_alias catalog original) in
            let equation = match normalisation with None -> equation | Some receipt ->
              (match (Source_normalisation.entry receipt).equations with [equation] -> equation
               | _ -> refuse "source addition alias has no single checked saturated equation") in
            Retained_size.charge control [conclusion equation];
            let variables, specialised = Logic.specialise_all_variables [] equation in
            if List.length variables <> 2 || not (is_equation (conclusion specialised)) then
              refuse "source addition requires exactly two universally bound inputs and an equation";
            let left = left_side (conclusion specialised) and right = right_side (conclusion specialised) in
            let head, arguments = strip_applications left in
            let first, second = match arguments with
              | [first; second] when term_equal head constant
                  && is_variable first && is_variable second && not (term_equal first second)
                  && List.for_all (fun variable -> List.exists (term_equal variable) arguments) variables -> first, second
              | _ -> refuse "source addition requires distinct variable inputs at the selected constant head" in
            let expected = make_applications (Native_natural_model.addition (Addition.model reference), [first; second]) in
            if not (term_equal right expected) then
              refuse "selected source body is not the actual reference addition in the same input order";
            let evaluated = Logic.specialise_list [first; second] (Addition.rule reference) in
            let relation = make_applications (Addition.relation reference, [first; second]) in
            let correspondence = Conversion.apply_to_term relation (Conversion.sym specialised) in
            let rule = equality_modus_ponens correspondence evaluated |> Logic.generalise_list [first; second] in
            let signature = Theory.signature theory in
            if hypotheses rule <> [] || context rule <> []
               || not (Signature.admits signature rule && World.leq (grade rule) (world)) then
              refuse "derived source addition evidence is not closed in the selected signature and world";
            Ok {source; reference; normalisation; world; rule}))
  with Problems problems -> Error problems
     | Refused message | Kernel.Refused message | Refusal.Refused message -> Error [problem message]

let validate ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty)
    ?(contexts = []) theory receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  if not (World.equal world receipt.world) then
    Error [Problem.make ?primary:receipt.source.origin.source Problem.ReferenceSourceAddition
        "source addition receipt belongs to a different selected world"]
  else
    let selection = Source_selection.create ~control ~world ~implementations ~contexts theory in
    Result.bind (Source_selection.validate selection receipt.source) (fun () ->
        Result.bind (create ~control ~world ~implementations ~contexts theory
            ~reference:receipt.reference receipt.source.constant) (fun current ->
            if Option.equal (fun first second -> Source_normalisation.json first = Source_normalisation.json second)
                current.normalisation receipt.normalisation
               && List.equal (fun first second -> Search_control.step control; compare_thm first second = 0)
                (evidence current) (evidence receipt) then Ok ()
            else Error [Problem.make ?primary:receipt.source.origin.source Problem.ReferenceSourceAddition
                "source addition evidence differs from its current reconstruction"]))
