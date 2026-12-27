[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module M = Native_natural_model
type t = {model : M.t; width : int; modulus : term; initial : thm;
          doublings : thm list; addition : Natural_reference.Addition.t}
let model receipt = receipt.model
let width receipt = receipt.width
let modulus receipt = receipt.modulus
let initial receipt = receipt.initial
let doublings receipt = receipt.doublings
let evidence receipt =
  Natural_reference.Addition.evidence receipt.addition @ [receipt.initial] @ receipt.doublings
exception Refused of string
let refuse message = raise (Refused message)
let apply = make_applications
let check control signature bound theorem =
  Search_control.step control;
  if hypotheses theorem<>[] || context theorem<>[] then
    refuse "modulus evidence is foreign, open or unavailable in the selected world";
  Retained_size.charge control [conclusion theorem];
  if not (Signature.admits signature theorem && World.leq (grade theorem) bound) then
    refuse "modulus evidence is foreign, open or unavailable in the selected world"
let create ?control ?(world=World.intuitionistic) theory ~model ~width =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    Search_control.step control;
    if width<0 || width>4096 then refuse "static modulus width must be between 0 and 4096";
    let signature = Theory.signature theory and bound = world in
    M.admit ~control ~bound signature model;
    let addition = match Natural_reference.Addition.create ~control ~world theory ~model with
      | Ok addition -> addition
      | Error problems -> refuse (String.concat "\n" (List.map Problem.text problems)) in
    let relation = Natural_reference.Addition.relation addition
    and rule = Natural_reference.Addition.rule addition in
    let parts = Logic.conj_parts 7 (M.laws model) in
    let power_zero = Internal_error.nth parts 2 and power_step = Internal_error.nth parts 3 in
    let power numeral = apply (M.powers_of_two model, [numeral]) in
    let start = power zero_term in
    let initial = transitivity (M.beta_normalise ~control start) power_zero in
    let numeral = ref zero_term and previous = ref start and proofs = ref [] in
    for _ = 1 to width do
      Search_control.step control;
      let next_numeral = make_successor !numeral in
      let next = power next_numeral in
      let evaluation = apply (relation, [!previous;!previous;apply (M.addition model, [!previous;!previous])]) in
      let finite = Rewrite.part_match Fun.id rule evaluation in
      let finite = equality_modus_ponens (M.beta_normalise ~control (conclusion finite)) finite in
      let previous_normal = right_side (conclusion (M.beta_normalise ~control !previous)) in
      let operation = apply (relation, [previous_normal;previous_normal]) in
      let step = Logic.specialise !numeral power_step in
      let step = equality_modus_ponens (M.beta_normalise ~control (conclusion step)) step in
      let rewritten = Conversion.apply_to_term operation (Conversion.sym step) in
      let finite = equality_modus_ponens rewritten finite in
      let expected = apply (relation, [!previous;!previous;next]) in
      let finite = equality_modus_ponens (Conversion.sym (M.beta_normalise ~control expected)) finite in
      check control signature bound finite;
      proofs := finite :: !proofs; numeral := next_numeral; previous := next
    done;
    let receipt = {model;width;modulus= !previous;initial;doublings=List.rev !proofs;addition} in
    List.iter (check control signature bound) (evidence receipt);
    Ok receipt
  with Refused message | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.ModulusEvidence message]
let validate ?control ?(world=World.intuitionistic) theory receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  match create ~control ~world theory ~model:receipt.model ~width:receipt.width with
  | Error problems -> Error problems
  | Ok current ->
      if term_equal current.modulus receipt.modulus
         && List.equal (fun left right -> Search_control.step control; compare_thm left right=0)
              (evidence current) (evidence receipt) then Ok ()
      else Error [Problem.make Problem.ModulusEvidence "symbolic modulus witnesses differ from their current reconstruction"]
