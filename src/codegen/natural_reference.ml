[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module M = Native_natural_model
module Addition = struct
  type t = {model : M.t; relation : term; definition : thm; schema : thm; rule : thm}
  let model receipt = receipt.model
  let relation receipt = receipt.relation
  let definition receipt = receipt.definition
  let schema receipt = receipt.schema
  let rule receipt = receipt.rule
  let evidence receipt =
    [(M.certificate receipt.model).theorem; M.definition receipt.model; M.laws receipt.model;
     receipt.definition; receipt.schema; receipt.rule]
  exception Refused of string
  let refuse message = raise (Refused message)
  let apply = make_applications
  let check control signature bound theorem =
    Search_control.step control;
    if hypotheses theorem<>[] || context theorem<>[] then
      refuse "finite addition evidence is foreign, open or unavailable in the selected world";
    Retained_size.charge control [conclusion theorem];
    if not (Signature.admits signature theorem && World.leq (grade theorem) bound) then
      refuse "finite addition evidence is foreign, open or unavailable in the selected world"
  let expand control signature bound value =
    let head, arguments = strip_applications value in
    let name, _ = destruct_constant head in
    let definition = match Kernel.definition signature name with
      | Some definition -> definition | None -> refuse "model premise has no actual checked definition" in
    check control signature bound definition;
    let left = left_side (conclusion definition) in
    let definition = instantiate_type_variables (type_match (type_of left) (type_of head) []) definition in
    if not (term_equal (left_side (conclusion definition)) head) then
      refuse "model premise has a different nominal definition";
    let applied = List.fold_left (fun theorem argument ->
        Search_control.step control; Conversion.apply_to_theorem theorem argument) definition arguments in
    transitivity applied (M.beta_normalise ~control (right_side (conclusion applied)))
  let church_relation relation =
    let a = make_variable ("a", nat_type) and b = make_variable ("b", nat_type)
    and r = make_variable ("r", nat_type) in
    let predicate = make_variable ("R", type_of relation) in
    let at a b r = apply (predicate, [a;b;r]) in
    let base = make_forall (b, at zero_term b b) in
    let step = make_iterated_forall ([a;b;r], make_implication
        (at a b r, at (make_successor a) b (make_successor r))) in
    make_abstractions ([a;b;r], make_forall (predicate,
        make_implication (base, make_implication (step, at a b r))))
  (* The model's own declared evaluation law. *)
  let lookup_schema control world theory model =
    let signature = Theory.signature theory and bound = world in
    let schema = match M.evaluation model with
      | Some evidence -> evidence.theorem
      | None -> refuse "the arithmetic model declares no finite addition evaluation law" in
    check control signature bound schema;
    let _, specialised = Logic.specialise_all_variables [] schema in
    let premise, result = destruct_implication (conclusion specialised) in
    let relation, arguments = strip_applications result in
    if List.length arguments<>3 || not (type_equal (type_of relation)
        (make_function_type (nat_type, make_function_type (nat_type, make_function_type (nat_type, prop_type))))) then
      refuse "finite addition schema has the wrong actual relation type";
    let relation_name, _ = destruct_constant relation in
    let definition = match Kernel.definition signature relation_name with
      | Some theorem -> theorem | None -> refuse "finite addition has no actual checked definition" in
    check control signature bound definition;
    if not (alpha_equal (conclusion definition) (make_equation (relation, church_relation relation))) then
      refuse "finite addition does not have the constructor-driven Church definition";
    let model_head, arguments = strip_applications premise in
    if List.length arguments<>3 then refuse "finite addition schema does not bind an arithmetic model";
    relation, model_head, definition, schema
  let create ?control ?(world=World.intuitionistic) theory ~model =
    let control = Search_control.resolve control in
    Search_control.observe control @@ fun () -> try
      Search_control.step control;
      let signature = Theory.signature theory and bound = world in
      M.admit ~control ~bound signature model;
      let relation, model_head, definition, schema = lookup_schema control world theory model in
      let premise = apply (model_head, [M.addition model; M.powers_of_two model; M.remainder model]) in
      let expansion = expand control signature bound premise in
      if not (alpha_equal (right_side (conclusion expansion)) (conclusion (M.laws model))) then
        refuse "finite addition schema does not require the actual constructor-anchored arithmetic model";
      let model_proof = equality_modus_ponens (Conversion.sym expansion) (M.laws model) in
      let rule = Rewrite.part_match (fun term -> fst (destruct_implication term)) schema premise in
      let rule = Logic.modus_ponens rule model_proof in
      let first = make_variable ("first",nat_type) and second = make_variable ("second",nat_type) in
      let expected = apply (relation,[first;second;apply (M.addition model,[first;second])]) in
      let rule = Rewrite.part_match Fun.id rule expected in
      if not (alpha_equal (conclusion rule) expected) then refuse "finite addition rule has different actual endpoints";
      let rule = Logic.generalise_list [first;second] rule in
      let receipt = {model;relation;definition;schema;rule} in
      List.iter (check control signature bound) (evidence receipt);
      Ok receipt
    with Refused message | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.ReferenceAddition message]
  let validate ?control ?(world=World.intuitionistic) theory receipt =
    let control = Search_control.resolve control in
    Search_control.observe control @@ fun () ->
    match create ~control ~world theory ~model:receipt.model with
    | Error problems -> Error problems
    | Ok current ->
        if term_equal current.relation receipt.relation
           && List.equal (fun left right -> Search_control.step control; compare_thm left right=0)
                (evidence current) (evidence receipt) then Ok ()
        else Error [Problem.make Problem.ReferenceAddition
            "finite addition evidence differs from its current reconstruction"]
end
