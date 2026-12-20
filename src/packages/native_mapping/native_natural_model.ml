[@@@warning "+4"]

open Kernel
open Syntax
type evidence = {fact : Ident.t; theorem : thm; origin : Source.range option}
type t = {addition : term; powers_of_two : term; remainder : term;
          certificate : evidence; definition : thm; laws : thm; evaluation : evidence option}
let refuse message = Refusal.refuse ("native arithmetic model: " ^ message)
let beta_normalise ~control term =
  Search_control.observe control (fun () -> Conversion.redepth_conversion ~control Conversion.beta_conversion term)
let apply operation arguments = make_applications (operation, arguments)
let variables = List.map (fun name -> make_variable (name, nat_type))
let statement ~addition ~powers_of_two ~remainder =
  let m, n, d = match variables ["m"; "n"; "d"] with [m;n;d] -> m,n,d | _ -> assert false in
  let add m n = apply addition [m;n] and power n = apply powers_of_two [n]
  and residue n d = apply remainder [n;d] in
  let next = make_successor (residue n d) in
  let reset = make_equation (next, d) in
  make_conjunctions [
    make_forall (n, make_equation (add zero_term n, n));
    make_iterated_forall ([m;n], make_equation (add (make_successor m) n, make_successor (add m n)));
    make_equation (power zero_term, make_successor zero_term);
    make_forall (n, make_equation (power (make_successor n), add (power n) (power n)));
    make_forall (d, make_equation (residue zero_term d, zero_term));
    make_iterated_forall ([n;d], make_implication (reset, make_equation (residue (make_successor n) d, zero_term)));
    make_iterated_forall ([n;d], make_implication (make_negation reset, make_equation (residue (make_successor n) d, next)))
  ]
let expand ?control ?(fixed = []) signature theorem =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  if not (Signature.admits signature theorem && hypotheses theorem = []
          && List.for_all (fun variable -> List.exists (term_equal variable) fixed) (context theorem)) then
    refuse "certificate is not a closed theorem of the current signature";
  let head, arguments = strip_applications (conclusion theorem) in
  let name, _ = match as_constant head with Some matched -> matched | None -> refuse "certificate must apply an actual defined predicate" in
  let definition = match Kernel.definition signature name with
    | Some theorem -> theorem | None -> refuse "predicate has no checked definition" in
  let source = left_side (conclusion definition) in
  let definition = instantiate_type_variables (type_match (type_of source) (type_of head) []) definition in
  if not (term_equal (left_side (conclusion definition)) head) then refuse "definition has a different nominal predicate";
  let applied = List.fold_left (fun proof argument ->
      Search_control.step control; Conversion.apply_to_theorem proof argument) definition arguments in
  let reduced = transitivity applied (beta_normalise ~control (right_side (conclusion applied))) in
  definition, equality_modus_ponens reduced theorem
let validate ?control signature model =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let unary = make_function_type (nat_type,nat_type) in
  List.iter (fun (term, ty) ->
      Search_control.step control;
      if not (Signature.admits_term signature term && free_variables term = [] && term_type_variables term = []
              && type_equal (type_of term) ty) then refuse "operations must be closed actual natural functions in the current signature")
    [model.addition, make_function_type (nat_type,unary); model.powers_of_two,unary;
     model.remainder,make_function_type (nat_type,unary)];
  let definition, laws = expand ~control signature model.certificate.theorem in
  let expected = statement ~addition:model.addition ~powers_of_two:model.powers_of_two ~remainder:model.remainder in
  let expected = right_side (conclusion (beta_normalise ~control expected)) in
  if not (alpha_equal expected (conclusion laws)
          && compare_thm definition model.definition = 0 && compare_thm laws model.laws = 0) then
    refuse "certificate does not prove the required initial-Nat constructor laws";
  (* The evaluation law holds of every model of the certificate's predicate:
     its premise applies that predicate to three variables. What it concludes
     is checked where it is used, by the proofs that rest on it. *)
  Option.iter (fun (evaluation : evidence) ->
      Search_control.step control;
      let theorem = evaluation.theorem in
      if not (Signature.admits signature theorem && hypotheses theorem = [] && context theorem = []
              && free_variables (conclusion theorem) = []) then
        refuse "evaluation law is not a closed theorem of the current signature";
      let premise = match snd (strip_forall (conclusion theorem)) with
        | statement when is_implication statement -> fst (destruct_implication statement)
        | _ -> refuse "evaluation law is not stated under an arithmetic-model premise" in
      let predicate, arguments = strip_applications premise in
      if not (List.length arguments = 3 && List.for_all is_variable arguments
              && term_equal predicate (fst (strip_applications (conclusion model.certificate.theorem)))) then
        refuse "evaluation law is not stated over every model of the certificate's predicate") model.evaluation
let make ?control ?evaluation signature certificate =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let _, arguments = strip_applications (conclusion certificate.theorem) in
  let addition,powers_of_two,remainder = match arguments with [a;p;r] -> a,p,r
    | _ -> refuse "certificate must bind three actual arithmetic functions" in
  let definition,laws = expand ~control signature certificate.theorem in
  let model = {addition;powers_of_two;remainder;certificate;definition;laws;evaluation} in
  validate ~control signature model; model
let admit ?control ~bound signature model =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  validate ~control signature model;
  List.iter (fun theorem -> Search_control.step control;
      if not (World.leq (grade theorem) bound) then refuse "evidence exceeds the selected world")
    (model.certificate.theorem :: model.definition :: model.laws
     :: Option.to_list (Option.map (fun (evaluation : evidence) -> evaluation.theorem) model.evaluation));
  List.iter (fun operation -> if not (World.leq (term_support operation) bound) then refuse "operation exceeds the selected world")
    [model.addition;model.powers_of_two;model.remainder]
let addition model = model.addition
let powers_of_two model = model.powers_of_two
let remainder model = model.remainder
let certificate model = model.certificate
let definition model = model.definition
let laws model = model.laws
let evaluation model = model.evaluation
let same_evidence (a : evidence) (b : evidence) = compare_thm a.theorem b.theorem = 0 && a.fact = b.fact
let same a b = same_evidence a.certificate b.certificate && Option.equal same_evidence a.evaluation b.evaluation
let map_origins relocate model =
  let relocated (evidence : evidence) = match evidence.origin with
    | None -> evidence
    | Some origin -> let current = relocate origin in
        if current == origin then evidence else {evidence with origin = Some current} in
  let certificate = relocated model.certificate and evaluation = Option.map relocated model.evaluation in
  if certificate == model.certificate && Option.equal (==) evaluation model.evaluation then model
  else {model with certificate; evaluation}
let representation model ~width ~encode ~decode =
  let source_type, _ = destruct_function_type (type_of encode) in
  let value = make_variable ("value",source_type) in
  let number = make_variable ("number",nat_type) and complement = make_variable ("complement",nat_type) in
  let encoded = apply encode [value] and modulus = apply model.powers_of_two [width] in
  make_conjunctions [
    make_negation (make_equation (width,zero_term));
    make_forall (value, make_exists (complement,
      make_equation (apply model.addition [make_successor encoded;complement],modulus)));
    make_forall (number, make_equation (apply encode [apply decode [number]],apply model.remainder [number;modulus]));
    make_forall (value,make_equation (apply decode [encoded],value))
  ]
