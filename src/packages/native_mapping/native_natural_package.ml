[@@@warning "+4"]

open Kernel
open Syntax

type role = Native_natural_spec.role =
  | Addition | Subtraction | Multiplication | Equality | Comparison | Division | Numeral
type law = {role : role; fact : Ident.t; theorem : thm; definition : thm; auxiliary : thm list;
            origin : Source.range option}
type target = Native_datatype_package.target = {backend : string; origin : Source.range option}
type entry = {name : Ident.t; laws : law list; truth : term option; pair : term option;
              targets : target list; origin : Source.range option}
let refuse message = Refusal.refuse ("native mapping: " ^ message)
let role_keyword = Native_natural_spec.role_keyword
let roles = Native_natural_spec.roles
let rank role =
  let rec index position = function
    | [] -> assert false
    | candidate :: rest -> if candidate = role then position else index (position + 1) rest in
  index 0 roles

let binary_type result = make_function_type (nat_type, make_function_type (nat_type, result))
let variable name ty = make_variable (name, ty)
let apply = make_applications
let forall variables body = List.fold_right (fun variable body -> make_forall (variable, body)) variables body

(* The constructor-anchored bodies of the laws, as lambda abstractions over the
   operations they describe. *)
let addition_body addition =
  let m = variable "m" nat_type and n = variable "n" nat_type in
  make_abstraction (addition, make_conjunction (
      forall [n] (make_equation (apply (addition, [zero_term; n]), n)),
      forall [m; n] (make_equation (apply (addition, [make_successor m; n]),
          make_successor (apply (addition, [m; n]))))))
let subtraction_body subtract =
  let m = variable "m" nat_type and n = variable "n" nat_type in
  make_abstraction (subtract, make_conjunction (
      forall [n] (make_equation (apply (subtract, [zero_term; n]), zero_term)),
      make_conjunction (
          forall [m] (make_equation (apply (subtract, [make_successor m; zero_term]), make_successor m)),
          forall [m; n] (make_equation (apply (subtract, [make_successor m; make_successor n]),
              apply (subtract, [m; n]))))))
let multiplication_body addition multiplication =
  let m = variable "m" nat_type and n = variable "n" nat_type in
  make_abstractions ([addition; multiplication], make_conjunction (
      forall [n] (make_equation (apply (multiplication, [zero_term; n]), zero_term)),
      forall [m; n] (make_equation (apply (multiplication, [make_successor m; n]),
          apply (addition, [n; apply (multiplication, [m; n])])))))
let equality_body truth equal =
  let m = variable "m" nat_type and n = variable "n" nat_type in
  make_abstraction (equal, forall [m; n] (make_equation (
      make_equation (apply (equal, [m; n]), truth), make_equation (m, n))))
let comparison_body truth addition compare =
  let m = variable "m" nat_type and n = variable "n" nat_type and k = variable "k" nat_type in
  make_abstractions ([addition; compare], forall [m; n] (make_equation (
      make_equation (apply (compare, [m; n]), truth),
      make_exists (k, make_equation (apply (addition, [k; m]), n)))))
let euclidean_body addition multiplication =
  let n = variable "n" nat_type and d = variable "d" nat_type and q = variable "q" nat_type
  and r = variable "r" nat_type and k = variable "k" nat_type in
  let zero = make_equation (d, zero_term) in
  make_abstractions ([addition; multiplication; n; d; q; r], make_conjunction (
      make_implication (zero, make_conjunction (make_equation (q, zero_term), make_equation (r, n))),
      make_implication (make_negation zero, make_conjunction (
          make_equation (apply (addition, [apply (multiplication, [d; q]); r]), n),
          make_exists (k, make_equation (apply (addition, [k; make_successor r]), d))))))
let division_body pair euclidean addition multiplication divide =
  let n = variable "n" nat_type and d = variable "d" nat_type
  and q = variable "q" nat_type and r = variable "r" nat_type in
  make_abstractions ([addition; multiplication; divide], forall [n; d; q; r] (make_implication (
      make_equation (apply (divide, [n; d]), apply (pair, [q; r])),
      apply (euclidean, [addition; multiplication; n; d; q; r]))))
(* The prover's own binary numeral digits, which the parser produces. *)
let digits signature =
  let digit name =
    if not (declares_constant signature name) then refuse "binary numerals are unavailable for the numeral law";
    make_constant signature (name, []) in
  digit "Prelude.Num.One", digit "Prelude.Num.Bit0", digit "Prelude.Num.Bit1"
let numeral_body (one, bit0, bit1) addition value =
  let n = variable "n" (type_of one) in
  let at digits = make_application (value, digits) in
  let double = apply (addition, [at n; at n]) in
  make_abstractions ([addition; value], make_conjunction (
      make_equation (at one, make_successor zero_term),
      make_conjunction (
          forall [n] (make_equation (at (make_application (bit0, n)), double)),
          forall [n] (make_equation (at (make_application (bit1, n)), make_successor double)))))

let closed ?bound control signature theorem =
  Search_control.step control;
  if not (List.is_empty (hypotheses theorem) && List.is_empty (Kernel.context theorem)
          && Signature.admits signature theorem
          && Option.fold ~none:true ~some:(fun bound -> World.leq (grade theorem) bound) bound) then
    refuse "natural law evidence must be closed, admitted and available in the requested world"
let defined signature head =
  let name, _ = match as_constant head with Some matched -> matched | None -> refuse "a natural law is not headed by a constant" in
  match Kernel.definition signature name with
  | Some theorem -> theorem
  | None -> refuse ("natural law " ^ name ^ " has no checked definition")
(* A definition [c = body] at the instance [head] of [c]. *)
let defines definition head body =
  let defined_head, _ = destruct_equation (conclusion definition) in
  let substitution = match type_match_opt (type_of defined_head) (type_of head) [] with Some matched -> matched | None -> [] in
  alpha_equal (conclusion (instantiate_type_variables substitution definition)) (make_equation (head, body))

let law ?control signature ~role ~fact ~theorem ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  closed control signature theorem;
  let head, _ = strip_applications (conclusion theorem) in
  let definition = defined signature head in
  closed control signature definition;
  (* The Euclidean decomposition is the head of the division law's consequent. *)
  let auxiliary = match role with
    | Division ->
        let body = right_side (conclusion definition) in
        let _, body = strip_abstractions body in
        let _, body = strip_forall body in
        if not (is_implication body) then refuse "the division law is not an implication";
        let euclidean, _ = strip_applications (snd (destruct_implication body)) in
        let euclidean_definition = defined signature euclidean in
        closed control signature euclidean_definition;
        [euclidean_definition]
    | Addition | Subtraction | Multiplication | Equality | Comparison | Numeral -> [] in
  {role; fact; theorem; definition; auxiliary; origin}

let operands law = snd (strip_applications (conclusion law.theorem))
let law_head law = fst (strip_applications (conclusion law.theorem))
let law_type arguments = List.fold_right (fun argument result -> make_function_type (argument, result)) arguments prop_type

let check ?bound control signature entry =
  Search_control.step control;
  if entry.targets = [] then refuse "a package requires at least one target";
  ignore (List.fold_left (fun seen (target : target) ->
      Search_control.step control;
      if target.backend = "" || String.length target.backend > 200 || List.mem target.backend seen then
        refuse "target backend identifiers must be nonempty and distinct";
      target.backend :: seen) [] entry.targets);
  ignore (List.fold_left (fun previous law ->
      if rank law.role <= previous then refuse "natural laws are listed once each, in role order";
      rank law.role) (-1) entry.laws);
  List.iter (fun law ->
      List.iter (closed ?bound control signature) (law.theorem :: law.definition :: law.auxiliary)) entry.laws;
  let find role = List.find_opt (fun law -> law.role = role) entry.laws in
  let addition_variable = variable "addition" (binary_type nat_type)
  and multiplication_variable = variable "multiplication" (binary_type nat_type) in
  let bound_addition = Option.map (fun law -> match operands law with
      | [addition] -> addition | _ -> refuse "the addition law has one operand") (find Addition) in
  let bound_multiplication = Option.map (fun law -> match operands law with
      | [_; multiplication] -> multiplication | _ -> refuse "the multiplication law has two operands") (find Multiplication) in
  let over_addition law actual = match bound_addition with
    | Some addition when term_equal addition actual -> ()
    | _ -> refuse ("the " ^ role_keyword law.role ^ " law is not stated over the bound addition") in
  let expect law arguments body auxiliary =
    if not (type_equal (type_of (law_head law)) (law_type arguments)) then
      refuse ("the " ^ role_keyword law.role ^ " law has a different type");
    if not (defines law.definition (law_head law) body) then
      refuse ("the " ^ role_keyword law.role ^ " law does not have its constructor-anchored definition");
    if not (List.length auxiliary = List.length law.auxiliary
            && List.for_all2 (fun (head, body) definition -> defines definition head body) auxiliary law.auxiliary) then
      refuse ("the " ^ role_keyword law.role ^ " law's decomposition does not have its constructor-anchored definition") in
  let truth law = match entry.truth with Some truth -> truth
    | None -> refuse ("the " ^ role_keyword law.role ^ " law needs the Boolean presentation of its result") in
  (* Any other pairing of a role and its operands is refused. *)
  List.iter (fun law -> match[@warning "-4"] law.role, operands law with
    | Addition, [_] -> expect law [binary_type nat_type] (addition_body addition_variable) []
    | Subtraction, [_] -> expect law [binary_type nat_type] (subtraction_body (variable "subtract" (binary_type nat_type))) []
    | Multiplication, [addition; _] ->
        over_addition law addition;
        expect law [binary_type nat_type; binary_type nat_type]
          (multiplication_body addition_variable multiplication_variable) []
    | Equality, [_] ->
        let truth = truth law in
        let test = binary_type (type_of truth) in
        expect law [test] (equality_body truth (variable "equal" test)) []
    | Comparison, [addition; _] ->
        over_addition law addition;
        let truth = truth law in
        let test = binary_type (type_of truth) in
        expect law [binary_type nat_type; test] (comparison_body truth addition_variable (variable "compare" test)) []
    | Division, [addition; multiplication; divide] ->
        over_addition law addition;
        (match bound_multiplication with
         | Some bound when term_equal bound multiplication -> ()
         | _ -> refuse "the division law is not stated over the bound multiplication");
        let pair = match entry.pair with Some pair -> pair
          | None -> refuse "the division law needs the tuple presentation of its result" in
        let product = snd (destruct_function_type (snd (destruct_function_type (type_of pair)))) in
        if not (type_equal (type_of pair) (binary_type product) && type_equal (type_of divide) (binary_type product)) then
          refuse "the division law's pair does not build its result";
        let euclidean_definition = Internal_error.head law.auxiliary in
        let euclidean = fst (destruct_equation (conclusion euclidean_definition)) in
        let predicate = make_function_type (nat_type, make_function_type (nat_type, prop_type)) in
        let euclidean = make_constant_at_type signature (fst (destruct_constant euclidean),
            make_function_type (binary_type nat_type, make_function_type (binary_type nat_type,
                make_function_type (nat_type, make_function_type (nat_type, predicate))))) in
        expect law [binary_type nat_type; binary_type nat_type; binary_type product]
          (division_body pair euclidean addition_variable multiplication_variable (variable "divide" (binary_type product)))
          [euclidean, euclidean_body addition_variable multiplication_variable]
    | Numeral, [addition; _] ->
        over_addition law addition;
        let (one, _, _) as digits = digits signature in
        let value = make_function_type (type_of one, nat_type) in
        expect law [binary_type nat_type; value] (numeral_body digits addition_variable (variable "value" value)) []
    | role, _ -> refuse ("the " ^ role_keyword role ^ " law has the wrong number of operands")) entry.laws

let make ?control signature ~name ~laws ~truth ~pair ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let entry = {name; laws; truth; pair; targets; origin} in
  check control signature entry;
  entry
let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check control signature entry)
let admit ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> check ~bound control signature entry)
let find entry role = List.find_opt (fun law -> law.role = role) entry.laws
let target entry ~backend = List.find_opt (fun (target : target) -> target.backend = backend) entry.targets
let map_origins control relocate entry =
  Search_control.step control;
  {entry with origin = Option.map relocate entry.origin;
              laws = List.map (fun (law : law) -> {law with origin = Option.map relocate law.origin}) entry.laws;
              targets = List.map (fun (target : target) -> {target with origin = Option.map relocate target.origin}) entry.targets}
let describe entry =
  {Target_mapping_package.name = entry.name; origin = entry.origin; types = [nat_type];
   terms = List.map law_head entry.laws @ Option.to_list entry.truth @ Option.to_list entry.pair;
   evidence = List.concat_map (fun law ->
       let label = role_keyword law.role ^ " law" in
       List.map (fun theorem -> {Target_mapping_package.label; theorem; origin = law.origin})
         (law.theorem :: law.definition :: law.auxiliary)) entry.laws}
let same control left right =
  Search_control.step control;
  List.equal (fun a b -> a.role = b.role && Ident.to_string a.fact = Ident.to_string b.fact) left.laws right.laws
  && List.equal (fun (a : target) (b : target) -> a.backend = b.backend) left.targets right.targets
let provider = Target_mapping_package.provider ~name:"checked-natural-presentation" ~describe
    ~validate:(fun (context : Target_mapping_package.context) entry ->
        match context.bound with
        | None -> check context.control context.signature entry
        | Some bound -> check ~bound context.control context.signature entry)
    ~same ~map_origins:map_origins
let pack = Target_mapping_package.pack provider
let project = Target_mapping_package.project provider
