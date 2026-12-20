[@@@warning "+4"]

(** Working with comprehension types: the laws returned by the kernel's type
    definition principle, specialised to particular elements. *)

open Kernel
open Syntax
open Conversion
open Logic

type t = { ty : simple_type; rep : term; injective : thm; range : thm }

(** Make unused parameters visible to the kernel's comprehension rule without
    requiring values of those types. Universal truth holds even at an empty
    type. The equality removes the guards from the public range theorem. *)
let with_phantom_parameters parameters predicate =
  let occurring = term_type_variables predicate in
  let phantom = List.filter (fun parameter -> not (type_member parameter occurring)) parameters in
  let host =
    match as_function_type (type_of predicate) with
    | Some (host, result) when type_equal result prop_type -> Some host
    | _ -> None in
  match phantom, host with
  | [], _ | _, None -> predicate, None
  | _, Some host ->
      let guards = List.map (fun parameter ->
          generalise (make_variable ("phantom", parameter)) truth) phantom |> list_conj in
      let value = make_variable ("represented", host) in
      let member = make_application (predicate, value) in
      let guarded = make_conjunction (member, conclusion guards) in
      let padded = make_abstraction (value, guarded) in
      let erase = implication_antisymmetry_rule
          (discharge guarded (left_conjunct (assumption guarded)))
          (discharge member (conj (assumption member) guards)) in
      let equation = transitivity (beta_conversion (make_application (padded, value))) erase in
      padded, Some (value, equation)

let define signature (spec : Subtype_spec.t) =
  let parameters = List.map make_type_variable spec.parameters in
  let sorted = List.sort_uniq type_compare parameters in
  if List.compare_lengths sorted parameters <> 0 then Refusal.refuse "subtype: the type parameters must be distinct";
  if not (List.for_all (fun variable -> type_member variable sorted) (term_type_variables spec.predicate)) then
    Refusal.refuse "subtype: parameters must name every free type variable of the predicate";
  (match free_variables spec.predicate with
   | [] -> ()
   | variables -> Refusal.refuse ("subtype: the predicate has the free variable"
                            ^ (if List.length variables = 1 then " " else "s ")
                            ^ String.concat ", " (List.map (fun v -> fst (destruct_variable v)) variables)));
  let predicate, erase = with_phantom_parameters parameters spec.predicate in
  let signature, (injective, range) = new_basic_type_definition signature
      ~type_name:(Ident.to_string spec.name) ~rep_name:(Ident.to_string spec.representation) ~parameters
      predicate in
  let range = match erase with
    | None -> range
    | Some (value, equation) -> generalise value (transitivity (sym equation) (specialise value range)) in
  let rep = make_constant signature (Ident.to_string spec.representation, []) in
  signature, {ty = fst (destruct_function_type (type_of rep)); rep; injective; range}

let declared signature symbol =
  match type_definition signature symbol.name with
  | Some (rep_name, injective, range)
    when (match type_symbol_opt signature symbol.name with Some found -> symbol_equal found symbol | None -> false) ->
      let rep = make_constant signature (rep_name, []) in
      Some {ty = fst (destruct_function_type (type_of rep)); rep; injective; range}
  | _ -> None

let instantiate theta st =
  { ty = substitute_types theta st.ty; rep = instantiate theta st.rep;
    injective = instantiate_type_variables theta st.injective; range = instantiate_type_variables theta st.range }

(** A predicate need not be an abstraction: [define] accepts any closed one,
    and only an abstraction applied to [c] is a redex to reduce. *)
let of_type signature ty = match ty with
  | Type_application (symbol, _, _) ->
      Option.map (fun st -> instantiate (type_match st.ty ty []) st) (declared signature symbol)
  | Type_variable _ -> None

let range_at st c =
  let law = specialise c st.range in
  (* Only a beta-redex is reduced. *)
  match[@warning "-4"] left_side (conclusion law) with
  | Application (Abstraction _, _, _) -> conversion_rule (operator_conversion (operand_conversion beta_conversion)) law
  | _ -> law

let unique_rep st c =
  let x = variant [ c ] (make_variable ("x", st.ty)) in
  let y = variant [ c; x ] (make_variable ("y", st.ty)) in
  let hyp = make_conjunction (make_equation (make_application (st.rep, x), c), make_equation (make_application (st.rep, y), c)) in
  let c1, c2 = conjunct_pair (assumption hyp) in
  let inj = specialise y (specialise x st.injective) in
  generalise x (generalise y (discharge hyp (modus_ponens inj (transitivity c1 (sym c2)))))

let unique_element st c member =
  uexists_intro (equality_modus_ponens (range_at st c) member) (unique_rep st c)

let member_rep st x =
  let rep_x = make_application (st.rep, x) in
  let s = variant [ rep_x ] (make_variable ("s", st.ty)) in
  let witness = exists (make_exists (s, make_equation (make_application (st.rep, s), rep_x))) x (reflexive rep_x) in
  equality_modus_ponens (sym (range_at st rep_x)) witness

let rep_inj_eq st =
  let a = make_variable ("a", st.ty) and b = make_variable ("b", st.ty) in
  let h = make_equation (make_application (st.rep, a), make_application (st.rep, b)) and e = make_equation (a, b) in
  generalise_list [ a; b ]
    (implication_antisymmetry_rule
       (discharge h (modus_ponens (specialise_list [ a; b ] st.injective) (assumption h)))
       (discharge e (apply_to_term st.rep (assumption e))))

let restore ~ty ~rep ~injective ~range = {ty; rep; injective; range}
