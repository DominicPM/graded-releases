[@@@warning "+4"]

open Graded
open Kernel

type field = {observation : Source_codata.observation; indices : term list; body : term}
type t = {constant : term; codata : Source_codata.t; parameters : term list; fields : field list; equations : thm}

let malformed detail = Error [Problem.make Problem.CorecursionEquations detail]

let distinct terms =
  List.for_all is_variable terms &&
  List.for_all (fun term -> List.length (List.filter (term_equal term) terms) = 1) terms

(* An equation [⊢ o v = r] for an observation [o] with indices, as the
   corecursor's law states a nested observation such as a partial tree's
   [child], applied to fresh index variables and beta-reduced:
   [⊢ o v i₁ … iₖ = r i₁ … iₖ]. *)
let saturated theory equation =
  match Syntax.as_equation (conclusion equation) with
  | None -> equation
  (* Only a constant applied to arguments is rewritten. *)
  | Some (left, _) -> match[@warning "-4"] Syntax.strip_applications left with
    | (Constant _ as head), _ :: given ->
        (match Source_codata.observation theory head with
         | Some (_, observation) when List.compare_lengths given observation.indices < 0 ->
             let missing = List.filteri (fun position _ -> position >= List.length given) observation.indices in
             let avoid = ref (free_variables (conclusion equation)) in
             let indices = List.mapi (fun position ty ->
                 let index = Extraction_proof.apart !avoid ("index" ^ string_of_int position) ty in
                 avoid := index :: !avoid; index) missing in
             Conversion.beta_rule (List.fold_left Conversion.apply_to_theorem equation indices)
         | _ -> equation)
    | _ -> equation

(* One observation equation [⊢ ∀vs. o (f a₁ … aₙ) i₁ … iₖ = r] with its own
   variables, read at the parameters of the first equation and at index
   variables apart from them. [None] when the equation is not of this shape. *)
let observed theory constant equation =
  let variables, _ = Syntax.strip_forall (conclusion equation) in
  let equation = saturated theory (Logic.specialise_list variables equation) in
  match Syntax.as_equation (conclusion equation) with
  | None -> None
  | Some (left, body) -> match Source_codata.observe theory left with
  | None -> None
  | Some (codata, observation, value, indices) ->
      match Syntax.strip_applications value with
      | head, parameters when term_equal head constant && distinct (parameters @ indices) &&
                              free_variables_within (parameters @ indices) body ->
          Some (codata, observation, parameters, indices, body, equation)
      | _ -> None

let read theory constant equations =
  match List.map (observed theory constant) equations with
  | [] -> None
  | found when List.exists Option.is_none found -> None
  | found ->
      let found = List.filter_map Fun.id found in
      let (codata : Source_codata.t), _, parameters, _, _, _ = Internal_error.head found in
      let same ((other : Source_codata.t), _, others, _, _, _) =
        type_equal other.ty codata.ty && List.compare_lengths others parameters = 0 &&
        List.for_all2 (fun left right -> type_equal (type_of left) (type_of right)) others parameters in
      if not (List.for_all same found) then
        Some (malformed "corecursive equations disagree on the parameters or codata type of their function") else
      let covered (observation : Source_codata.observation) =
        List.filter (fun (_, (other : Source_codata.observation), _, _, _, _) -> other.position = observation.position) found in
      match List.find_opt (fun observation -> List.compare_length_with (covered observation) 1 <> 0) codata.observations with
      | Some observation ->
          Some (malformed (Printf.sprintf "corecursive equations must state the observation %s exactly once" observation.name))
      | None ->
          let fields = List.map (fun observation ->
              let _, observation, others, indices, _, equation = Internal_error.head (covered observation) in
              let avoid = ref parameters in
              let fresh index =
                let name, ty = Syntax.destruct_variable index in
                let renamed = Extraction_proof.apart !avoid name ty in
                avoid := renamed :: !avoid; renamed in
              let renamed = List.map fresh indices in
              let equation = instantiate_variables
                  (List.combine (parameters @ renamed) (List.map to_variable (others @ indices))) equation in
              let _, body = Syntax.destruct_equation (conclusion equation) in
              {observation; indices = renamed; body}, Logic.generalise_list renamed equation) codata.observations in
          let equations = Logic.generalise_list parameters (Logic.list_conj (List.map snd fields)) in
          Some (Ok {constant; codata; parameters; fields = List.map fst fields; equations})

let copatterns theory constant symbol =
  (* Only a corecursive entry with copatterns counts. *)
  match Code_registry.find (Theory.environment theory).code symbol with
  | None -> None
  | Some entry ->
  match entry.kind with
  | Corecursive (_ :: _ as copatterns) ->
      Code_registry.validate (Theory.signature theory) entry;
      let substitution = Syntax.type_match entry.presentation.signature (type_of constant) [] in
      read theory constant (List.map (instantiate_type_variables substitution) copatterns)
  | Corecursive [] | Plain | Structural | Well_founded _ -> None

let corecursor theory constant =
  let rec result ty = match Syntax.as_function_type ty with
    | None -> ty
    | Some (_, range) -> result range in
  match Source_codata.find theory (result (type_of constant)) with
  | None -> None
  | Some codata ->
      match Syntax.type_match_opt (type_of codata.unfold) (type_of constant) [] with
      | None -> None
      | Some substitution when term_equal (instantiate substitution codata.unfold) constant ->
          read theory constant (List.map (instantiate_type_variables substitution) codata.unfold_simps)
      | Some _ -> None

(* Only a constant is registered here. *)
let[@warning "-4"] find theory constant = match constant with
  | Constant (symbol, _) ->
      (match copatterns theory constant symbol with
       | Some found -> Some found
       | None -> corecursor theory constant)
  | _ -> None

let statement corecursion =
  let applied = Syntax.make_applications (corecursion.constant, corecursion.parameters) in
  let field {observation; indices; body} =
    Syntax.make_iterated_forall (indices, Syntax.make_equation
      (Syntax.make_applications (observation.constant, applied :: indices), body)) in
  Syntax.make_iterated_forall (corecursion.parameters, Syntax.make_conjunctions (List.map field corecursion.fields))
