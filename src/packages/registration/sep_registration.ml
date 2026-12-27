[@@@warning "+4"]

(** The handler of [register separation_entailment]; see the interface. *)

open Kernel

let handler = Sep_vocabulary.handler

let term_roles : Registration_handler.role list = [
  {role = "entails"; description = "the entailment of assertions, of type A → A → prop"; required = true};
  {role = "star"; description = "separating conjunction, of type A → A → A"; required = true};
  {role = "emp"; description = "the empty assertion, of type A"; required = true};
  {role = "pure"; description = "the assertion of a proposition, of type prop → A"; required = false};
  {role = "exists"; description = "the existential assertion of a family, of type (ι → A) → A"; required = false};
  {role = "true"; description = "the assertion every resource satisfies, of type A"; required = false};
  {role = "wand"; description = "the separating implication, of type A → A → A"; required = false};
  {role = "forall"; description = "the universal assertion of a family, of type (ι → A) → A"; required = false};
  {role = "and"; description = "the conjunction of assertions, of type A → A → A"; required = false};
  {role = "later"; description = "the later modality, of type A → A"; required = false};
  {role = "closed"; description = "the assertions the later modality may be put on, of type A → prop"; required = false};
  {role = "persistent"; description = "the assertions that may be used more than once, of type A → prop"; required = false};
]

(* The laws by role, in the order the registry stores them, with the term
   role each needs. *)
let fact_roles = [
  "reflexive", None; "transitive", None; "monotone", None; "commute", None; "associate", None;
  "associate_back", None; "unit_intro", None; "unit_elim", None; "pure_intro", Some "pure";
  "pure_elim", Some "pure"; "exists_intro", Some "exists"; "exists_elim", Some "exists";
  "exists_frame", Some "exists"; "true_intro", Some "true"; "wand_intro", Some "wand";
  "wand_elim", Some "wand"; "forall_intro", Some "forall"; "and_intro", Some "and";
  "later_mono", Some "later"; "later_star", Some "later"; "later_intro", Some "closed";
  "duplicate", Some "persistent";
]

let optional_facts = ["unit_elim"]

(* {1 Shapes} *)

let apply f arguments = Syntax.make_applications (f, arguments)

(* A term of a required role, which {!Registration} has checked is bound. *)
let required terms role = match List.assoc_opt role terms with
  | Some term -> term
  | None -> Internal_error.violated ("a separation-logic vocabulary lacks its required " ^ role)

(* A shape: the roles a law of it serves, the first primarily and the rest
   only where no other law serves them; its variables; the premises its
   statement ends with; and its conclusion. *)
type shape = { roles : string list; variables : term list; premises : term list; conclusion : term }

(* The shapes of the laws over the vocabulary's terms, with [assertion]
   the assertions' type. *)
let shapes ~assertion terms =
  let term role = List.assoc_opt role terms in
  let entails a b = apply (required terms "entails") [a; b] in
  let star a b = apply (required terms "star") [a; b] in
  let emp = required terms "emp" in
  let v name = make_variable (name, assertion) in
  let p = v "P" and q = v "Q" and r = v "R" and p' = v "P'" and q' = v "Q'" in
  let shape ?(premises = []) roles variables conclusion = {roles; variables; premises; conclusion} in
  let both roles variables a b = [shape [Internal_error.head roles] variables (entails a b); shape roles variables (Syntax.make_equation (a, b))] in
  let core =
    [shape ["reflexive"] [p] (entails p p);
     shape ["transitive"] [p; q; r] ~premises:[entails p q; entails q r] (entails p r);
     shape ["monotone"] [p; p'; q; q'] ~premises:[entails p p'; entails q q'] (entails (star p q) (star p' q'))]
    @ both ["commute"] [p; q] (star p q) (star q p)
    @ [shape ["associate"] [p; q; r] (entails (star (star p q) r) (star p (star q r)));
       shape ["associate_back"] [p; q; r] (entails (star p (star q r)) (star (star p q) r));
       shape ["associate"; "associate_back"] [p; q; r] (Syntax.make_equation (star (star p q) r, star p (star q r)));
       shape ["associate"; "associate_back"] [p; q; r] (Syntax.make_equation (star p (star q r), star (star p q) r));
       shape ["unit_intro"] [p] (entails p (star emp p));
       shape ["unit_elim"] [p] (entails (star emp p) p);
       shape ["unit_elim"; "unit_intro"] [p] (Syntax.make_equation (star emp p, p));
       shape ["unit_elim"; "unit_intro"] [p] (Syntax.make_equation (p, star emp p))] in
  let pure = match term "pure" with
    | None -> []
    | Some pure ->
        let proposition = make_variable ("p", prop_type) in
        let pure_star = star (apply pure [proposition]) p in
        let premise = Syntax.make_implication (proposition, entails p q) in
        [shape ["pure_intro"] [proposition; p] ~premises:[proposition] (entails p pure_star);
         shape ["pure_elim"] [proposition; p; q] ~premises:[premise] (entails pure_star q);
         shape ["pure_elim"] [proposition; p; q] (Syntax.make_equation (entails pure_star q, premise))] in
  let exists = match term "exists" with
    | None -> []
    | Some exists ->
        let index = fst (Syntax.destruct_function_type (fst (Syntax.destruct_function_type (type_of exists)))) in
        let family = make_variable ("F", Syntax.make_function_type (index, assertion)) in
        let i = make_variable ("i", index) in
        let some body = apply exists [body] in
        let framed = some (make_abstraction (i, star (apply family [i]) q)) in
        [shape ["exists_intro"] [family; i] (entails (apply family [i]) (some family));
         shape ["exists_elim"] [family; q] ~premises:[Syntax.make_forall (i, entails (apply family [i]) q)]
           (entails (some family) q);
         shape ["exists_frame"] [family; q] (entails (star (some family) q) framed);
         shape ["exists_frame"] [family; q] (Syntax.make_equation (star (some family) q, framed));
         shape ["exists_frame"] [family; q] (Syntax.make_equation (framed, star (some family) q))] in
  let true_ = match term "true" with
    | None -> []
    | Some true_ -> [shape ["true_intro"] [p] (entails p true_)] in
  let wand = match term "wand" with
    | None -> []
    | Some wand ->
        let implies a b = apply wand [a; b] in
        [shape ["wand_intro"] [p; q; r] ~premises:[entails (star p q) r] (entails p (implies q r));
         shape ["wand_intro"] [p; q; r] (Syntax.make_equation (entails (star p q) r, entails p (implies q r)));
         shape ["wand_elim"] [p; q] (entails (star (implies p q) p) q)] in
  let forall = match term "forall" with
    | None -> []
    | Some forall ->
        let index = fst (Syntax.destruct_function_type (fst (Syntax.destruct_function_type (type_of forall)))) in
        let family = make_variable ("F", Syntax.make_function_type (index, assertion)) in
        let i = make_variable ("i", index) in
        [shape ["forall_intro"] [p; family] ~premises:[Syntax.make_forall (i, entails p (apply family [i]))]
           (entails p (apply forall [family]))] in
  let and_ = match term "and" with
    | None -> []
    | Some conjunction ->
        [shape ["and_intro"] [p; q; r] ~premises:[entails p q; entails p r] (entails p (apply conjunction [q; r]))] in
  let later = match term "later" with
    | None -> []
    | Some later ->
        let next a = apply later [a] in
        [shape ["later_mono"] [p; q] ~premises:[entails p q] (entails (next p) (next q));
         shape ["later_star"] [p; q] (entails (star (next p) (next q)) (next (star p q)));
         shape ["later_star"] [p; q] (Syntax.make_equation (next (star p q), star (next p) (next q)));
         shape ["later_star"] [p; q] (Syntax.make_equation (star (next p) (next q), next (star p q)))]
        @ match term "closed" with
        | None -> []
        | Some closed -> [shape ["later_intro"] [p] ~premises:[apply closed [p]] (entails p (next p))] in
  let persistent = match term "persistent" with
    | None -> []
    | Some persistent -> [shape ["duplicate"] [p] ~premises:[apply persistent [p]] (entails p (star p p))] in
  core @ pure @ exists @ true_ @ wand @ forall @ and_ @ later @ persistent

(* The law at the vocabulary's types, if its statement has the shape: its
   premises after the side conditions and its conclusion an instance of the
   shape's, with distinct variables the law quantifies for the shape's
   variables, the vocabulary's parameters for themselves, and distinct type
   variables for the shape's. A law generic in the assertions' type, as a
   law of every set is, is taken at the vocabulary's. *)
let fits ~parameters theorem shape =
  let pattern = Syntax.make_conjunctions (shape.premises @ [shape.conclusion]) in
  let count = List.length shape.premises in
  (* A law generic in a type the assertions' type instantiates, as a law of
     every set is at a set of pairs, is first taken at that instance. *)
  let theorem =
    let _, body = Syntax.strip_forall (conclusion theorem) in
    let premises, final = Syntax.strip_implications body in
    let main = List.filteri (fun index _ -> index >= List.length premises - count) premises in
    if List.length main <> count then theorem
    else match Matching.first_order (free_variables (conclusion theorem)) (Syntax.make_conjunctions (main @ [final])) pattern with
      | exception (Matching.Match_miss _ | Refusal.Refused _) -> theorem
      | _, [] -> theorem
      | _, types -> (try instantiate_type_variables types theorem with Refusal.Refused _ -> theorem) in
  let theorem = Rewrite.types_apart_from [pattern] theorem in
  let bound, body = Syntax.strip_forall (conclusion theorem) in
  let premises, final = Syntax.strip_implications body in
  let main = List.filteri (fun index _ -> index >= List.length premises - count) premises in
  if List.length main <> count then None
  else
    let target = Syntax.make_conjunctions (main @ [final]) in
    match Matching.first_order [] pattern target with
    | exception (Matching.Match_miss _ | Refusal.Refused _) -> None
    | terms, types ->
        let type_images = List.map fst types in
        if not (List.for_all is_type_variable type_images
                && List.length (List.sort_uniq type_compare type_images) = List.length type_images) then None
        else
          let inverse = List.filter_map (fun (image, (variable : type_variable)) ->
              if type_equal image (variable :> simple_type) then None
              else Some ((variable :> simple_type), to_type_variable image)) types in
          match instantiate_type_variables inverse theorem with
          | exception Refusal.Refused _ -> None
          | theorem ->
              let at = instantiate inverse in
              let image variable = Option.map (fun (image, _) -> Matching.eta_norm (at image))
                  (List.find_opt (fun (_, var) -> alpha_equal (var_term var) (instantiate types variable)) terms) in
              let bound = List.map at bound in
              let images = List.map image shape.variables in
              let own parameter = match image parameter with
                | None -> true
                | Some image -> alpha_equal image parameter in
              if List.for_all own parameters
                 && List.for_all (function Some image -> Syntax.term_member image bound | None -> false) images
                 && List.length (Syntax.variable_set (List.filter_map Fun.id images)) = List.length images
              then Some theorem else None

(* {1 The handler} *)

let fail message = Refusal.refuse ("register " ^ handler ^ ": " ^ message)

(* The terms at the assertions' type, which the empty assertion's fixes: a
   generic term, such as an entailment stated for every type, is taken at
   it. A term no instance of whose type is the role's is refused. *)
let typed_terms ~show_type ~show terms =
  let assertion = type_of (required terms "emp") in
  let arrow a b = Syntax.make_function_type (a, b) in
  let fit role expected term =
    match Syntax.type_match_opt (type_of term) expected [] with
    | None ->
        fail (Printf.sprintf "%s = %s must have type %s, not %s" role (show term) (show_type expected)
                (show_type (type_of term)))
    | Some instance -> instantiate instance term in
  let expected role term = match role with
    | "entails" -> arrow assertion (arrow assertion prop_type)
    | "star" | "wand" | "and" -> arrow assertion (arrow assertion assertion)
    | "pure" -> arrow prop_type assertion
    | "later" -> arrow assertion assertion
    | "closed" | "persistent" -> arrow assertion prop_type
    | "exists" | "forall" ->
        let index = match Option.bind (Syntax.as_function_type (type_of term)) (fun (domain, _) -> Syntax.as_function_type domain) with
          | Some (index, _) when is_type_variable index && not (List.exists (type_equal index) (type_variables assertion)) -> index
          | _ ->
              fail (Printf.sprintf "%s = %s must have type (ι → %s) → %s for a type variable ι not in %s"
                      role (show term) (show_type assertion) (show_type assertion) (show_type assertion)) in
        arrow (arrow index assertion) assertion
    | _ -> assertion in
  assertion, List.map (fun (role, term) -> role, fit role (expected role term) term) terms

let name = handler

let roles = term_roles

let accept environment ~scope ~parameters ~terms ~facts =
  let syntax = Environment.syntax environment in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let assertion, terms = typed_terms ~show_type ~show terms in
  let shapes = shapes ~assertion terms in
  let placed = List.map (fun theorem ->
      match List.find_map (fun shape -> Option.map (fun theorem -> shape.roles, theorem) (fits ~parameters theorem shape))
              shapes with
      | Some placed -> placed
      | None ->
          fail (Printf.sprintf "the fact %s has none of the shapes of the handler's laws" (show (conclusion theorem))))
      facts in
  let primary = List.filter_map (fun (roles, theorem) -> match roles with
      | role :: _ -> Some (role, theorem)
      | [] -> None) placed in
  List.iteri (fun index (role, _) ->
      if List.exists (fun (other, _) -> other = role) (List.filteri (fun earlier _ -> earlier < index) primary) then
        fail (Printf.sprintf "two facts are given for the law %s" role)) primary;
  let secondary role = List.find_map (fun (roles, theorem) ->
      match roles with
      | _ :: others when List.mem role others -> Some (role, theorem)
      | _ -> None) placed in
  let laws = List.filter_map (fun (role, needs) ->
      let bound = match needs with None -> true | Some term -> List.mem_assoc term terms in
      match List.assoc_opt role primary with
      | Some theorem -> Some (role, theorem)
      | None ->
          match secondary role with
          | Some law -> Some law
          | None when bound && not (List.mem role optional_facts) ->
              let primary shape = match shape.roles with first :: _ -> first = role | [] -> false in
              let shape = match List.find_opt primary shapes with
                | Some shape -> shape
                | None -> Internal_error.violated ("a separation-logic law has no shape: " ^ role) in
              fail (Printf.sprintf "no fact given is the law %s, %s%s" role
                      (String.concat "" (List.map (fun premise -> show premise ^ " ⇒ ") shape.premises))
                      (show shape.conclusion))
          | None -> None) fact_roles in
  let ordered = List.filter_map (fun (role : Registration_handler.role) ->
      Option.map (fun term -> role.role, term) (List.assoc_opt role.role terms)) term_roles in
  ({terms = ordered; facts = laws} : Derivation_registry.bindings)
