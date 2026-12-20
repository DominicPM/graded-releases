[@@@warning "+4"]

open Graded
open Kernel
open Syntax
open Conversion

(* A class is the comprehension of the lawful bundles of its operations, so
   its dictionaries are subtypes over its operations record like any other.
   A datatype is found by its type's name, not by listing every datatype of
   the ancestry, which is asked of every type a program mentions. *)
let claimed (syntax : Syntax_context.t) ty symbol =
  let named = function Type_application (other, _, _) -> symbol_equal symbol other | Type_variable _ -> false in
  Option.is_some (Datatype_registry.declared_at syntax.datatypes ty)
  || List.exists (fun (_, (codata : Codata_registry.t)) -> named codata.ty) (Codata_registry.entries syntax.codata)

(* A quotient is a comprehension of classes, presented by its representatives
   rather than by its predicate-valued carrier. *)
let quotient theory symbol =
  List.exists (fun (quotient : Quotient.t) -> match quotient.ty with
      | Type_application (declared, _, _) -> symbol_equal symbol declared
      | Type_variable _ -> false) (Theory.quotients theory)

(* Only a type application can be a subtype. *)
let[@warning "-4"] declared theory ty = match ty with
  | Type_application (symbol, _, _) when not (claimed (Theory.syntax theory) ty symbol || quotient theory symbol) ->
      Subtype.declared (Theory.signature theory) symbol
  | _ -> None

let find theory ty = match ty with
  | Type_application _ -> Option.map (fun (subtype : Subtype.t) ->
      Subtype.instantiate (type_match subtype.ty ty []) subtype) (declared theory ty)
  | Type_variable _ -> None

(* Only an application can represent. *)
let[@warning "-4"] represent theory term = match term with
  | Application (rep, element, _) ->
      Option.bind (find theory (type_of element)) (fun (subtype : Subtype.t) ->
          if term_equal subtype.rep rep then Some (subtype, element) else None)
  | _ -> None

type restriction = {subtype : Subtype.t; element : term; value : term; characterisation : thm; membership : thm}

let admitted signature bound theorem =
  Signature.admits signature theorem && List.is_empty (context theorem) && World.leq (grade theorem) bound

(* [⊢ P c] from [⊢ rep element = c], through the range law [P c = ∃s. rep s = c]. *)
let membership (subtype : Subtype.t) element value characterisation =
  let witness = variant [value; element] (make_variable ("s", subtype.ty)) in
  let represented = make_exists (witness, make_equation (make_application (subtype.rep, witness), value)) in
  equality_modus_ponens (sym (Subtype.range_at subtype value)) (Logic.exists represented element characterisation)

let restrict ?control ?(world = World.intuitionistic) ?(dispatch = fun _ -> None) theory term =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let signature = Theory.signature theory and bound = world in
  let head, arguments = strip_applications term in
  (* Only a constant head can be taken apart here. *)
  match[@warning "-4"] head with
  | Constant (symbol, _) ->
      Option.bind (find theory (type_of term)) (fun (subtype : Subtype.t) ->
      Option.bind (definition signature symbol.name) (fun specification ->
        Search_control.step control;
        if not (admitted signature bound specification && List.is_empty (hypotheses specification)) then None else
        let variables, equation = strip_forall (conclusion specification) in
        let distinct = List.for_all is_variable variables
          && List.length (List.sort_uniq term_compare variables) = List.length variables in
        if not (distinct && List.compare_lengths variables arguments = 0) then None else
        match (as_equation equation) with
        | Some (Application (_, applied, _), _) ->
            (match strip_applications applied with
             | (Constant (declared, _) as constant), parameters
               when symbol_equal declared symbol && List.equal term_equal parameters variables ->
                 let theta = type_match (type_of constant) (type_of head) [] in
                 let characterisation = Logic.specialise_list arguments (instantiate_type_variables theta specification) in
                 (* Applied class operations in the value run as their
                    instances' computations, as in any selected equation. *)
                 let characterisation = match dispatch (snd (destruct_equation (conclusion characterisation))) with
                   | Some conversion -> transitivity characterisation conversion
                   | None -> characterisation in
                 let left, value = destruct_equation (conclusion characterisation) in
                 if not (term_equal left (make_application (subtype.rep, term))) then None else
                 Some {subtype; element = term; value; characterisation;
                       membership = membership subtype term value characterisation}
             | _ -> None)
        | _ -> None))
  | _ -> None

let validate ?(world = World.intuitionistic) theory ~guards ~element ~value ~characterisation ~membership =
  let signature = Theory.signature theory and bound = world in
  let refuse message = Error [Problem.make Problem.FunctionalSubtypeEvidence message] in
  let scoped theorem = List.for_all (fun hypothesis ->
      List.exists (fun guard -> alpha_equal guard hypothesis) guards) (hypotheses theorem) in
  match find theory (type_of element) with
  | None -> refuse "a restriction's element no longer has a comprehension type"
  | Some (subtype : Subtype.t) ->
      let expected_member = left_side (conclusion (Subtype.range_at subtype value)) in
      (* The evidence may speak of the element's own variables, and of no others. *)
      let variables = free_variables element in
      let admitted theorem = Signature.admits signature theorem && World.leq (grade theorem) bound
        && List.for_all (fun variable -> List.exists (term_equal variable) variables) (context theorem) in
      if not (List.for_all admitted [characterisation; membership]) then
        refuse "restriction evidence belongs to another signature, exceeds the world or has variables beyond its element"
      else if not (scoped characterisation && scoped membership) then
        refuse "restriction evidence assumes more than the guards in scope"
      else if not (alpha_equal (conclusion characterisation)
          (make_equation (make_application (subtype.rep, element), value))) then
        refuse "restriction characterisation does not state the element's representation"
      else if not (alpha_equal (conclusion membership) expected_member) then
        refuse "restriction membership does not state the comprehension predicate at its value"
      else Ok ()
