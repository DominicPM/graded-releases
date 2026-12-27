[@@@warning "+4"]

(** Structures, derived by conservative extension.

    The structure is the comprehension type of its fields' product under [⊤],
    so its representation map is a bijection; the constructor is introduced
    by unique specification from the range law, exactly as
    {!Product_representation} introduces pairing; and the selectors and
    updates are term definitions.  Every law below is then derived by
    rewriting with the product's own laws, all of which are at [I]. *)

open Kernel
open Syntax
open Conversion
open Logic

type field = { name : Ident.t; ty : simple_type; select : term; update : term option }

type t = {
  name : Ident.t;
  ty : simple_type;
  rep : term;
  construct : term;
  fields : field list;
  simps : thm list;
  eta : thm;
  injective : thm;
  cases : thm;
}

let restore_field ~name ~ty ~select ~update = {name; ty; select; update}

let restore ~name ~ty ~rep ~construct ~fields ~simps ~eta ~injective ~cases =
  {name; ty; rep; construct; fields; simps; eta; injective; cases}

let select structure name =
  match List.find_opt (fun (field : field) -> Ident.to_string field.name = Ident.to_string name) structure.fields with
  | Some field -> field.select
  | None -> Refusal.refuse ("structure: " ^ Ident.to_string structure.name ^ " has no field " ^ Ident.to_string name)

(* The procedures computing a selector of an update and an update of an
   update of one field, for the field at an index, from each field's law at
   the construction [construct args] and its update's definition: as the
   declaration registers them, and as a theory image computes them again.
   [opened] gives the arguments and the laws at them, when at hand.

   A selector of an update is computed where the simplifier meets one, as
   Isabelle's record package computes it: [select_j (update_i e p)] is [e]
   when [i] and [j] agree and [select_j p] otherwise, by the update's
   definition and the selector's law at the fields it gives.  Stored, the
   laws would be one for each ordered pair of fields. *)
let procedures ?opened ~construct (fields : Environment.selection list) =
  let arguments, open_simps = match opened with
    | Some opened -> opened
    | None ->
        let arguments = fst (strip_forall (conclusion (Internal_error.head (Internal_error.head fields).select_laws))) in
        arguments, List.map (fun (field : Environment.selection) -> specialise_list arguments (Internal_error.head field.select_laws)) fields in
  let update_index = List.mapi (fun index (field : Environment.selection) -> (fst (destruct_constant field.update), index)) fields in
  let select_update index _ term =
    let selector = (Internal_error.nth fields index).select in
    let generic = type_of selector in
    (* Only an application can be a selection. *)
    match[@warning "-4"] term with
    | Application (outer, target, _) -> (
        match strip_applications target with
        | (Constant _ as update), [ e; q ] -> (
            match List.assoc_opt (fst (destruct_constant update)) update_index with
            | None -> raise Simp.Not_applicable
            | Some which ->
                let definition = Internal_error.head (Internal_error.nth fields which).update_laws in
                let theta = match type_match_opt generic (type_of outer) [] with Some matched -> matched | None -> raise Simp.Not_applicable in
                let at_type th = if List.is_empty theta then th else instantiate_type_variables theta th in
                let unfolded = specialise_list [ e; q ] (at_type definition) in
                let fields = snd (strip_applications (right_side (conclusion unfolded))) in
                let variables = List.map (fun v -> to_variable (instantiate theta v)) arguments in
                let law = instantiate_theorem (List.combine fields variables) (at_type (Internal_error.nth open_simps index)) in
                transitivity (apply_to_term outer unfolded) law)
        | _ -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable
  in
  (* A later update to the same field overwrites the earlier one.  Derive
     the equation on demand from the update definitions and selector laws,
     so structures with many fields do not store a quadratic family of
     update equations. *)
  let overwrite_update index context term =
    let field = Internal_error.nth fields index in
    let definition = Internal_error.head field.update_laws in
    let generic = type_of field.update in
    let name = fst (destruct_constant field.update) in
    (* Only an update applied to two arguments is simplified. *)
    match[@warning "-4"] strip_applications term with
    | (Constant _ as outer), [ value; previous ] when fst (destruct_constant outer) = name -> (
        match strip_applications previous with
        | (Constant _ as inner), [ _; original ] when fst (destruct_constant inner) = name ->
            let theta = match type_match_opt generic (type_of outer) [] with Some matched -> matched | None -> raise Simp.Not_applicable in
            let at_type th = if List.is_empty theta then th else instantiate_type_variables theta th in
            let lhs = specialise_list [ value; previous ] (at_type definition) in
            let rhs = specialise_list [ value; original ] (at_type definition) in
            let fields =
              List.mapi
                (fun which (field : Environment.selection) ->
                  if which = index then reflexive value
                  else
                    let selected = make_application (instantiate theta field.select, previous) in
                    select_update which context selected)
                fields
            in
            let assembled = List.fold_left application_congruence (reflexive (instantiate theta construct)) fields in
            transitivity lhs (transitivity assembled (sym rhs))
        | _ -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable
  in
  select_update, overwrite_update

let procedure ~construct fields ~field ~overwrite =
  let select_update, overwrite_update = procedures ~construct fields in
  (if overwrite then overwrite_update else select_update) field

module type Package = sig
  val define_structure : Environment.t -> ?updates:bool -> Structure_spec.t -> t
end

module Make (T : Tuple.S) = struct
  (** The fields form a right-nested tuple; a single field is its own tuple. *)
  let tuple_type = T.tuple_type

  let tuple = T.tuple

  module Construction (C : Environment.S) = struct
    let environment = C.environment

    (** Assert that a derived equation reached the term it was meant to. *)
    let reaching expected th =
      if not (alpha_equal (right_side (conclusion th)) expected) then
        Package_diagnostic.mismatch ~syntax:(Environment.syntax environment)
          "structure: a derived law did not reduce to its field" ~expected ~reached:(right_side (conclusion th));
      th

    let signature () = Environment.signature environment

    (** Every constant the declaration will make, with what makes it, checked
        against each other, the fields and the signature before anything is
        declared.  A clash found by the kernel halfway through would name
        only the constant, not the field or the structure that asked for it. *)
    let check_names ~updates (presentation : Structure_spec.t) =
      let structure = Ident.to_string presentation.name in
      let generated role name = Ident.to_string (Generated_name.sibling ~beside:presentation.name role name) in
      let names =
        (generated "rep" presentation.name, "the representation generated for structure " ^ structure)
        :: (generated "mk" presentation.name, "the constructor generated for structure " ^ structure)
        :: (generated "case" presentation.name, "the case analysis generated for structure " ^ structure)
        :: List.map (fun (field : Structure_spec.field) -> Ident.to_string field.name, "a field of structure " ^ structure)
             presentation.fields
        @ (if not updates then []
           else
             List.map
               (fun (field : Structure_spec.field) ->
                 ( generated "with" field.name,
                   "the update generated for field " ^ Ident.to_string field.name ))
               presentation.fields)
      in
      let rec distinct = function
        | [] -> ()
        | (name, first) :: rest ->
            (match List.assoc_opt name rest with
             | Some second -> Refusal.refuse ("structure: " ^ name ^ " is both " ^ first ^ " and " ^ second)
             | None -> ());
            distinct rest
      in
      distinct names;
      (* The type's name also places its case-analysis notation, so a fresh
         type leaves that notation's name free too. *)
      if declares_type (signature ()) structure then
        Refusal.refuse ("structure: the type " ^ structure ^ " is already declared");
      List.iter
        (fun (name, origin) ->
          if declares_constant (signature ()) name then
            Refusal.refuse ("structure: the constant " ^ name ^ " (" ^ origin ^ ") is already declared"))
        names

    let define_structure ~updates:with_updates (presentation : Structure_spec.t) =
      Structure_spec.check presentation;
      check_names ~updates:with_updates presentation;
      let types = List.map (fun (field : Structure_spec.field) -> field.ty) presentation.fields in
      let count = List.length types in
      let host = tuple_type types in

      (* The type, as the comprehension of the product under [⊤].  No
         inhabitance is claimed: an empty field type gives an empty structure. *)
      let carrier =
        let o = make_variable ("o", host) in
        Environment.declare environment (fun signature ->
            Subtype.define signature
              {
                Subtype_spec.name = presentation.name;
                representation = Generated_name.sibling "rep" presentation.name;
                parameters = presentation.parameters;
                predicate = make_abstraction (o, truth_term);
              })
      in
      let structure_ty = carrier.Subtype.ty and rep = carrier.Subtype.rep in

      (* The constructor.  Membership is [⊤], so the range law hands over an
         element for every tuple and uniqueness comes from injectivity of the
         representation; unique choice then assembles the function, at [I]. *)
      let arguments =
        List.map
          (fun (field : Structure_spec.field) -> make_variable (Ident.basename field.name, field.ty))
          presentation.fields
      in
      let construct_spec =
        (* Unique choice is taken once, over the tuple of the fields, rather
           than once for each field: the constructor is that choice applied
           to the tuple, and two constructors agreeing on every tuple are
           equal by extensionality, a field at a time. *)
        let o = variant arguments (make_variable ("o", host)) in
        let abstraction = Schemas.unique_skolem [ o ] (generalise o (Subtype.unique_element carrier o truth)) in
        let chosen, chosen_law = destruct_unique_exists (conclusion abstraction) in
        let chosen = variant (o :: arguments) chosen in
        let chosen_law = substitute [ (chosen, to_variable (fst (destruct_unique_exists (conclusion abstraction)))) ] chosen_law in
        let mk = variant (chosen :: o :: arguments) (make_variable ("mk", List.fold_right (fun ty range -> make_function_type (ty, range)) types structure_ty)) in
        let specification f =
          make_iterated_forall (arguments, make_equation (make_application (rep, make_applications (f, arguments)), tuple arguments)) in
        let candidate = make_abstractions (arguments, make_application (chosen, tuple arguments)) in
        let meets =
          let reduced = beta_normalise_conversion (make_applications (candidate, arguments)) in
          transitivity (apply_to_term rep reduced) (Logic.specialise (tuple arguments) (assumption chosen_law)) in
        let existence =
          choose chosen (existence abstraction)
            (exists (make_exists (mk, specification mk)) candidate (generalise_list arguments meets)) in
        let other = variant (mk :: chosen :: o :: arguments) (make_variable ("mk'", type_of mk)) in
        let both = make_conjunction (specification mk, specification other) in
        let first, second = conjunct_pair (assumption both) in
        let pointwise =
          let agree = transitivity (specialise_list arguments first) (sym (specialise_list arguments second)) in
          let injective = specialise_list [ make_applications (mk, arguments); make_applications (other, arguments) ] (Subtype.rep_inj_eq carrier) in
          equality_modus_ponens injective agree in
        (* From [mk xs = mk' xs] to [mk = mk'], the last field first. *)
        let rec extensional bound eq =
          match bound with
          | [] -> eq
          | _ ->
              let rest = List.filteri (fun index _ -> index < List.length bound - 1) bound in
              let last = Internal_error.nth bound (List.length bound - 1) in
              let left = make_applications (mk, rest) and right = make_applications (other, rest) in
              extensional rest (transitivity (sym (Schemas.eta left)) (transitivity (abstraction_congruence last eq) (Schemas.eta right)))
        in
        let obligation = uexists_intro existence (generalise_list [ mk; other ] (discharge both (extensional arguments pointwise))) in
        let bound, body = destruct_unique_exists (conclusion obligation) in
        Specification.define environment
          { Specification_spec.name = Generated_name.sibling "mk" presentation.name; context = []; predicate = make_abstraction (bound, body) }
          obligation
      in
      let construct = make_constant (signature ()) (Ident.to_string (Generated_name.sibling "mk" presentation.name), []) in

      (* The selectors, as projections out of the representation.  Their
         defining equations are not registered as rewrites: unfolding a
         selector everywhere would expose the representation in every goal. *)
      let p = make_variable ("p", structure_ty) in
      let selector index (field : Structure_spec.field) =
        let definition =
          Definition.define environment ~simp:false
            {
              Definition_spec.name = field.name;
              context = [];
              signature = make_function_type (structure_ty, field.ty);
              clauses =
                [
                  {
                    Definition_spec.quantified = [];
                    arguments = [ Definition_spec.Variable ("p", structure_ty) ];
                    body = T.project (List.length types) index (make_application (rep, p));
                  };
                ];
            }
        in
        (definition, make_constant (signature ()) (Ident.to_string field.name, []))
      in
      let selectors = List.mapi selector presentation.fields in
      let selector_definitions = List.map fst selectors in
      let selector_terms = List.map snd selectors in
      let selected term = List.map (fun s -> make_application (s, term)) selector_terms in

      (* A selector applied to a construction returns its field: the
         selector's definition at the construction, the constructor's
         specification under the selector's projections, and the
         projections of the tuple.  Each law costs the size of the
         construction, not a rewrite with every field's laws over it. *)
      let applied = make_applications (construct, arguments) in
      let rep_construct = specialise_list arguments construct_spec in
      (* The components of the tuple, walked once from the left: each step
         takes the second projection of what is left, so component [k] is
         reached by the [k] steps before it and not by a walk of its own. *)
      let components =
        let rec walk eq = function
          | [] -> []
          | [ _ ] -> [ eq ]
          | _ :: rest ->
              let side = left_side (conclusion eq) in
              let projected project =
                let applied = apply_to_term (fst (strip_applications (project side))) eq in
                transitivity applied (T.projection_conversion (right_side (conclusion applied))) in
              projected T.mk_fst :: walk (projected T.mk_snd) rest
        in
        walk rep_construct arguments
      in
      let open_simps =
        List.map2
          (fun definition (component, argument) ->
            reaching argument (transitivity (Logic.specialise applied definition) component))
          selector_definitions (List.combine components arguments)
      in
      let simps = List.map (generalise_list arguments) open_simps in
      (* A selector law at other fields than the declared variables. *)
      let at_fields values law = instantiate_theorem (List.combine values (List.map to_variable arguments)) law in

      (* The updates, and the law for each ordered pair of fields. *)
      let update index (field : Structure_spec.field) =
        let e = variant (p :: arguments) (make_variable ("e", field.ty)) in
        let components = List.mapi (fun j s -> if j = index then e else make_application (s, p)) selector_terms in
        let definition =
          Definition.define environment ~simp:false
            {
              Definition_spec.name = Generated_name.sibling ~beside:presentation.name "with" field.name;
              context = [];
              signature = make_function_type (field.ty, make_function_type (structure_ty, structure_ty));
              clauses =
                [
                  {
                    Definition_spec.quantified = [];
                    arguments =
                      [ Definition_spec.Variable (fst (destruct_variable e), field.ty); Definition_spec.Variable ("p", structure_ty) ];
                    body = make_applications (construct, components);
                  };
                ];
            }
        in
        let term =
          make_constant (signature ()) (Ident.to_string (Generated_name.sibling ~beside:presentation.name "with" field.name), [])
        in
        (definition, term, e)
      in
      let updates = if with_updates then List.mapi update presentation.fields else [] in
      (* Reconstructing a structure from its own fields returns it.  The
         representations agree by the product's eta law, and the
         representation is injective. *)
      let eta =
        let rebuilt = make_applications (construct, selected p) in
        let unfolded = at_fields (selected p) rep_construct in
        let projected = T.tuple_congr (List.map (Logic.specialise p) selector_definitions) in
        let assembled = T.tuple_eta count (make_application (rep, p)) in
        let agree = reaching (make_application (rep, p)) (transitivity unfolded (transitivity projected assembled)) in
        generalise p (modus_ponens (Logic.specialise p (Logic.specialise rebuilt carrier.Subtype.injective)) agree)
      in

      (* Two constructions are equal exactly when their fields are. *)
      let injective =
        let primed =
          List.fold_left
            (fun acc argument -> acc @ [ variant (arguments @ acc) (make_variable (fst (destruct_variable argument) ^ "'", type_of argument)) ])
            [] arguments
        in
        let left = applied and right = make_applications (construct, primed) in
        let equation = make_equation (left, right) in
        let forward =
          list_conj
            (List.map2
               (fun selector law ->
                 transitivity (sym law)
                   (transitivity (apply_to_term selector (assumption equation)) (at_fields primed law)))
               selector_terms open_simps)
        in
        let conjunction = conclusion forward in
        let back =
          let parts = conj_parts count (assumption conjunction) in
          List.fold_left application_congruence (apply_to_term construct (Internal_error.head parts)) (Internal_error.tail parts)
        in
        generalise_list (arguments @ primed)
          (implication_antisymmetry_rule (discharge equation forward) (discharge conjunction back))
      in

      (* Every structure is a construction, which is how a proof takes one
         apart without ever mentioning the representation. *)
      let cases =
        let target =
          List.fold_right (fun argument body -> make_exists (argument, body)) arguments
            (make_equation (p, applied))
        in
        generalise p (exists_chain target (selected p) (sym (Logic.specialise p eta)))
      in

      (* The constructor interface is derived from the selectors and eta,
         including when a field type is empty.  In particular, recursion
         takes its result-producing function as an argument; it never
         chooses an inhabitant of a field or result type. *)
      let induct =
        let pred = make_variable ("P", make_function_type (structure_ty, prop_type)) in
        let premise = make_iterated_forall (arguments, make_application (pred, applied)) in
        let at = specialise_list (selected p) (assumption premise) in
        generalise pred (discharge premise (generalise p (equality_modus_ponens (apply_to_term pred (specialise p eta)) at)))
      in
      let result_ty =
        let rec fresh name =
          if type_member (make_type_variable name) (type_variables structure_ty) then fresh (name ^ "'") else make_type_variable name
        in
        fresh "γ"
      in
      let f = make_variable ("f", List.fold_right (fun ty range -> make_function_type (ty, range)) types result_ty) in
      let recursion =
        let g = make_variable ("g", make_function_type (structure_ty, result_ty))
        and h = make_variable ("h", make_function_type (structure_ty, result_ty)) in
        let property g = make_iterated_forall (arguments, make_equation (make_application (g, applied), make_applications (f, arguments))) in
        let witness = make_abstraction (p, make_applications (f, selected p)) in
        let computes =
          let components = open_simps in
          let fields = List.fold_left application_congruence (apply_to_term f (Internal_error.head components)) (Internal_error.tail components) in
          generalise_list arguments (transitivity (beta_conversion (make_application (witness, applied))) fields)
        in
        let existence = exists (make_exists (g, property g)) witness computes in
        let both = make_conjunction (property g, property h) in
        let on_g, on_h = conjunct_pair (assumption both) in
        let at_constructor fn law =
          transitivity (sym (apply_to_term fn (specialise p eta))) (specialise_list (selected p) law)
        in
        let pointwise = transitivity (at_constructor g on_g) (sym (at_constructor h on_h)) in
        let equal = transitivity (sym (Schemas.eta g)) (transitivity (abstraction_congruence p pointwise) (Schemas.eta h)) in
        generalise f (uexists_intro existence (generalise_list [g; h] (discharge both equal)))
      in
      (* Nested and guarded patterns use the same checked eliminator as
         case expressions.  Its definition stays opaque except at a
         constructor, where the selector computation rules suffice. *)
      let case_name = Generated_name.sibling "case" presentation.name in
      let case_definition = Definition.define environment ~simp:false
          { Definition_spec.name = case_name; context = [];
            signature = make_function_type (type_of f, make_function_type (structure_ty, result_ty));
            clauses = [{ Definition_spec.quantified = [];
                arguments = [Definition_spec.Variable ("f", type_of f); Definition_spec.Variable ("p", structure_ty)];
                body = make_applications (f, selected p) }] }
      in
      let case_computation =
        let unfolded = specialise_list [ f; applied ] case_definition in
        let fields = List.fold_left application_congruence (reflexive f) open_simps in
        generalise_list (f :: arguments) (reaching (make_applications (f, arguments)) (transitivity unfolded fields)) in
      Environment.register_datatype environment presentation.name
        (Datatype_registry.make ~ty:structure_ty
           ~eliminator:(Datatype_registry.eliminator
                          ~combinator:(make_constant (signature ()) (Ident.to_string case_name, []))
                          ~equations:[case_computation])
           ~constructors:[Datatype_registry.constructor ~name:(Generated_name.sibling "mk" presentation.name)
               ~constant:construct ~arguments:(List.map (fun ty -> Datatype_registry.Field ty) types)]
           ~shape:(Datatype_registry.general_shape []) ~injective:[injective] ~induct ~cases ~recursion ~result_ty ());
      Environment.add_mixfixes environment
        [Mixfix.make ~name:(Generated_name.sibling "case_analysis" presentation.name)
           ~pattern:[] ~precedence:0
           ~expansion:(Mixfix.Cases (Ident.to_string case_name, [Ident.to_string (Generated_name.sibling "mk" presentation.name)])) ()];
      Environment.add_simps environment (case_computation :: simps);
      if with_updates then (
        let fields = List.map2 (fun (select, simp) (definition, update, _) ->
            {Environment.select; update; select_laws = [ simp ]; update_laws = [ definition ]})
            (List.combine selector_terms simps) updates in
        let select_update, overwrite_update = procedures ~opened:(arguments, open_simps) ~construct fields in
        let described index overwrite = Environment.Structure_selection {construct; fields; field = index; overwrite} in
        List.iteri
          (fun index (field : Environment.selection) ->
            let name = fst (destruct_constant field.select) in
            Environment.add_proc ~procedure:(described index false) environment ("selector " ^ name ^ " of an update")
              (Some name) (select_update index))
          fields;
        List.iteri
          (fun index (field : Environment.selection) ->
            let name = fst (destruct_constant field.update) in
            Environment.add_proc ~procedure:(described index true) environment ("overwritten update " ^ name)
              (Some name) (overwrite_update index))
          fields);
      Environment.add_rules environment Split [ Simp.mk_split cases ];
      {
        name = presentation.name;
        ty = structure_ty;
        rep;
        construct;
        fields =
          List.map2
            (fun (field : Structure_spec.field) (update, select) ->
              { name = field.name; ty = field.ty; select; update })
            presentation.fields
            (List.combine
               (if with_updates then List.map (fun (_, update, _) -> Some update) updates
                else List.map (fun _ -> None) selector_terms)
               selector_terms);
        simps;
        eta;
        injective;
        cases;
      }
  end

  let define_structure environment ?(updates = true) presentation =
    let module C = Construction (struct
      let environment = environment
    end) in
    Environment.transaction environment (fun () -> C.define_structure ~updates presentation)
end
