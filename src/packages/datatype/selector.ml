[@@@warning "+4"]

open Kernel

type field = {
  name : Ident.t;
  ty : simple_type;
  positions : int list;
  select : term;
  update : term;
  simps : thm list;
  update_simps : thm list;
}

type t = { fields : field list; eta : thm option; selectors : thm list }

let fail message = Refusal.refuse ("data: " ^ message)

(* The named fields in order of first occurrence. *)
let named names =
  List.fold_left (fun found name ->
      if List.exists (fun other -> Ident.to_string other = Ident.to_string name) found then found else found @ [ name ])
    [] (List.filter_map Fun.id (List.concat names))

let rec replace index value = function
  | [] -> []
  | first :: rest -> if index = 0 then value :: rest else first :: replace (index - 1) value rest

(* The arguments of each constructor, as variables apart from [avoid]: the
   selected value [t] and the new field [e]. *)
let constructor_arguments (datatype : Datatype.t) avoid =
  List.map (fun (constructor : Datatype.constructor) ->
      List.rev (List.fold_left (fun bound argument ->
          let v = make_variable ("x" ^ string_of_int (List.length bound + 1), Datatype.argument_type datatype.ty argument) in
          variant (avoid @ bound) v :: bound) [] constructor.arguments)) datatype.constructors

(* A law for every value, by cases on it, each case closed by the equations
   at the constructors, within the grade of the induction and equations. *)
let by_cases (datatype : Datatype.t) goal rules =
  let open Tactics in
  let case (constructor : Datatype.constructor) : tactic = fun goal ->
    let fresh = List.fold_left (fun fresh argument ->
        let v = make_variable ("x" ^ string_of_int (List.length fresh + 1), Datatype.argument_type datatype.ty argument) in
        fresh @ [ readable_variant (goal_frees goal @ fresh) v ]) [] constructor.arguments in
    let hypotheses = not (List.for_all Datatype_registry.is_field constructor.arguments) in
    (map_every x_gen_tac fresh >> (if hypotheses then disch_then (fun _ -> all_tac) else all_tac) >> rewrite_tac rules) goal in
  prove ~bound:(joined_grade (datatype.induct :: rules)) goal
    ((Datatype.induction_tactic datatype >> repeat conj_tac) >>> List.map case datatype.constructors)

(* The procedures computing a selector of an update, [x_j (with_x_i e t)],
   and an update of one field by its own selection, [with_x (x t) t], or of
   an update of the same field, [with_x e' (with_x e t)], for the field at
   an index, from the fields' laws and the datatype's eta law:
   as the declaration registers them, and as a theory image computes them
   again.  [opened] gives each field's [e] and its laws at the arguments
   {!constructor_arguments} names, when they are at hand. *)
let procedures ?opened (datatype : Datatype.t) ~eta (fields : Environment.selection list) =
  let t = make_variable ("t", datatype.ty) in
  (* The procedures run on every domain that shares the environment, so
     their tables are read and written under a lock. A law is proved
     outside it, since one law's proof uses another's; two domains that
     prove the same law both keep the first one remembered. A law is a
     function of the datatype alone, and the tables are shared by every
     proof that reads the environment, of this theory or another, and are
     made afresh when an image is read: so its proof charges none of them
     ({!Work_budget.uncharged}), which would otherwise make a proof's cost
     depend on which proof first asked and on where the datatype came
     from. *)
  let lock = Mutex.create () in
  let remembered table key prove =
    match Mutex.protect lock (fun () -> Hashtbl.find_opt table key) with
    | Some law -> law
    | None ->
        let law = Work_budget.uncharged prove in
        Mutex.protect lock (fun () ->
            match Hashtbl.find_opt table key with
            | Some first -> first
            | None -> Hashtbl.add table key law; law) in
  let bound = constructor_arguments datatype [ t; make_variable ("e", prop_type) ] in
  let opened_laws = match opened with
    | Some opened -> opened
    | None ->
        List.map (fun (field : Environment.selection) ->
            let e = fst (Syntax.destruct_forall (conclusion (Internal_error.head field.update_laws))) in
            e, List.map2 Logic.specialise_list bound field.select_laws,
            List.map2 (fun args law -> Logic.specialise_list (e :: args) law) bound field.update_laws) fields in
  (* For a structure, the laws relating selectors and updates are derived
     at [t] from its eta law, [⊢ C as = t] for the selections [as] of [t],
     and the laws at the constructor instantiated at [as]: an update of [t]
     is [⊢ with_xᵢ e t = C as[kᵢ := e]], made once for each field, and a
     selector of that construction is the selection it was or [e].  Each
     costs a walk of the construction.  Proved by cases instead, a law would
     introduce and rewrite every argument of the constructor anew, for each
     pair of fields. *)
  let rebuilt = Option.map (fun eta ->
      let at_t = Logic.specialise t eta in
      let selections = snd (Syntax.strip_applications (Syntax.left_side (conclusion at_t))) in
      let at_selections values law = Conversion.instantiate_theorem (List.combine values (List.map to_variable (Internal_error.head bound))) law in
      let updated = Hashtbl.create 16 in
      let update_of index =
        remembered updated index (fun () ->
            let field = Internal_error.nth fields index and e, _, update_laws = Internal_error.nth opened_laws index in
            transitivity (Conversion.apply_to_term (Kernel.make_application (field.update, e)) (Conversion.sym at_t))
              (at_selections selections (Internal_error.head update_laws))) in
      at_selections, update_of) eta in
  (* The laws relating selectors and updates, proved when first met. *)
  let memo = Hashtbl.create 16 in
  let law key prefix body rules derived =
    remembered memo key (fun () ->
        match rebuilt with
        | Some (at_selections, update_of) -> Logic.generalise_list (prefix @ [ t ]) (derived at_selections update_of)
        | None -> Logic.generalise_list prefix (by_cases datatype (Syntax.make_forall (t, body)) rules)) in
  let index_of term =
    List.find_index (fun (field : Environment.selection) ->
        fst (Syntax.destruct_constant field.update) = fst (Syntax.destruct_constant term)) fields in
  let select_update index _ term =
    let selector = Internal_error.nth fields index in
    (* Only an application can be a selection. *)
    match[@warning "-4"] term with
    | Application (_, target, _) ->
        (match Syntax.strip_applications target with
         | (Constant _ as update), [ value; original ] ->
             (match index_of update with
              | None -> raise Simp.Not_applicable
              | Some which ->
                  let updated = Internal_error.nth fields which in
                  let e, _, _ = Internal_error.nth opened_laws which in
                  let result = if which = index then e else Kernel.make_application (selector.select, t) in
                  let body = (Syntax.make_equation (
                      Kernel.make_application (selector.select, Syntax.make_applications (updated.update, [ e; t ])), result)) in
                  (* [sel (with_x e t) = sel (C as[k := e])], the selector's
                     law at those fields. *)
                  let derived at_selections update_of =
                    let update = update_of which in
                    let values = snd (Syntax.strip_applications (Syntax.right_side (conclusion update))) in
                    let _, select_laws, _ = Internal_error.nth opened_laws index in
                    transitivity (Conversion.apply_to_term selector.select update) (at_selections values (Internal_error.head select_laws)) in
                  let generic = law (0, index, which) [ e ] body (selector.select_laws @ updated.update_laws) derived in
                  Logic.specialise_matching_list [ value; original ] generic)
         | _ -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable in
  let overwrite index _ term =
    let field = Internal_error.nth fields index in
    let same_constant left right = fst (Syntax.destruct_constant left) = fst (Syntax.destruct_constant right) in
    let update value target = Syntax.make_applications (field.update, [ value; target ]) in
    (* [with_x (x t) t = C as[k := x t] = C as = t]: the field's own
       selection is the argument at its position in [t]'s eta law. *)
    let own previous =
      let selected = Kernel.make_application (field.select, t) in
      let body = Syntax.make_equation (update selected t, t) in
      let derived _ update_of =
        let e, _, _ = Internal_error.nth opened_laws index in
        let restored = Conversion.instantiate_theorem [ (selected, to_variable e) ] (update_of index) in
        transitivity restored (Logic.specialise t (Internal_error.expected "the eta law of a structure" eta)) in
      let generic = law (2, index, 0) [] body (field.select_laws @ field.update_laws) derived in
      Logic.specialise_matching_list [ previous ] generic in
    (* [with_x e' (with_x e t) = with_x e' (C as[k := e]) = C as[k := e'] =
       with_x e' t]. *)
    let overwritten value earlier original =
      let e, _, update_laws = Internal_error.nth opened_laws index in
      let e' = variant [ e; t ] (make_variable ("e'", type_of e)) in
      let body = Syntax.make_equation (update e' (update e t), update e' t) in
      let derived _ update_of =
        let once = update_of index in
        let values = snd (Syntax.strip_applications (Syntax.right_side (conclusion once))) in
        let again = Conversion.instantiate_theorem ((e', to_variable e) :: List.combine values (List.map to_variable (Internal_error.head bound)))
            (Internal_error.head update_laws) in
        let rewritten = Conversion.instantiate_theorem [ (e', to_variable e) ] once in
        transitivity (Conversion.apply_to_term (Kernel.make_application (field.update, e')) once) (transitivity again (Conversion.sym rewritten)) in
      let generic = law (1, index, 0) [ e'; e ] body field.update_laws derived in
      Logic.specialise_matching_list [ value; earlier; original ] generic in
    (* Only an update applied to two arguments is simplified: by the
       field's own selection of the value it updates, or of an update of
       the same field. *)
    match[@warning "-4"] Syntax.strip_applications term with
    | (Constant _ as outer), [ value; previous ] when same_constant outer field.update ->
        (match value, Syntax.strip_applications previous with
         | Application ((Constant _ as selector), selected, _), _
           when same_constant selector field.select && alpha_equal selected previous -> own previous
         | _, ((Constant _ as inner), [ earlier; original ]) when same_constant inner field.update ->
             overwritten value earlier original
         | _ -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable in
  select_update, overwrite

let define environment ~scope ~name (datatype : Datatype.t) ~names =
  Environment.transaction environment @@ fun () ->
  match named names with
  | [] -> None
  | order ->
      let syntax = Environment.syntax environment in
      let show ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
      let ty = datatype.ty in
      let constructors = datatype.constructors in
      let eliminator = datatype.eliminator in
      (* Each field's position in every constructor, and its one type. *)
      let positions field =
        List.map2 (fun (constructor : Datatype.constructor) names ->
            let at = List.concat (List.mapi (fun index written -> match written with
                | Some written when Ident.to_string written = Ident.to_string field -> [ index ]
                | _ -> []) names) in
            match at with
            | [ index ] -> index
            | [] ->
                fail (Printf.sprintf "field %s is missing from constructor %s: selectors are total; use a case expression"
                        (Ident.basename field) (Ident.basename constructor.name))
            | _ -> fail (Printf.sprintf "field %s is named twice in constructor %s" (Ident.basename field) (Ident.basename constructor.name)))
          constructors names in
      let field_type field positions =
        let types = List.map2 (fun (constructor : Datatype.constructor) index ->
            constructor, Datatype.argument_type ty (Internal_error.nth constructor.arguments index)) constructors positions in
        let (first, ty) = Internal_error.head types in
        List.iter (fun ((constructor : Datatype.constructor), other) ->
            if not (type_equal ty other) then
              fail (Printf.sprintf "field %s has type %s in constructor %s and %s in constructor %s" (Ident.basename field)
                      (show ty) (Ident.basename first.name) (show other) (Ident.basename constructor.name))) types;
        ty in
      let arguments = constructor_arguments datatype in
      let applied (constructor : Datatype.constructor) args = Syntax.make_applications (constructor.constant, args) in
      (* The eliminator at a result type, applied to one function of each
         constructor's arguments. *)
      let result_variable =
        let rec codomain ty count = if count = 0 then ty else codomain (snd (Syntax.destruct_function_type ty)) (count - 1) in
        to_type_variable (codomain (type_of eliminator.combinator) (List.length constructors + 1)) in
      let case result functions value =
        Syntax.make_applications (instantiate [ (result, result_variable) ] eliminator.combinator, functions @ [ value ]) in
      (* The arguments of each constructor, named apart from [t] and from
         every field's [e], and the eliminator's equation at each
         constructor, [⊢ ∀fs. T.case fs (Cᵢ args) = fᵢ args], at those
         arguments.  Both are made once for all the fields: specialising
         the equation at [n] arguments costs their square, which for each
         field in turn would be their cube. *)
      let t = make_variable ("t", ty) in
      let bound = arguments [ t; make_variable ("e", prop_type) ] in
      let at_arguments = List.map2 (fun equation args ->
          let functions = List.filteri (fun index _ -> index < List.length constructors)
              (fst (Syntax.strip_forall (conclusion equation))) in
          Logic.generalise_list functions (Logic.specialise_matching_list (functions @ args) equation))
          eliminator.equations bound in
      (* Those equations at each result type met, the type of a field or
         the datatype's own: fields of one type share them. *)
      let at_results = Hashtbl.create 16 in
      let at_result result index =
        let held = Option.value ~default:[] (Hashtbl.find_opt at_results index) in
        match List.find_opt (fun (ty, _) -> type_equal ty result) held with
        | Some (_, equation) -> equation
        | None ->
            let equation = instantiate_type_variables [ (result, result_variable) ] (Internal_error.nth at_arguments index) in
            Hashtbl.replace at_results index ((result, equation) :: held);
            equation in
      (* [⊢ op (Cᵢ args) = body], from the definition [⊢ ∀prefix t. op
         prefix t = T.case fs t] at [prefix], the eliminator's equation and
         beta-reduction, which takes each argument for the binder it is, in
         a step of its own. *)
      let opened definition prefix result functions index args =
        let unfolded = Logic.specialise_list (prefix @ [ applied (Internal_error.nth constructors index) args ]) definition in
        let eliminated = Logic.specialise_list functions (at_result result index) in
        let reduced = Conversion.beta_normalise_conversion (Syntax.right_side (conclusion eliminated)) in
        transitivity unfolded (transitivity eliminated reduced) in
      let define_operation operation signature parameters body =
        let equation = Definition.define environment ~simp:false
            { Definition_spec.name = operation; signature; context = [];
              clauses = [ { quantified = [];
                            arguments = List.map (fun v -> Definition_spec.Variable (Syntax.destruct_variable v)) parameters;
                            body } ] } in
        equation, make_constant_at_type (Environment.signature environment) (Ident.to_string operation, signature) in
      let declare field =
        let positions = positions field in
        let field_ty = field_type field positions in
        let e = variant [ t ] (make_variable ("e", field_ty)) in
        let selecting = List.map2 (fun args index -> Syntax.make_abstractions (args, Internal_error.nth args index)) bound positions in
        let definition, select =
          define_operation field (Syntax.make_function_type (ty, field_ty)) [ t ] (case field_ty selecting t) in
        let opened_simps = List.mapi (fun index args -> opened definition [] field_ty selecting index args) bound in
        let simps = List.map2 Logic.generalise_list bound opened_simps in
        let updating = List.map2 (fun (args, constructor) index -> Syntax.make_abstractions (args, applied constructor (replace index e args)))
            (List.combine bound constructors) positions in
        let update_name = Generated_name.sibling ~beside:name "with" field in
        let update_definition, update =
          define_operation update_name (Syntax.make_function_type (field_ty, Syntax.make_function_type (ty, ty))) [ e; t ]
            (case ty updating t) in
        let opened_update_simps = List.mapi (fun index args -> opened update_definition [ e ] ty updating index args) bound in
        let update_simps = List.map2 (fun args -> Logic.generalise_list (e :: args)) bound opened_update_simps in
        { name = field; ty = field_ty; positions; select; update; simps; update_simps },
        (e, opened_simps, opened_update_simps) in
      let fields, opened_laws = List.split (List.map declare order) in
      let by_cases = by_cases datatype in
      let eta = match constructors, names with
        | [ constructor ], [ written ] when List.for_all Option.is_some written ->
            let named = Hashtbl.create (List.length fields) in
            List.iter2 (fun field laws -> Hashtbl.replace named (Ident.to_string field.name) (field, laws)) fields opened_laws;
            let written = List.map (fun written -> Hashtbl.find named (Ident.to_string (Internal_error.expected "the written field" written))) written in
            let selected = List.map (fun (field, _) -> Kernel.make_application (field.select, t)) written in
            let goal = Syntax.make_equation (applied constructor selected, t) in
            if List.for_all Datatype_registry.is_field constructor.arguments then
              (* Every construction is its own fields' construction, by the
                 selectors' laws at it, and so every value is, by induction,
                 whose one case is a construction of fields alone. *)
              let at_construction = List.fold_left (fun congruence (_, (_, select_laws, _)) ->
                  Kernel.application_congruence congruence (Internal_error.head select_laws))
                  (Conversion.reflexive constructor.constant) written in
              let induct = Conversion.beta_rule (Logic.specialise (Kernel.make_abstraction (t, goal)) datatype.induct) in
              Some (Logic.modus_ponens induct (Logic.generalise_list (Internal_error.head bound) at_construction))
            else Some (by_cases (Syntax.make_forall (t, goal)) (List.concat_map (fun field -> field.simps) fields))
        | _ -> None in
      Environment.add_simps environment (List.concat_map (fun field -> field.simps @ field.update_simps) fields);
      let selections = List.map (fun field ->
          {Environment.select = field.select; update = field.update; select_laws = field.simps; update_laws = field.update_simps})
          fields in
      let select_update, overwrite = procedures ~opened:opened_laws datatype ~eta selections in
      List.iteri (fun index field ->
          let selector = fst (Syntax.destruct_constant field.select) and update = fst (Syntax.destruct_constant field.update) in
          let described overwrite = Environment.Field_selection {datatype = name; fields = selections; eta; field = index; overwrite} in
          Environment.add_proc ~procedure:(described false) environment ("selector " ^ selector ^ " of an update")
            (Some selector) (select_update index);
          Environment.add_proc ~procedure:(described true) environment ("overwritten update " ^ update)
            (Some update) (overwrite index)) fields;
      let by_name = List.sort (fun a b -> String.compare (Ident.to_string a.name) (Ident.to_string b.name)) fields in
      Environment.register_fields environment name
        (Datatype_registry.fields ~names
           ~selectors:(List.map (fun field -> field.name, field.select) by_name)
           ~updates:(List.map (fun field -> Generated_name.sibling ~beside:name "with" field.name, field.update) by_name));
      Some { fields; eta; selectors = List.concat_map (fun field -> field.simps) fields }

(* Made at its first use, by one domain at a time: the laws it proves are
   remembered for the procedures' later uses. Making them charges nothing
   ({!Work_budget.uncharged}): an image's procedures are made again in
   whichever proof first meets a selection, of whichever theory, where the
   declaration checked from source made them as it registered them. *)
let procedure environment ~datatype fields ~eta ~field ~overwrite =
  let datatype = Datatype_registry.datatype (Environment.datatypes environment) datatype in
  let made = ref None and lock = Mutex.create () in
  fun simpset term ->
    let select_update, overwritten = Mutex.protect lock (fun () -> match !made with
        | Some made -> made
        | None ->
            let procedures = Work_budget.uncharged (fun () -> procedures datatype ~eta fields) in
            made := Some procedures; procedures) in
    (if overwrite then overwritten else select_update) field simpset term
