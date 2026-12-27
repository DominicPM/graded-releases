[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type callbacks = {
  environment : Environment.t;
  declare : Datatype_spec.t -> Datatype_registry.t;
  resolve : name:Ident.t -> hole:simple_type -> simple_type -> Datatype_registry.nesting;
}

type t = {
  subtype : Subtype.t;
  constants : term list;
  arguments : (string * Datatype_registry.arg list) list;
  injectivity : thm list;
  distinct : thm list;
  distinct_at : int -> int -> thm;
  cases : thm;
  induction : thm;
}

let instance_arguments (constructor : Datatype_spec.constructor) =
  List.filter_map (function Datatype_spec.Instance instance -> Some instance | Field _ | Rec _ | Nested _ -> None)
    constructor.arguments

let applies (spec : Datatype_spec.t) =
  List.exists (fun (sort : Datatype_spec.sort) ->
      List.exists (fun constructor -> instance_arguments constructor <> []) sort.constructors) spec.sorts

(** How a constructor's argument enters the raw type: a field that does
    not mention the varying parameter, the parameter itself, a field
    storing it in a certified container, a recursive occurrence at the
    declared parameters, or one at the layer of the given index. *)
type role =
  | Plain of simple_type
  | Element
  | Stored of simple_type * Datatype_registry.nesting
  | Uniform
  | Layered of int

(** The variables of a fresh name for each type, apart from [avoid] and from
    each other, named [base1], [base2], …. *)
let variables avoid base types =
  let rec fresh used i acc = function
    | [] -> List.rev acc
    | ty :: rest ->
        let candidate = variant used (make_variable (base ^ string_of_int i, ty)) in
        fresh (candidate :: used) (i + 1) (candidate :: acc) rest in
  fresh avoid 1 [] types

(** [⊢ goal] at grade [I] by the tactic. *)
let prove goal tactic = Tactics.prove ~bound:World.intuitionistic goal tactic

(** The final range of a curried function type. *)
let rec final_range ty = match as_function_type ty with Some (_, range) -> final_range range | None -> ty

let declare (callbacks : callbacks) (spec : Datatype_spec.t) =
  let environment = callbacks.environment in
  let syntax () = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options (syntax ())) Namespace.empty ty in
  let sort = match spec.sorts with
    | [ sort ] -> sort
    | _ -> Refusal.refuse "data: types declared together cannot be nonuniform: declare the nonuniform type alone" in
  let name = sort.name in
  let basename = Ident.basename name in
  let internal role = Generated_name.internal role name in
  let params = List.map make_type_variable spec.parameters in
  let declared_at arguments =
    String.concat " " (basename :: List.map (fun argument ->
        let shown = show_type argument in
        if String.contains shown ' ' then "(" ^ shown ^ ")" else shown) arguments) in
  (* The one parameter the recursive occurrences vary, and the layers they
     apply to it, in order of first occurrence. *)
  let instances = List.concat_map instance_arguments sort.constructors in
  let varying = List.map (fun (instance : Datatype_spec.instance) ->
      let shown = declared_at instance.arguments in
      if List.length instance.arguments <> List.length params then
        Internal_error.violated "nonuniform datatype: an occurrence with one argument for each parameter";
      if instance.instance_of <> 0 then
        Refusal.refuse ("data: the occurrence " ^ shown ^ " names a type outside its declaration");
      match List.filter_map Fun.id (List.mapi (fun index (argument, parameter) ->
          if type_equal argument parameter then None else Some index) (List.combine instance.arguments params)) with
      | [ index ] -> index, shown, List.nth instance.arguments index
      | _ -> Refusal.refuse ("data: the recursive occurrence " ^ shown ^ " of " ^ basename
                             ^ " varies more than one parameter, and a nonuniform datatype varies one")) instances in
  let p, _, _ = Internal_error.head varying in
  List.iter (fun (index, shown, _) ->
      if index <> p then
        Refusal.refuse ("data: the recursive occurrence " ^ shown ^ " varies another parameter than "
                        ^ declared_at (Internal_error.head instances).arguments
                        ^ ", and a nonuniform datatype varies one")) varying;
  let alpha = List.nth params p in
  let alpha_variable = to_type_variable alpha in
  let layers = List.fold_left (fun layers (_, shown, layer) ->
      if not (type_member alpha (type_variables layer)) then
        Refusal.refuse ("data: the recursive occurrence " ^ shown ^ " replaces " ^ show_type alpha
                        ^ " by a type that does not mention it, as a nonuniform datatype needs");
      if List.exists (type_equal layer) layers then layers else layers @ [ layer ]) [] varying in
  let layer_index layer = Internal_error.expected "a layer" (List.find_index (type_equal layer) layers) in
  let hole =
    let rec fresh name = if List.mem name spec.parameters then fresh (name ^ "'") else make_type_variable name in
    fresh "ρ" in
  let mentions_alpha ty = type_member alpha (type_variables ty) in
  (* The roles of each constructor's arguments, its fields' containers
     certified as they are met. *)
  let roles = List.mapi (fun i (constructor : Datatype_spec.constructor) ->
      List.mapi (fun a argument -> match argument with
          | Datatype_spec.Field ty when type_equal ty alpha -> Element
          | Field ty when mentions_alpha ty ->
              let body = substitute_types [ hole, alpha_variable ] ty in
              let nesting =
                try callbacks.resolve ~name:(internal ("field_" ^ string_of_int i ^ "_" ^ string_of_int a)) ~hole body
                with Refusal.Refused {reason; _} ->
                  Refusal.refuse ("data: constructor " ^ Ident.basename constructor.name ^ " of the nonuniform type "
                                  ^ basename ^ " has a field of type " ^ show_type ty ^ ", which must store "
                                  ^ show_type alpha ^ " in a certified container: " ^ reason) in
              Stored (ty, nesting)
          | Field ty -> Plain ty
          | Rec 0 -> Uniform
          | Instance instance -> Layered (layer_index (List.nth instance.arguments p))
          | Rec _ ->
              Refusal.refuse ("data: an argument of constructor " ^ Ident.basename constructor.name
                              ^ " names a type outside its declaration")
          | Nested _ ->
              Refusal.refuse ("data: constructor " ^ Ident.basename constructor.name ^ " stores the nonuniform type "
                              ^ basename ^ " inside another type, which a nonuniform datatype does not support"))
        constructor.arguments) sort.constructors in
  if List.for_all (List.exists (function Uniform | Layered _ -> true | Plain _ | Element | Stored _ -> false)) roles then
    Refusal.refuse ("data: " ^ basename
                    ^ " has no finite constructor-generated value; use a comprehension type for an intentionally empty type");
  let field_constructor role arguments = { Datatype_spec.name = internal role; arguments } in
  (* {2 The shape, level and raw types} *)
  let shape = callbacks.declare { Datatype_spec.parameters = spec.parameters; sorts = [ {
      name = internal "shape";
      constructors = field_constructor "leaf" [ Field alpha ]
        :: List.mapi (fun j layer ->
            field_constructor ("layer_" ^ string_of_int (j + 1))
              [ Nested { body = substitute_types [ hole, alpha_variable ] layer; hole; sort = 0 } ]) layers } ] } in
  let level = callbacks.declare { Datatype_spec.parameters = []; sorts = [ {
      name = internal "level";
      constructors = field_constructor "top" []
        :: List.mapi (fun j _ -> field_constructor ("under_" ^ string_of_int (j + 1)) [ Rec 0 ]) layers } ] } in
  let shape_ty = shape.ty and level_ty = level.ty in
  let at ty = [ ty, alpha_variable ] in
  let shape_at ty = substitute_types (at ty) shape_ty in
  let raw_field ty = substitute_types (at shape_ty) ty in
  let raw = callbacks.declare { Datatype_spec.parameters = spec.parameters; sorts = [ {
      name = internal "raw";
      constructors = List.map2 (fun (constructor : Datatype_spec.constructor) roles ->
          field_constructor ("raw_" ^ Ident.basename constructor.name) (List.map (function
              | Plain ty -> Datatype_spec.Field ty
              | Element -> Field shape_ty
              | Stored (ty, _) -> Field (raw_field ty)
              | Uniform | Layered _ -> Rec 0) roles)) sort.constructors roles } ] } in
  let raw_ty = raw.ty in
  let constant (constructor : Datatype_registry.constructor) = constructor.constant in
  let leaf = constant (Internal_error.head shape.constructors) in
  let layer_constants = List.map constant (List.tl shape.constructors) in
  let top = constant (Internal_error.head level.constructors) in
  let unders = List.map constant (List.tl level.constructors) in
  let layer_nestings = List.map (fun (constructor : Datatype_registry.constructor) -> match constructor.arguments with
      | [ Nested nesting ] -> nesting
      | [] | (Field _ | Rec | Nested _) :: _ ->
          Internal_error.violated "nonuniform datatype: a layer stores one nested argument") (List.tl shape.constructors) in
  let under j u = make_application (List.nth unders j, u) in
  (* A nesting's operations and laws with its hole at [element] and its
     target at [target]. *)
  let nest_at (nesting : Datatype_registry.nesting) element target =
    [ element, to_type_variable nesting.hole; target, to_type_variable nesting.target ] in
  let map_at nesting element target = Kernel.instantiate (nest_at nesting element target) nesting.map in
  let every_at (nesting : Datatype_registry.nesting) element = Kernel.instantiate [ element, to_type_variable nesting.hole ] nesting.every in
  let law_at nesting element target law = instantiate_type_variables (nest_at nesting element target) law in
  (* {2 Definitions by structural recursion} *)
  let fold role ?(instance = []) (datatype : Datatype_registry.t) result_type cases =
    let recursion = instantiate_type_variables ((result_type, to_type_variable datatype.result_ty) :: instance)
        datatype.recursion in
    let unique = beta_rule (specialise_list cases recursion) in
    let constant_name = Ident.to_string (internal role) in
    let equations = Environment.declare environment (fun signature -> new_specification signature constant_name unique) in
    make_constant (Environment.signature environment) (constant_name, []),
    conj_parts (List.length datatype.constructors) equations in
  let eliminator_at (datatype : Datatype_registry.t) instance result =
    let combinator = datatype.eliminator.combinator in
    Kernel.instantiate ((result, to_type_variable (final_range (type_of combinator))) :: instance) combinator in
  let shape_case result branches = make_applications (eliminator_at shape [] result, branches) in
  let lambda ty body = let x = make_variable ("x", ty) in make_abstraction (x, body x) in
  (* [well_formed u s]: the shape [s] has exactly the layers of [u]. *)
  let wf, wf_equations =
    let predicate = make_function_type (shape_ty, prop_type) in
    let refuse ty = lambda ty (fun _ -> falsity_term) in
    let layer_types = List.map (fun layer -> substitute_types (at shape_ty) layer) layers in
    fold "well_formed" level predicate
      (shape_case prop_type (lambda alpha (fun _ -> truth_term) :: List.map refuse layer_types)
       :: List.mapi (fun j _ ->
           let u = make_variable ("u", level_ty) and r = make_variable ("r", predicate) in
           make_abstractions ([ u; r ], shape_case prop_type (refuse alpha :: List.mapi (fun i layer_ty ->
               if i = j then make_application (every_at (List.nth layer_nestings i) shape_ty, r) else refuse layer_ty)
               layer_types))) layers) in
  let wf_at ty u s = make_applications (Kernel.instantiate (at ty) wf, [ u; s ]) in
  (* [snoc_j u]: the level [u] with the layer [j] beneath its others. *)
  let snocs = List.mapi (fun j _ ->
      fold ("snoc_" ^ string_of_int (j + 1)) level level_ty
        (under j top :: List.mapi (fun i _ ->
             let u = make_variable ("u", level_ty) and r = make_variable ("r", level_ty) in
             make_abstractions ([ u; r ], under i r)) layers)) layers in
  let snoc j u = make_application (fst (List.nth snocs j), u) in
  (* [unflat_j : shape (G_j α) → shape α]: a shape of the instance [G_j α]
     read at [α], the layer [G_j] beneath its others. *)
  let unflats = List.mapi (fun j layer ->
      let below = shape_at layer in
      fold ("unflat_" ^ string_of_int (j + 1)) ~instance:(at layer) shape shape_ty
        (lambda layer (fun g ->
             make_application (List.nth layer_constants j,
                               make_applications (map_at (List.nth layer_nestings j) alpha shape_ty, [ leaf; g ])))
         :: List.mapi (fun i other ->
             let nesting = List.nth layer_nestings i in
             let h = make_variable ("h", substitute_types [ below, to_type_variable nesting.hole ] nesting.body)
             and r = make_variable ("r", substitute_types [ shape_ty, alpha_variable ] other) in
             make_abstractions ([ h; r ], make_application (List.nth layer_constants i, r))) layers)) layers in
  let unflat j = fst (List.nth unflats j) in
  (* [ok r u]: every shape of the raw value [r] is well formed at the level
     its position calls for. *)
  let ok, ok_equations =
    let predicate = make_function_type (level_ty, prop_type) in
    fold "ok" raw predicate (List.map2 (fun (constructor : Datatype_registry.constructor) roles ->
        let arguments = constructor.arguments in
        let fields = variables [] "x" (List.map (Datatype_registry.argument_type raw_ty) arguments) in
        let recursive = List.filter_map (fun role -> match role with
            | Uniform | Layered _ -> Some role
            | Plain _ | Element | Stored _ -> None) roles in
        let results = variables fields "r" (List.map (fun _ -> predicate) recursive) in
        let u = variant (fields @ results) (make_variable ("u", level_ty)) in
        let wf_u = make_application (wf, u) in
        let pending = ref (List.combine recursive results) in
        let conditions = List.filter_map (fun (role, x) -> match role with
            | Plain _ -> None
            | Element -> Some (make_application (wf_u, x))
            | Stored (_, nesting) -> Some (make_applications (every_at nesting shape_ty, [ wf_u; x ]))
            | Uniform | Layered _ ->
                let role, r = Internal_error.head !pending in
                pending := List.tl !pending;
                Some (make_application (r, match role with Layered j -> under j u | Uniform | Plain _ | Element | Stored _ -> u)))
            (List.combine roles fields) in
        let condition = match List.rev conditions with
          | [] -> truth_term
          | last :: rest -> List.fold_left (fun acc c -> make_conjunction (c, acc)) last rest in
        make_abstractions (fields @ results @ [ u ], condition))
        raw.constructors roles) in
  let ok_at ty r u = make_applications (Kernel.instantiate (at ty) ok, [ r; u ]) in
  (* The arguments of a raw constructor at the instance [ty] of the
     varying parameter. *)
  let raw_arguments ty (constructor : Datatype_registry.constructor) =
    List.map (fun argument -> substitute_types (at ty) (Datatype_registry.argument_type raw_ty argument)) constructor.arguments in
  (* [raw_unflat_j : raw (G_j α) → raw α]: every shape of a raw value read
     one layer further down. *)
  let raw_unflats = List.mapi (fun j layer ->
      let below = shape_at layer in
      fold ("raw_unflat_" ^ string_of_int (j + 1)) ~instance:(at layer) raw raw_ty
        (List.map2 (fun (constructor : Datatype_registry.constructor) roles ->
             let fields = variables [] "x" (raw_arguments layer constructor) in
             let recursive = List.filter (function Uniform | Layered _ -> true | Plain _ | Element | Stored _ -> false) roles in
             let results = variables fields "r" (List.map (fun _ -> raw_ty) recursive) in
             let pending = ref results in
             let encoded = List.map2 (fun role x -> match role with
                 | Plain _ -> x
                 | Element -> make_application (unflat j, x)
                 | Stored (_, nesting) -> make_applications (map_at nesting below shape_ty, [ unflat j; x ])
                 | Uniform | Layered _ ->
                     let r = Internal_error.head !pending in
                     pending := List.tl !pending;
                     r) roles fields in
             make_abstractions (fields @ results, make_applications (constant constructor, encoded)))
           raw.constructors roles)) layers in
  let raw_unflat j = fst (List.nth raw_unflats j) in
  (* {2 The laws of the construction} *)
  let field_nestings = List.concat_map (List.filter_map (function
      | Stored (_, nesting) -> Some nesting
      | Plain _ | Element | Uniform | Layered _ -> None)) roles in
  let datatype_rules (datatype : Datatype_registry.t) =
    datatype.eliminator.equations @ datatype.injective @ Datatype_registry.distinct datatype in
  (* A container whose public operations are constants, as a list's are, is
     reasoned about through its membership; one whose operations unfold, as
     a product's do, through the projections its paths compute. *)
  let container_rules = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
      nesting.paths
      @ (if is_constant nesting.every && is_constant nesting.member then [ nesting.every_member ] else [])
      @ (if is_constant nesting.member && is_constant nesting.map then [ nesting.member_map ] else []))
      (layer_nestings @ field_nestings) in
  let equations = wf_equations @ ok_equations @ List.concat_map snd snocs @ List.concat_map snd unflats
                  @ List.concat_map snd raw_unflats in
  let simpset = Simp.addsimps Simp.basic_ss
      (equations @ datatype_rules shape @ datatype_rules level @ datatype_rules raw @ container_rules) in
  let split_conjuncts count term =
    let rec go count term = if count <= 1 then [ term ] else
        let first, rest = destruct_conjunction term in first :: go (count - 1) rest in
    go count term in
  (* [split_on ty cases]: take apart every variable of type [ty] in the
     goal's context by [cases], a theorem [∀d. ∨_c ∃xs. d = c xs]. *)
  let split_on (ty, cases) : Tactics.tactic = fun goal ->
    let targets = List.filter (fun v -> is_variable v && type_equal (type_of v) ty) goal.Tactics.ctx in
    Tactics.every (List.map (fun v -> Tactics.strip_assume_tac (specialise v cases)) targets) goal in
  let force ?(rules = []) ?(splits = []) facts goal =
    prove goal (Tactics.every (Tactics.repeat Tactics.strip_tac :: List.map split_on splits
                               @ [ Reasoner.force ~ss:(Simp.addsimps simpset rules) facts ])) in
  (* A container law of [nesting] at the element and target types, stated
     through the public operations as [expected] says. *)
  let public (nesting : Datatype_registry.nesting) element target expected law =
    let at = law_at nesting element target and at_target = law_at nesting target target in
    Container_proof.by_unfolding [ at nesting.map_law; at nesting.every_law; at nesting.member_law;
                                   at_target nesting.every_law; at_target nesting.member_law ] expected (at law) in
  (* [⊢ ∀d. motive d] by the induction theorem of [datatype], the case of
     its constructor [i] proved by [prove_case i case]. *)
  let by_induction ?(instance = []) (datatype : Datatype_registry.t) motive prove_case =
    let instantiated = beta_rule (specialise motive (instantiate_type_variables instance datatype.induct)) in
    let premise, _ = destruct_implication (conclusion instantiated) in
    let cases = List.mapi (fun i case -> Conversion_proof.by_normal case (prove_case i case))
        (split_conjuncts (List.length datatype.constructors) premise) in
    modus_ponens instantiated (list_conj cases) in
  (* [⊢ goal] from theorems of its premises [hypotheses], by {!force} on
     the implication. *)
  let entail ?(facts = []) hypotheses goal =
    let implication = List.fold_right (fun hypothesis goal -> make_implication (conclusion hypothesis, goal)) hypotheses goal in
    List.fold_left modus_ponens (force facts implication) hypotheses in
  (* From [⊢ ∃x. P x], what [k] proves from [P x'] for a fresh [x']. The
     witnesses of nested obtains are kept apart by remembering them all. *)
  let obtained = ref [] in
  let obtain exists_theorem k =
    let bound, body = destruct_exists (conclusion exists_theorem) in
    let avoid = !obtained @ free_variables (conclusion exists_theorem) @ List.concat_map free_variables (hypotheses exists_theorem) in
    let fresh = variant avoid bound in
    obtained := fresh :: !obtained;
    let body = substitute [ fresh, to_variable bound ] body in
    choose fresh exists_theorem (k fresh (assumption body)) in
  (* [⊢ ∃x. P x] from the witness [w] and [⊢ P w]. *)
  let witness goal w proof =
    let bound, body = destruct_exists goal in
    exists goal w (Conversion_proof.by_normal (substitute [ w, to_variable bound ] body) proof) in
  (* The same, [P w] entailed by the theorems [facts]. *)
  let witness_entailed goal w facts =
    let bound, body = destruct_exists goal in
    witness goal w (entail facts (substitute [ w, to_variable bound ] body)) in
  (* [⊢ Q] from [⊢ P ⇒ Q] and a theorem of [P] up to normalisation. *)
  let premise_by law fact =
    modus_ponens law (Conversion_proof.by_normal (fst (destruct_implication (conclusion law))) fact) in
  let shape_cases_at ty = instantiate_type_variables (at ty) shape.cases in
  let u = make_variable ("u", level_ty) in
  (* {3 Restricted container laws, through the public operations} *)
  let predicate_variable ty = make_variable ("P", make_function_type (ty, prop_type)) in
  let function_variable source target = make_variable ("g", make_function_type (source, target)) in
  let injective_on_statement predicate g =
    let ty = fst (destruct_function_type (type_of g)) in
    let a = make_variable ("a", ty) and b = make_variable ("b", ty) in
    make_iterated_forall ([ a; b ], make_implication (make_application (predicate, a), make_implication (
        make_application (predicate, b), make_implication (
          make_equation (make_application (g, a), make_application (g, b)), make_equation (a, b))))) in
  let stored_type (nesting : Datatype_registry.nesting) element = substitute_types [ element, to_type_variable nesting.hole ] nesting.body in
  (* [⊢ ∀P g l r. injective_on P g ⇒ every P l ⇒ every P r ⇒ (map g l = map g r) = (l = r)],
     or with [~iff:false] its implication from left to right. *)
  let injective_on_law ?(iff = true) (nesting : Datatype_registry.nesting) element target =
    let predicate = predicate_variable element and g = function_variable element target in
    let left = make_variable ("left", stored_type nesting element) and right = make_variable ("right", stored_type nesting element) in
    let every v = make_applications (every_at nesting element, [ predicate; v ])
    and map v = make_applications (map_at nesting element target, [ g; v ]) in
    let statement = make_iterated_forall ([ predicate; g; left; right ], make_implication (injective_on_statement predicate g,
        make_implication (every left, make_implication (every right, make_implication (
          make_equation (map left, map right), make_equation (left, right)))))) in
    let law = public nesting element target statement nesting.injective_on in
    if not iff then law else
    let premises = [ injective_on_statement predicate g; every left; every right ] in
    let forward = List.fold_left (fun law premise -> modus_ponens law (assumption premise))
        (specialise_list [ predicate; g; left; right ] law) premises in
    let same = make_equation (map left, map right) in
    let backward = apply_to_term (make_application (map_at nesting element target, g)) (assumption (make_equation (left, right))) in
    let equivalence = implication_antisymmetry_rule (discharge same (modus_ponens forward (assumption same)))
        (discharge (make_equation (left, right)) backward) in
    generalise_list [ predicate; g; left; right ] (List.fold_right discharge premises equivalence) in
  (* [⊢ ∀P g v. injective_on P g ⇒ every (λy. ∃x. P x ∧ g x = y) v ⇒ ∃s. map g s = v ∧ every P s]. *)
  let lift_on_law (nesting : Datatype_registry.nesting) element target =
    let predicate = predicate_variable element and g = function_variable element target in
    let value = make_variable ("value", stored_type nesting target) and source = make_variable ("source", stored_type nesting element) in
    let x = make_variable ("x", element) and y = make_variable ("y", target) in
    let covered = make_abstraction (y, make_exists (x, make_conjunction (make_application (predicate, x),
                                                                        make_equation (make_application (g, x), y)))) in
    let statement = make_iterated_forall ([ predicate; g; value ], make_implication (injective_on_statement predicate g,
        make_implication (make_applications (every_at nesting target, [ covered; value ]),
                          make_exists (source, make_conjunction (
                              make_equation (make_applications (map_at nesting element target, [ g; source ]), value),
                              make_applications (every_at nesting element, [ predicate; source ])))))) in
    public nesting element target statement nesting.lift_on in
  (* {3 Shapes} *)
  let wf_alpha u s = wf_at alpha u s in
  let leaf_at ty = Kernel.instantiate (at ty) leaf in
  let s = make_variable ("s", shape_ty) in
  let instantiated_layer j theorem = instantiate_type_variables (at (List.nth layers j)) theorem in
  (* [⊢ ∀s. wf top s ⇒ ∃a. leaf a = s] and
     [⊢ ∀u s. wf (under_i u) s ⇒ ∃h. s = layer_i h ∧ every_i (wf u) h]. *)
  let shape_split = [ shape_ty, shape.cases ] in
  let top_leaf =
    let a = make_variable ("a", alpha) in
    force ~splits:shape_split [] (make_forall (s, make_implication (wf_alpha top s,
        make_exists (a, make_equation (make_application (leaf, a), s))))) in
  let under_layers = List.mapi (fun i _ ->
      let nesting = List.nth layer_nestings i in
      let h = make_variable ("h", stored_type nesting shape_ty) in
      force ~splits:shape_split [] (make_iterated_forall ([ u; s ], make_implication (wf_alpha (under i u) s,
          make_exists (h, make_conjunction (make_equation (s, make_application (List.nth layer_constants i, h)),
                                            make_applications (every_at nesting shape_ty, [ make_application (wf, u); h ]))))))) layers in
  (* [⊢ ∀l r. (map_j leaf l = map_j leaf r) = (l = r)] and
     [⊢ ∀v. every_j (wf top) v ⇒ ∃g. map_j leaf g = v], for each layer and
     each container of a field. *)
  let leaf_laws (nesting : Datatype_registry.nesting) =
    let everywhere = make_abstraction (make_variable ("x", alpha), truth_term) in
    let trivially = force [] (injective_on_statement everywhere leaf) in
    let left = make_variable ("left", stored_type nesting alpha) and right = make_variable ("right", stored_type nesting alpha) in
    let discharge_premise law = modus_ponens law (force [] (fst (destruct_implication (conclusion law)))) in
    let injective = beta_rule (specialise_list [ everywhere; leaf; left; right ] (injective_on_law nesting alpha shape_ty)) in
    let injective = generalise_list [ left; right ] (discharge_premise (discharge_premise (discharge_premise injective))) in
    let value = make_variable ("value", stored_type nesting shape_ty) and g = make_variable ("g", stored_type nesting alpha) in
    let well_formed = assumption (make_applications (every_at nesting shape_ty, [ make_application (wf, top); value ])) in
    let law = beta_rule (specialise_list [ everywhere; leaf; value ] (lift_on_law nesting alpha shape_ty)) in
    let law = modus_ponens law (Conversion_proof.by_normal (fst (destruct_implication (conclusion law))) trivially) in
    let covered = entail ~facts:[ top_leaf ] [ well_formed ] (fst (destruct_implication (conclusion law))) in
    let goal = make_exists (g, make_equation (make_applications (map_at nesting alpha shape_ty, [ leaf; g ]), value)) in
    let lift = obtain (modus_ponens law covered) (fun source both -> witness goal source (left_conjunct both)) in
    let lift = generalise value (discharge (conclusion well_formed) lift) in
    injective, lift in
  let layer_leaf_laws = List.map leaf_laws layer_nestings in
  let below_of_layer = Array.of_list (List.map shape_at layers) in
  (* For each layer [j]: [unflat_j] keeps shapes well formed one layer
     further down, is injective on well-formed shapes, and reaches every
     shape well formed one layer further down. *)
  let unflat_laws = List.mapi (fun j layer ->
      let below = shape_at layer in
      let wf_below u s = wf_at layer u s in
      let t = make_variable ("t", below) and t' = make_variable ("t'", below) in
      let split = [ below, shape_cases_at layer ] in
      let unflat_of s = make_application (unflat j, s) in
      (* [⊢ ∀u t. wf u t ⇒ wf (snoc_j u) (unflat_j t)]. *)
      let preserved = by_induction level (make_abstraction (u, make_forall (t, make_implication (wf_below u t,
                                                                                               wf_alpha (snoc j u) (unflat_of t)))))
          (fun _ case -> force ~splits:split [] case) in
      (* [⊢ ∀u t t'. wf u t ⇒ wf u t' ⇒ (unflat_j t = unflat_j t') = (t = t')]. *)
      let injective = by_induction level (make_abstraction (u, make_iterated_forall ([ t; t' ], make_implication (wf_below u t,
          make_implication (wf_below u t', make_equation (make_equation (unflat_of t, unflat_of t'), make_equation (t, t')))))))
          (fun i case -> match strip_forall case with
             | [ level_variable ], body when type_equal (type_of level_variable) level_ty ->
                 (* One layer [k] further down, both shapes are layers whose
                    contents are well formed, and [unflat_j] maps the contents. *)
                 let k = i - 1 in
                 let nesting = List.nth layer_nestings k in
                 let hypothesis, statement = destruct_implication body in
                 let vars, body = strip_forall statement in
                 let t, t' = match vars with [ t; t' ] -> t, t' | _ -> Internal_error.violated "nonuniform datatype: two shapes" in
                 let first, rest = destruct_implication body in
                 let second, goal = destruct_implication rest in
                 let wf_u = make_application (Kernel.instantiate (at layer) wf, level_variable) in
                 let layered = instantiated_layer j (List.nth under_layers k) in
                 let split value premise =
                   modus_ponens (specialise_list [ level_variable; value ] layered) (assumption premise) in
                 let premise = entail [ assumption hypothesis ] (injective_on_statement wf_u (unflat j)) in
                 let proof = obtain (split t first) (fun h first_layer ->
                     obtain (split t' second) (fun h' second_layer ->
                         let law = specialise_list [ wf_u; unflat j; h; h' ] (injective_on_law nesting below shape_ty) in
                         let mapped = List.fold_left premise_by law
                             [ premise; right_conjunct first_layer; right_conjunct second_layer ] in
                         entail [ left_conjunct first_layer; left_conjunct second_layer; mapped ] goal)) in
                 generalise level_variable (discharge hypothesis (generalise_list [ t; t' ] (discharge first (discharge second proof))))
             | _ -> force ~splits:split ~rules:(List.map fst layer_leaf_laws) [] case) in
      (* [⊢ ∀u s. wf (snoc_j u) s ⇒ ∃t. wf u t ∧ unflat_j t = s]. *)
      let snoc_equations = snd (List.nth snocs j) in
      let reached = by_induction level (make_abstraction (u, make_forall (s, make_implication (wf_alpha (snoc j u) s,
          make_exists (t, make_conjunction (wf_below u t, make_equation (unflat_of t, s)))))))
          (fun i case ->
             (* The level and induction hypothesis of a step case. *)
             let step, statement = match strip_forall case with
               | [ v ], body when type_equal (type_of v) level_ty ->
                   let hypothesis, statement = destruct_implication body in Some (v, hypothesis), statement
               | _ -> None, case in
             let s, body = destruct_forall statement in
             let premise, goal = destruct_implication body in
             let premise = assumption premise in
             let proof = match step with
               | None ->
                 (* At the top, a shape one layer down is a layer of leaves. *)
                 let layered = modus_ponens (specialise_list [ top; s ] (List.nth under_layers j))
                     (Rewrite.pure_rewrite_rule snoc_equations premise) in
                 obtain layered (fun h both ->
                     let leaves = modus_ponens (specialise h (snd (List.nth layer_leaf_laws j))) (right_conjunct both) in
                     obtain leaves (fun g mapped ->
                         witness_entailed goal (make_application (leaf_at layer, g)) [ left_conjunct both; mapped ]))
               | Some (level_variable, hypothesis) ->
                 let k = i - 1 in
                 let nesting = List.nth layer_nestings k in
                 let hypothesis = assumption hypothesis in
                 let snoc_u = snoc j level_variable in
                 let layered = modus_ponens (specialise_list [ snoc_u; s ] (List.nth under_layers k))
                     (Rewrite.pure_rewrite_rule snoc_equations premise) in
                 obtain layered (fun h both ->
                     let wf_u = make_application (Kernel.instantiate (at layer) wf, level_variable) in
                     let law = specialise_list [ wf_u; unflat j; h ] (lift_on_law nesting below shape_ty) in
                     let law = modus_ponens law (entail ~facts:[ specialise level_variable injective ] []
                                                   (fst (destruct_implication (conclusion law)))) in
                     let covered = entail [ hypothesis; right_conjunct both ] (fst (destruct_implication (conclusion law))) in
                     obtain (modus_ponens law covered) (fun source mapped ->
                         let w = make_application (Kernel.instantiate (at layer) (List.nth layer_constants k), source) in
                         witness_entailed goal w [ left_conjunct both; mapped ])) in
             let proof = generalise s (discharge (conclusion premise) proof) in
             match step with
             | Some (level_variable, hypothesis) -> generalise level_variable (discharge hypothesis proof)
             | None -> proof) in
      preserved, injective, reached) layers in
  (* {3 Raw values} *)
  let raw_split ty = [ substitute_types (at ty) raw_ty, instantiate_type_variables (at ty) raw.cases ] in
  let raw_laws = List.mapi (fun j layer ->
      let preserved, injective, reached = List.nth unflat_laws j in
      let raw_below = substitute_types (at layer) raw_ty in
      let r = make_variable ("r", raw_below) and r' = make_variable ("r'", raw_below) in
      let raw_unflat_of r = make_application (raw_unflat j, r) in
      let wf_u u = make_application (Kernel.instantiate (at layer) wf, u) in
      (* The injectivity laws as rules from an equation of images to one of
         sources, which a search applies backwards to an equation goal. *)
      let injective_rule =
        let t = make_variable ("t", below_of_layer.(j)) and t' = make_variable ("t'", below_of_layer.(j)) in
        let premises = [ wf_at layer u t; wf_at layer u t' ] in
        let images = make_equation (make_application (unflat j, t), make_application (unflat j, t')) in
        let equivalence = List.fold_left (fun law premise -> modus_ponens law (assumption premise))
            (specialise_list [ u; t; t' ] injective) premises in
        generalise_list [ u; t; t' ] (List.fold_right discharge premises
          (discharge images (equality_modus_ponens equivalence (assumption images)))) in
      let stored_injective = List.map (fun nesting ->
          let law = specialise_list [ wf_u u; unflat j ] (injective_on_law ~iff:false nesting below_of_layer.(j) shape_ty) in
          let sources = match strip_forall (conclusion law) with
            | [ left; right ], _ -> [ left; right ]
            | _ -> Internal_error.violated "nonuniform datatype: an injectivity law of two values" in
          let law = specialise_list sources law in
          let premise = fst (destruct_implication (conclusion law)) in
          generalise u (generalise_list sources (modus_ponens law (entail ~facts:[ specialise u injective ] [] premise))))
          field_nestings in
      (* [⊢ ∀r u. ok r u ⇒ ok (raw_unflat_j r) (snoc_j u)]. *)
      let raw_preserved = by_induction ~instance:(at layer) raw
          (make_abstraction (r, make_forall (u, make_implication (ok_at layer r u, ok_at alpha (raw_unflat_of r) (snoc j u)))))
          (fun _ case -> force [ preserved ] case) in
      (* [⊢ ∀r u r'. ok r u ⇒ ok r' u ⇒ raw_unflat_j r = raw_unflat_j r' ⇒ r = r']. *)
      let raw_injective = by_induction ~instance:(at layer) raw
          (make_abstraction (r, make_iterated_forall ([ u; r' ], make_implication (ok_at layer r u, make_implication (ok_at layer r' u,
              make_implication (make_equation (raw_unflat_of r, raw_unflat_of r'), make_equation (r, r')))))))
          (fun _ case -> force ~splits:(raw_split layer) (injective_rule :: stored_injective) case) in
      (* [⊢ ∀r u. ok r (snoc_j u) ⇒ ∃r'. ok r' u ∧ raw_unflat_j r' = r]: a
         field at a time, each shape and container of shapes read back by
         the laws of the shapes, each recursive argument by induction. *)
      let raw_reached = by_induction raw
          (let r = make_variable ("r", raw_ty) in
           make_abstraction (r, make_forall (u, make_implication (ok_at alpha r (snoc j u),
               make_exists (r', make_conjunction (ok_at layer r' u, make_equation (raw_unflat_of r', r)))))))
          (fun i case ->
             let constructor = List.nth raw.constructors i and roles = List.nth roles i in
             let rec strip count term =
               if count = 0 then [], term else
                 let x, body = destruct_forall term in
                 let xs, body = strip (count - 1) body in x :: xs, body in
             let fields, body = strip (List.length roles) case in
             let recursive = List.length (List.filter (function Uniform | Layered _ -> true | Plain _ | Element | Stored _ -> false) roles) in
             let rec hypotheses count body =
               if count = 0 then [], body else
                 let hypothesis, rest = destruct_implication body in
                 let others, body = hypotheses (count - 1) rest in hypothesis :: others, body in
             let induction_hypotheses, statement = hypotheses recursive body in
             let u, statement = destruct_forall statement in
             let premise, goal = destruct_implication statement in
             let ok_fields = assumption premise in
             let wf_u = wf_u u in
             let rec gather roles fields hypotheses preimages facts = match roles, fields with
               | [], [] ->
                   let w = make_applications (Kernel.instantiate (at layer) (constant constructor), List.rev preimages) in
                   witness_entailed goal w facts
               | role :: roles, x :: fields ->
                   let continue_with ?(hypotheses = hypotheses) preimage fact =
                     gather roles fields hypotheses (preimage :: preimages) (fact @ facts) in
                   (match role with
                    | Plain _ -> continue_with x []
                    | Element ->
                        let shaped = entail [ ok_fields ] (wf_alpha (snoc j u) x) in
                        obtain (modus_ponens (specialise_list [ u; x ] reached) shaped) (fun t both -> continue_with t [ both ])
                    | Stored (_, nesting) ->
                        let stored = entail [ ok_fields ] (make_applications (every_at nesting shape_ty, [ make_application (wf, snoc j u); x ])) in
                        let law = beta_rule (specialise_list [ wf_u; unflat j; x ] (lift_on_law nesting below_of_layer.(j) shape_ty)) in
                        let injective_premise, _ = destruct_implication (conclusion law) in
                        let law = modus_ponens law (entail ~facts:[ specialise u injective ] [] injective_premise) in
                        let covered = entail ~facts:[ specialise u reached ] [ stored ] (fst (destruct_implication (conclusion law))) in
                        obtain (modus_ponens law covered) (fun source both -> continue_with source [ both ])
                    | Uniform | Layered _ ->
                        let level = match role with Layered l -> under l u | Uniform | Plain _ | Element | Stored _ -> u in
                        let hypothesis, hypotheses = match hypotheses with
                          | hypothesis :: hypotheses -> hypothesis, hypotheses
                          | [] -> Internal_error.violated "nonuniform datatype: an induction hypothesis for each recursive argument" in
                        let argument = entail [ ok_fields ] (ok_at alpha x (snoc j level)) in
                        obtain (modus_ponens (specialise level (assumption hypothesis)) argument)
                          (fun r both -> continue_with ~hypotheses r [ both ]))
               | _ -> Internal_error.violated "nonuniform datatype: a role for each field" in
             let proof = gather roles fields induction_hypotheses [] [] in
             let proof = generalise u (discharge premise proof) in
             generalise_list fields (List.fold_right discharge induction_hypotheses proof)) in
      raw_preserved, raw_injective, raw_reached) layers in
  (* {2 The datatype} *)
  let subtype =
    let r = make_variable ("r", raw_ty) in
    Environment.declare environment (fun signature -> Subtype.define signature
        { Subtype_spec.name; representation = internal "rep"; parameters = spec.parameters;
          predicate = make_abstraction (r, ok_at alpha r top) }) in
  let dty = subtype.Subtype.ty in
  let subtype_at ty = Subtype.instantiate (at ty) subtype in
  let rep_at ty value = make_application ((subtype_at ty).Subtype.rep, value) in
  let member_at ty value = beta_rule (Subtype.member_rep (subtype_at ty) value) in
  let field_type role = match role with
    | Plain ty | Stored (ty, _) -> ty
    | Element -> alpha
    | Uniform -> dty
    | Layered j -> substitute_types (at (List.nth layers j)) dty in
  (* [⊢ ∀x y. (raw_unflat_j (rep x) = raw_unflat_j (rep y)) = (x = y)], at
     [T (G_j α)]. *)
  let layered_injective = List.mapi (fun j layer ->
      let _, raw_injective, _ = List.nth raw_laws j in
      let x = make_variable ("x", field_type (Layered j)) and y = make_variable ("y", field_type (Layered j)) in
      let images = make_equation (make_application (raw_unflat j, rep_at layer x), make_application (raw_unflat j, rep_at layer y)) in
      let reps = List.fold_left modus_ponens (specialise_list [ rep_at layer x; top; rep_at layer y ] raw_injective)
          [ member_at layer x; member_at layer y; assumption images ] in
      let equal = equality_modus_ponens (specialise_list [ x; y ] (Subtype.rep_inj_eq (subtype_at layer))) reps in
      let back = apply_to_term (Kernel.instantiate [] (raw_unflat j))
          (apply_to_term (subtype_at layer).Subtype.rep (assumption (make_equation (x, y)))) in
      generalise_list [ x; y ] (implication_antisymmetry_rule (discharge images equal) (discharge (make_equation (x, y)) back))) layers in
  let field_leaf_laws = List.map leaf_laws field_nestings in
  let encode role x = match role with
    | Plain _ -> x
    | Element -> make_application (leaf, x)
    | Stored (_, nesting) -> make_applications (map_at nesting alpha shape_ty, [ leaf; x ])
    | Uniform -> rep_at alpha x
    | Layered j -> make_application (raw_unflat j, rep_at (List.nth layers j) x) in
  let constructors = List.map2 (fun (constructor : Datatype_spec.constructor) roles ->
      let raw_constructor = constant (List.nth raw.constructors (Internal_error.expected "a constructor"
          (List.find_index (fun (c : Datatype_spec.constructor) -> c == constructor) sort.constructors))) in
      let xs = variables [] "x" (List.map field_type roles) in
      let encoded = make_applications (raw_constructor, List.map2 encode roles xs) in
      let facts = List.concat (List.map2 (fun role x -> match role with
          | Uniform -> [ member_at alpha x ]
          | Layered j ->
              let raw_preserved, _, _ = List.nth raw_laws j in
              [ modus_ponens (specialise_list [ rep_at (List.nth layers j) x; top ] raw_preserved) (member_at (List.nth layers j) x) ]
          | Plain _ | Element | Stored _ -> []) roles xs) in
      let okay = entail facts (ok_at alpha encoded top) in
      let obligation = Schemas.unique_skolem xs (generalise_list xs (Subtype.unique_element subtype encoded okay)) in
      let cname = Ident.to_string constructor.name in
      let construction = Environment.declare environment (fun signature -> new_specification signature cname obligation) in
      let constant = make_constant (Environment.signature environment) (cname, []) in
      cname, constant, roles, construction) sort.constructors roles in
  let constants = List.map (fun (_, constant, _, _) -> constant) constructors in
  let constructions = List.map (fun (_, _, _, construction) -> construction) constructors in
  (* An equation of constructions decided through their representations:
     [rep] is injective, each construction represents its fields' codes,
     and the codes are those of a raw constructor, decided by the raw
     type's laws and the injectivity of each field's code. *)
  let rep_rules = Subtype.rep_inj_eq subtype :: List.map (fun layer -> Subtype.rep_inj_eq (subtype_at layer)) layers in
  let code_rules = raw.injective @ Datatype_registry.distinct raw @ shape.injective @ List.map fst field_leaf_laws
                   @ rep_rules @ layered_injective in
  let decide equation expected =
    let left, right = destruct_equation equation in
    let reps = sym (specialise_list [ left; right ] (Subtype.rep_inj_eq subtype)) in
    let coded = Rewrite.pure_rewrite_conversion constructions (right_side (conclusion reps)) in
    let decided = Rewrite.pure_rewrite_conversion code_rules (right_side (conclusion coded)) in
    let result = transitivity reps (transitivity coded decided) in
    let reached = right_side (conclusion result) in
    (* The raw type states its recursive arguments' equations after its
       fields'; the conjuncts are the expected ones in another order. *)
    if alpha_equal reached expected then result
    else transitivity result (prove (make_equation (reached, expected)) (Reasoner.force ~ss:Simp.basic_ss [])) in
  let fields_of (_, _, roles, _) suffix avoid = variables avoid ("x" ^ suffix) (List.map field_type roles) in
  let injectivity = List.filter_map (fun ((_, constant, roles, _) as constructor) ->
      if roles = [] then None else
        let xs = fields_of constructor "" [] in
        let ys = fields_of constructor "'" xs in
        let equation = make_equation (make_applications (constant, xs), make_applications (constant, ys)) in
        let expected = Internal_error.expected "a conjunction"
            (List.fold_right (fun (x, y) rest -> Some (match rest with
                 | None -> make_equation (x, y)
                 | Some rest -> make_conjunction (make_equation (x, y), rest))) (List.combine xs ys) None) in
        Some (generalise_list (xs @ ys) (decide equation expected))) constructors in
  let distinct_table = List.map (fun ((_, constant, _, _) as constructor) ->
      List.map (fun ((_, constant', _, _) as constructor') ->
          if constant == constant' then None else
            let xs = fields_of constructor "" [] in
            let ys = fields_of constructor' "'" xs in
            Some (generalise_list (xs @ ys) (decide (make_equation (make_applications (constant, xs), make_applications (constant', ys)))
                                                falsity_term))) constructors) constructors in
  let distinct_at i i' = match List.nth (List.nth distinct_table i) i' with
    | Some theorem -> theorem
    | None -> invalid_arg "nonuniform datatype: distinct_at" in
  let distinct = List.concat_map (List.filter_map Fun.id) distinct_table in
  (* [⊢ ∀d. ∨_c ∃xs. d = c xs]: the representation of [d] is a raw
     constructor, each of whose fields is the code of a field. *)
  let d = make_variable ("d", dty) in
  let disjuncts = List.map (fun ((_, constant, _, _) as constructor) ->
      let xs = fields_of constructor "" [ d ] in
      List.fold_right (fun x body -> make_exists (x, body)) xs (make_equation (d, make_applications (constant, xs)))) constructors in
  let cases =
    let represented = make_application (subtype.Subtype.rep, d) in
    let raw_cases = specialise represented raw.cases in
    let raw_disjuncts = Internal_error.expected "the raw disjuncts"
        (let rec split count term = if count = 1 then Some [ term ] else
             Option.map (fun rest -> fst (destruct_disjunction term) :: rest) (split (count - 1) (snd (destruct_disjunction term))) in
         split (List.length constructors) (conclusion raw_cases)) in
    let member = member_at alpha d in
    generalise d (disj_map raw_disjuncts raw_cases (fun i case ->
        let _, constant, roles, construction = List.nth constructors i in
        let target = List.nth disjuncts i in
        choose_chain_fresh (d :: !obtained) (List.length roles) case (fun codes equation ->
            let ok_codes = Rewrite.pure_rewrite_rule [ equation ] member in
            let rec gather roles codes preimages facts = match roles, codes with
              | [], [] ->
                  let preimages = List.rev preimages in
                  let built = make_applications (constant, preimages) in
                  let reps = entail (equation :: specialise_list preimages construction :: facts)
                      (make_equation (represented, make_application (subtype.Subtype.rep, built))) in
                  let equal = equality_modus_ponens (specialise_list [ d; built ] (Subtype.rep_inj_eq subtype)) reps in
                  exists_chain target preimages equal
              | role :: roles, code :: codes ->
                  let continue_with preimage fact = gather roles codes (preimage :: preimages) (fact @ facts) in
                  (match role with
                   | Plain _ -> continue_with code []
                   | Element ->
                       let shaped = entail [ ok_codes ] (wf_alpha top code) in
                       obtain (modus_ponens (specialise code top_leaf) shaped) (fun a leaf_equation -> continue_with a [ leaf_equation ])
                   | Stored (_, nesting) ->
                       let index = Internal_error.expected "a field container" (List.find_index (fun n -> n == nesting) field_nestings) in
                       let stored = entail [ ok_codes ] (make_applications (every_at nesting shape_ty, [ make_application (wf, top); code ])) in
                       obtain (modus_ponens (specialise code (snd (List.nth field_leaf_laws index))) stored)
                         (fun g mapped -> continue_with g [ mapped ])
                   | Uniform ->
                       let okay = entail [ ok_codes ] (ok_at alpha code top) in
                       obtain (equality_modus_ponens (Subtype.range_at subtype code) okay) (fun x reps -> continue_with x [ reps ])
                   | Layered j ->
                       let layer = List.nth layers j in
                       let _, _, raw_reached = List.nth raw_laws j in
                       let okay = entail [ ok_codes ] (ok_at alpha code (snoc j top)) in
                       obtain (modus_ponens (specialise_list [ code; top ] raw_reached) okay) (fun r both ->
                           let okay, unflattened = conjunct_pair both in
                           obtain (equality_modus_ponens (Subtype.range_at (subtype_at layer) r) okay)
                             (fun x reps -> continue_with x [ unflattened; reps ])))
              | _ -> Internal_error.violated "nonuniform datatype: a role for each code" in
            gather roles codes [] []))) in
  (* [⊢ ∀p. (∀xs. p (c₁ xs)) ∧ … ⇒ ∀d. p d], by the cases. *)
  let induction =
    let p = make_variable ("p", make_function_type (dty, prop_type)) in
    let premises = List.map (fun ((_, constant, _, _) as constructor) ->
        let xs = fields_of constructor "" [ p; d ] in
        make_iterated_forall (xs, make_application (p, make_applications (constant, xs)))) constructors in
    let premise = Internal_error.expected "a premise" (List.fold_right (fun premise rest -> Some (match rest with
        | None -> premise
        | Some rest -> make_conjunction (premise, rest))) premises None) in
    let parts = conj_parts (List.length premises) (assumption premise) in
    let holds = disj_elim disjuncts (specialise d cases) (fun i case ->
        let _, _, roles, _ = List.nth constructors i in
        choose_chain_fresh [ p; d ] (List.length roles) case (fun xs equation ->
            equality_modus_ponens (apply_to_term p (sym equation)) (specialise_list xs (List.nth parts i)))) 0 in
    generalise p (discharge premise (generalise d holds)) in
  { subtype; constants;
    arguments = List.map (fun (cname, _, roles, _) -> cname, List.map (fun role -> Datatype_registry.Field (field_type role)) roles) constructors;
    injectivity; distinct; distinct_at; cases; induction }
