[@@@warning "+4"]

open Kernel

let refuse codata message = Refusal.refuse ("codata " ^ Ident.to_string codata ^ ": " ^ message)

(* The field types of a constructor of [ty], from its type. *)
let field_types ty constructor =
  let rec fields acc constructor_type =
    if type_equal constructor_type ty then List.rev acc
    else let domain, range = Syntax.destruct_function_type constructor_type in fields (domain :: acc) range in
  fields [] (type_of constructor)

let variables base types = List.mapi (fun index ty -> make_variable (base ^ string_of_int (index + 1), ty)) types

let prove ~codata ~ty ~observation ~coinduct ~(layer : Datatype.t) ~constructors ~view_constructors ~case
    ~case_definition =
  let fail message = refuse codata message in
  let layer_constructors = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) layer.constructors in
  if List.length layer_constructors <> List.length constructors then fail "the layer has another number of constructors";
  let fields = List.map (field_types ty) constructors in
  let view value = make_application (observation, value) in
  (* [⊢ T.view (C xs) = T.layer.C xs] at the given fields. *)
  let observed index arguments =
    let equation = Internal_error.nth view_constructors index in
    if List.length (fst (Syntax.strip_forall (conclusion equation))) <> List.length arguments then
      fail "an equation of a constructor is not quantified over its fields";
    Logic.specialise_list arguments equation in
  (* From [C_i xs = C_j ys], [T.layer.C_i xs = T.layer.C_j ys]. *)
  let layered i xs j ys equal =
    let congruence = application_congruence (reflexivity observation) equal in
    transitivity (Conversion.sym (observed i xs)) (transitivity congruence (observed j ys)) in
  let applied index arguments = Syntax.make_applications (Internal_error.nth constructors index, arguments) in
  let indices = List.init (List.length constructors) Fun.id in
  let simpset = Simp.addsimps Simp.basic_ss (Datatype.distinct layer @ layer.injective) in
  (* Each theorem is proved within the grades of the definitions and layer
     theorems it is proved from, so that a rule of the simpset or ruleset
     above them is refused rather than raising the grade of the view. *)
  let bound = Tactics.joined_grade
      (coinduct :: case_definition :: layer.cases :: view_constructors
       @ Datatype.distinct layer @ layer.injective @ layer.eliminator.equations) in
  (* Equal observations give equal values, by coinduction with the relation
     of equal observations, which every observation preserves. *)
  let extensional =
    let x = make_variable ("x", ty) and y = make_variable ("y", ty) in
    let relation = Syntax.make_abstractions ([ x; y ], Syntax.make_equation (view x, view y)) in
    let instance = Conversion.beta_rule (Logic.specialise relation coinduct) in
    let premise, _ = Syntax.destruct_implication (conclusion instance) in
    let x, y = match fst (Syntax.strip_forall premise) with
      | [ x; y ] -> x, y
      | _ -> fail "its coinduction does not relate two values" in
    let preserved =
      try
        Tactics.prove ~bound premise
          Tactics.(x_gen_tac x >> x_gen_tac y >> disch_tac
                   >> strip_assume_tac (Logic.specialise (view x) layer.cases) >> Reasoner.auto ~ss:simpset [])
      with Failure message | Kernel.Refused message | Refusal.Refused message -> fail ("equal observations could not be shown preserved: " ^ message) in
    Logic.modus_ponens instance preserved in
  (* Every value is a constructor applied to the fields of its observation. *)
  let exhaust =
    let s = make_variable ("s", ty) in
    let alternatives = List.mapi (fun index types ->
        let arguments = variables "x" types in
        Syntax.make_iterated_exists (arguments, Syntax.make_equation (s, applied index arguments))) fields in
    let count = List.length alternatives in
    let select index =
      let rights = Tactics.every (List.init index (fun _ -> Tactics.disj2_tac)) in
      if index = count - 1 then rights else Tactics.(rights >> disj1_tac) in
    let finish observation_of_s =
      let left, right = Syntax.destruct_equation (conclusion observation_of_s) in
      if not (Kernel.alpha_equal left (view s)) then Refusal.refuse "not an observation of the value";
      let head, arguments = Syntax.strip_applications right in
      let index = match List.find_index (Kernel.alpha_equal head) layer_constructors with
        | Some index -> index
        | None -> Refusal.refuse "not a layer constructor" in
      let value = applied index arguments in
      let equal = transitivity observation_of_s (Conversion.sym (observed index arguments)) in
      let found = Logic.modus_ponens (Logic.specialise_list [ s; value ] extensional) equal in
      Tactics.(select index >> every (List.map exists_tac arguments) >> accept_tac found) in
    let statement = Syntax.make_forall (s, Syntax.make_disjunctions alternatives) in
    try
      Tactics.prove ~bound statement
        Tactics.(x_gen_tac s >> strip_assume_tac (Logic.specialise (view s) layer.cases) >> first_x_assum finish)
    with Failure message | Kernel.Refused message | Refusal.Refused message -> fail ("its values could not be shown to be constructors: " ^ message) in
  let injective = List.filter_map (fun index ->
      let types = Internal_error.nth fields index in
      if types = [] then None else
        let xs = variables "x" types and ys = variables "y" types in
        let equal = Syntax.make_equation (applied index xs, applied index ys) in
        let componentwise = Rewrite.rewrite_rule layer.injective (layered index xs index ys (assume equal)) in
        let components = Logic.conjuncts (assume (conclusion componentwise)) in
        let rebuilt = List.fold_left2 (fun built x y ->
            match List.find_opt (fun component ->
                let left, right = Syntax.destruct_equation (conclusion component) in
                Kernel.alpha_equal left x && Kernel.alpha_equal right y) components with
            | Some component -> application_congruence built component
            | None -> application_congruence built (reflexivity x))
            (reflexivity (Internal_error.nth constructors index)) xs ys in
        Some (Logic.generalise_list (xs @ ys) (deduction_antisymmetry rebuilt componentwise))) indices in
  let distinct = List.concat_map (fun i ->
      List.filter_map (fun j ->
          if i = j then None else
            let xs = variables "x" (Internal_error.nth fields i) and ys = variables "y" (Internal_error.nth fields j) in
            let equal = Syntax.make_equation (applied i xs, applied j ys) in
            let absurd = Rewrite.rewrite_rule (Datatype.distinct layer) (layered i xs j ys (assume equal)) in
            if not (Kernel.alpha_equal (conclusion absurd) Syntax.falsity_term) then
              fail "two of its constructors could not be shown distinct";
            Some (Logic.generalise_list (xs @ ys) (Logic.not_intro (Logic.discharge equal absurd)))) indices) indices in
  let functions = let rec domains ty = match Syntax.as_function_type ty with
      | Some (domain, range) -> domain :: domains range
      | None -> [] in
    variables "f" (List.filteri (fun index _ -> index < List.length constructors) (domains (type_of case))) in
  let eliminations = layer.eliminator.equations in
  let case_simps = List.map (fun index ->
      let xs = variables "x" (Internal_error.nth fields index) in
      let statement = Syntax.make_iterated_forall (functions @ xs, Syntax.make_equation (
          Syntax.make_applications (case, functions @ [ applied index xs ]),
          Syntax.make_applications (Internal_error.nth functions index, xs))) in
      try
        Tactics.prove ~bound statement
          Tactics.(every (List.map x_gen_tac (functions @ xs))
                   >> rewrite_tac ((case_definition :: view_constructors) @ eliminations))
      with Failure message | Kernel.Refused message | Refusal.Refused message -> fail ("its case analysis could not be computed: " ^ message)) indices in
  (* The case analysis is the layer's, applied to the view. *)
  let case_view =
    let s = make_variable ("s", ty) in
    let combinator = layer.eliminator.combinator in
    let result = snd (Syntax.destruct_function_type (List.fold_left (fun ty _ ->
        snd (Syntax.destruct_function_type ty)) (type_of case) functions)) in
    let analysis = Syntax.at_type combinator
        (List.fold_right (fun f range -> Syntax.make_function_type (type_of f, range)) functions
           (Syntax.make_function_type (layer.ty, result))) in
    let statement = Syntax.make_iterated_forall (functions @ [ s ], Syntax.make_equation (
        Syntax.make_applications (case, functions @ [ s ]),
        Syntax.make_applications (analysis, functions @ [ view s ]))) in
    try Tactics.prove ~bound statement Tactics.(every (List.map x_gen_tac (functions @ [ s ])) >> rewrite_tac [ case_definition ])
    with Failure message | Kernel.Refused message | Refusal.Refused message -> fail ("its case analysis could not be read through the view: " ^ message) in
  Codata_view.make ~codata ~ty ~observation ~layer:(Ident.of_string (fst (Syntax.destruct_type layer.ty)))
    ~constructors ~case ~view_constructors ~exhaust ~distinct ~injective ~case_simps ~case_view ~extensional
