[@@@warning "+4"]

open Kernel

type derived = {
  constant : term;
  laws : thm list;
  facts : (Ident.t * thm list * Attribute.t list) list;
}

exception Not_derivable

let variable name ty = make_variable (name, ty)
let applied operation arguments = Syntax.make_applications (operation, arguments)
let arrows domains range = List.fold_right (fun domain ty -> Syntax.make_function_type (domain, ty)) domains range

let nestings (datatype : Datatype.t) =
  List.concat_map (fun (constructor : Datatype.constructor) ->
      List.filter_map (function Datatype.Nested nesting -> Some nesting | Datatype.Rec | Datatype.Field _ -> None)
        constructor.arguments) datatype.constructors

(* The nested argument's recorded test, which a datatype stored in it
   needs. *)
let nested_test (nesting : Datatype_registry.nesting) =
  match nesting.equal_by with
  | Some operation -> operation
  | None -> raise Not_derivable

let derive environment ~bound ~name (datatype : Datatype.t) (vocabulary : Literal_equality.Vocabulary.t) ~field_test
    (container : Derivation_handler.container) =
  let spec = container.spec in
  let function_type, rest = Syntax.destruct_function_type (type_of spec.mapping) in
  let parameter, target = Syntax.destruct_function_type function_type in
  let value_type = fst (Syntax.destruct_function_type rest) in
  let datatype = Datatype.instantiate (Syntax.type_match datatype.ty value_type []) datatype in
  let other = Datatype.instantiate [ target, to_type_variable parameter ] datatype in
  let result = type_of vocabulary.truth in
  let test_type source other_element = arrows [ source; other_element ] result in
  let signature_of_test = arrows [ test_type parameter target; datatype.ty; other.ty ] result in
  let constant_name = Generated_name.member "equal_by" name in
  let r = variable "r" (test_type parameter target) in
  (* The test of two fields: the given test at the live parameter, the
     class's test at a fixed type with an instance needing no context, the
     test itself at a recursive field, and the container's recorded test at
     a nested one, through the images of its map ([readable] false), as
     structural recursion requires, or as written. *)
  let tested = Syntax.make_function_type (other.ty, result) in
  let test ~readable self kind left right = match kind with
    | Datatype.Field ty when type_equal ty parameter -> applied r [ left; right ]
    | Datatype.Field ty when not (List.exists (type_equal parameter) (type_variables ty)) ->
        (match field_test ty with
         | Some field -> applied field [ left; right ]
         | None -> raise Not_derivable)
    | Datatype.Field _ -> raise Not_derivable
    | Datatype.Rec -> applied self [ r; left; right ]
    | Datatype.Nested (nesting : Datatype_registry.nesting) ->
        let operation = nested_test nesting in
        let at element =
          let source = substitute_types [ element, to_type_variable nesting.hole ] nesting.body in
          let stored = substitute_types [ other.ty, to_type_variable nesting.hole ] nesting.body in
          Syntax.at_type operation.constant (arrows [ test_type element other.ty; source; stored ] result) in
        if readable then applied (at datatype.ty) [ applied self [ r ]; left; right ]
        else
          let g = variable "g" tested and b = variable "b" other.ty in
          let t = variable "t" datatype.ty and u = variable "u" other.ty in
          let map = instantiate [ datatype.ty, to_type_variable nesting.hole; tested, to_type_variable nesting.target ]
              nesting.map in
          applied (at tested) [
            Syntax.make_abstractions ([ g; b ], make_application (g, b));
            applied map [ Syntax.make_abstractions ([ t; u ], applied self [ r; t; u ]); left ];
            right ] in
  let conjoin tests = match List.rev tests with
    | [] -> vocabulary.truth
    | last :: earlier ->
        List.fold_left (fun rest test -> applied vocabulary.conjunction [ test; rest ]) last earlier in
  let fields (constructor : Datatype.constructor) ty prefix =
    List.mapi (fun index kind -> kind, variable (prefix ^ string_of_int (index + 1)) (Datatype.argument_type ty kind))
      constructor.arguments in
  let case = Syntax.at_type datatype.eliminator.combinator
      (arrows (List.map (fun (constructor : Datatype.constructor) ->
           arrows (List.map (fun (_, v) -> type_of v) (fields constructor other.ty "z")) result) other.constructors)
         (Syntax.make_function_type (other.ty, result))) in
  let y = variable "y" other.ty in
  let clause ~readable self (constructor : Datatype.constructor) (counterpart : Datatype.constructor) =
    let xs = fields constructor datatype.ty "x" and ys = fields counterpart other.ty "y" in
    let pairs = List.map2 (fun (kind, x) (_, y) -> kind, x, y) xs ys in
    let recursive (kind, _, _) = match kind with Datatype.Rec | Datatype.Nested _ -> true | Datatype.Field _ -> false in
    let ordered = List.filter (fun pair -> not (recursive pair)) pairs @ List.filter recursive pairs in
    let matching = Syntax.make_abstractions (List.map snd ys,
        conjoin (List.map (fun (kind, x, y) -> test ~readable self kind x y) ordered)) in
    let branches = List.map (fun (another : Datatype.constructor) ->
        if alpha_equal another.constant counterpart.constant then matching
        else Syntax.make_abstractions (List.map snd (fields another other.ty "z"), vocabulary.falsity)) other.constructors in
    { Definition_spec.quantified = [];
      arguments = [ Definition_spec.Variable (Syntax.destruct_variable r);
                    Constructor (constructor.constant, List.map (fun (_, x) -> Definition_spec.Variable (Syntax.destruct_variable x)) xs);
                    Variable (Syntax.destruct_variable y) ];
      body = applied case (branches @ [ y ]) } in
  let spec_of ~readable self = { Definition_spec.name = constant_name; signature = signature_of_test; context = [];
                                 clauses = List.map2 (clause ~readable self) datatype.constructors other.constructors } in
  let self = variable (Ident.to_string constant_name) signature_of_test in
  let nestings = nestings datatype in
  (* A field without a test is found as the specification is built, before
     anything is declared. *)
  let defined = Definition.define_function environment (spec_of ~readable:false self) in
  let constant = make_constant_at_type (Environment.signature environment) (Ident.to_string constant_name, signature_of_test) in
  let nested_laws = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
      (nested_test nesting).laws @ [ nesting.identity; nesting.composition; nesting.every_member ]) nestings in
  let base = vocabulary.law :: [ vocabulary.truth_rule; vocabulary.falsity_rule; vocabulary.conjunction_rule ]
             @ datatype.eliminator.equations @ datatype.injective @ Datatype.distinct datatype in
  let prove statement tactic = Tactics.prove ~bound statement tactic in
  (* The equations as written, proved from those defined through the
     containers' maps by the laws of their tests. *)
  let equations =
    if nestings = [] then defined.equations
    else
      let ss = Simp.addsimps Simp.basic_ss (Logic.conjuncts defined.equations @ nested_laws @ base) in
      Logic.list_conj (List.map (fun (clause : Definition_spec.clause) ->
          let variables = List.map (fun (name, ty) -> variable name ty)
              (List.concat_map Definition_spec.pattern_variables clause.arguments) in
          let statement = Syntax.make_iterated_forall (variables, Syntax.make_equation (
              applied constant (List.map Definition_spec.pattern_term clause.arguments), clause.body)) in
          prove statement Tactics.(repeat gen_tac >> Simp.simp_tactic ss []))
          (spec_of ~readable:true constant).clauses) in
  let mentions operation fact = Container_interface_registry.mentions operation fact in
  let map_equations = List.filter (mentions spec.mapping) container.equations in
  let member_equations = List.filter (mentions spec.member) container.equations in
  let every_equations = List.filter (mentions spec.every) container.equations in
  (* A case of an induction on the first argument, its hypotheses assumed,
     split on the constructor of the second. *)
  let cases (second : Datatype.t) (goal : Tactics.goal) =
    match List.find_opt (fun v -> type_equal (type_of v) second.ty) (List.rev (free_variables goal.w)) with
    | Some value -> Tactics.strip_assume_tac (Logic.specialise value second.cases) goal
    | None -> Tactics.all_tac goal in
  let induction (inducted : Datatype.t) (second : Datatype.t) =
    Tactics.(Datatype.induction_tactic inducted >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac)
             >> cases second >> assum_list (fun assumptions ->
                 rewrite_tac (List.filter (fun fact -> Syntax.is_equation (conclusion fact)
                                                       && is_variable (Syntax.left_side (conclusion fact))) assumptions))) in
  let at_test source = Syntax.at_type constant
      (arrows [ test_type source target; substitute_types [ source, to_type_variable parameter ] datatype.ty; other.ty ] result) in
  (* [⊢ ∀xs r f ys. equal_by r (map f xs) ys = equal_by (λx y. r (f x) y) xs ys]:
     the test of an image is the test of the images. *)
  let map_law =
    let avoid = type_variables datatype.ty @ type_variables other.ty @ type_variables result in
    let source = fst (List.hd (Syntax.rename_type_variables_apart ~avoid [ make_type_variable "γ" ])) in
    let source_datatype = Datatype.instantiate [ source, to_type_variable parameter ] datatype in
    let f = variable "f" (Syntax.make_function_type (source, parameter)) in
    let xs = variable "xs" source_datatype.ty and ys = variable "ys" other.ty in
    let x = variable "x" source and y' = variable "y" target in
    let map = Syntax.at_type spec.mapping (arrows [ type_of f; source_datatype.ty ] datatype.ty) in
    let statement = Syntax.make_iterated_forall ([ xs; r; f; ys ], Syntax.make_equation (
        applied (at_test parameter) [ r; applied map [ f; xs ]; ys ],
        applied (at_test source) [ Syntax.make_abstractions ([ x; y' ], applied r [ make_application (f, x); y' ]); xs; ys ])) in
    let ss = Simp.addcongs (Simp.addsimps Simp.basic_ss (Logic.conjuncts defined.equations @ map_equations @ base
        @ List.concat_map (fun (nesting : Datatype_registry.nesting) -> [ nesting.composition; nesting.every_member ]) nestings))
        (List.map (fun (nesting : Datatype_registry.nesting) -> nesting.congruence) nestings) in
    prove statement Tactics.(induction source_datatype other >> Reasoner.auto ~ss [] >> Reasoner.force ~ss []) in
  (* [⊢ ∀xs r ys. (∀x. member x xs ⇒ ∀y. reflection (r x y) = (x = y)) ⇒
     reflection (equal_by r xs ys) = (xs = ys)]: a test reflecting the
     equality of the members of [xs] gives one reflecting the equality of
     [xs]. It is proved with the premise stated by the universal
     predicate, which holds of the values a nested argument stores as its
     induction hypothesis does, and read through membership after. *)
  let reflects_law =
    let r = variable "r" (test_type parameter parameter) in
    let xs = variable "xs" datatype.ty and ys = variable "ys" datatype.ty in
    let x = variable "x" parameter and y' = variable "y" parameter in
    let at = Syntax.at_type constant (arrows [ type_of r; datatype.ty; datatype.ty ] result) in
    let member = Syntax.at_type spec.member (arrows [ parameter; datatype.ty ] prop_type) in
    let every = Syntax.at_type spec.every (arrows [ Syntax.make_function_type (parameter, prop_type); datatype.ty ] prop_type) in
    let reflected = make_abstraction (x, Syntax.make_forall (y', Syntax.make_equation (
        applied vocabulary.reflection [ applied r [ x; y' ] ], Syntax.make_equation (x, y')))) in
    let reflects = Syntax.make_equation (applied vocabulary.reflection [ applied at [ r; xs; ys ] ], Syntax.make_equation (xs, ys)) in
    let stored = applied every [ reflected; xs ] in
    let ss = Simp.addsimps Simp.basic_ss (Logic.conjuncts equations @ every_equations @ nested_laws @ base) in
    let by_every = prove (Syntax.make_iterated_forall ([ xs; r; ys ], Syntax.make_implication (stored, reflects)))
        Tactics.(induction datatype datatype >> Reasoner.auto ~ss [] >> Reasoner.force ~ss []) in
    (* The universal predicate holds of the members. *)
    let predicate = variable "P" (Syntax.make_function_type (parameter, prop_type)) in
    let held = Syntax.make_iterated_forall ([ xs; predicate ], Syntax.make_equation (applied every [ predicate; xs ],
        Syntax.make_forall (x, Syntax.make_implication (applied member [ x; xs ], make_application (predicate, x))))) in
    let ss = Simp.addsimps Simp.basic_ss (every_equations @ member_equations @ List.map (fun (nesting : Datatype_registry.nesting) ->
        nesting.every_member) nestings) in
    let every_member = prove held Tactics.(Datatype.induction_tactic datatype >> repeat conj_tac
        >> repeat (gen_tac <|> disch_then strip_assume_tac) >> Reasoner.auto ~ss [] >> Reasoner.force ~ss []) in
    let premise = Syntax.make_forall (x, Syntax.make_implication (applied member [ x; xs ], make_application (reflected, x))) in
    let premise = Syntax.right_side (conclusion (Conversion.beta_normalise_conversion premise)) in
    let reading = Conversion_proof.by_normal (Syntax.make_equation (stored, premise)) (Logic.specialise_list [ xs; reflected ] every_member) in
    let proof = Logic.modus_ponens (Logic.specialise_list [ xs; r; ys ] by_every)
        (equality_modus_ponens (Conversion.sym reading) (Conversion.assumption premise)) in
    Logic.generalise_list [ xs; r; ys ] (Logic.discharge premise proof) in
  { constant; laws = [ map_law; reflects_law ];
    facts = [ Generated_name.member "simps" constant_name, Logic.conjuncts equations, [ Attribute.Simp ];
              Generated_name.member "equal_by_map" name, [ map_law ], [];
              Generated_name.member "equal_by_reflects" name, [ reflects_law ], [] ] }

let derive environment ~bound ~name datatype vocabulary ~field_test container =
  try Some (derive environment ~bound ~name datatype vocabulary ~field_test container) with Not_derivable -> None
