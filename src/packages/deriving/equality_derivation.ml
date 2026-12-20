[@@@warning "+4"]

open Kernel

let name = Literal_equality.handler

let roles : Derivation_handler.role list = [
  {role = "truth"; description = "the value of the test on equal arguments"};
  {role = "falsity"; description = "the value of the test on distinct arguments"};
  {role = "conjunction"; description = "the conjunction of two test values"};
  {role = "reflection"; description = "the proposition a test value reflects"};
]

let fail message = Refusal.refuse (name ^ ": " ^ message)

(* The class's method, its result type and its law, checked by shape. *)
let shape ~type_class =
  let class_ : Type_class.t = match type_class with
    | Some class_ -> class_
    | None -> fail "the derivation declares instances of a class: name the class after derivation" in
  let class_name = Ident.basename class_.name in
  let operation = match class_.superclasses, class_.methods, class_.laws with
    | [], [ operation ], [ _ ] -> operation
    | _ -> fail ("class " ^ class_name ^ " must have one method, one law and no superclasses") in
  let result = try
      let argument, rest = Syntax.destruct_function_type operation.ty in
      let argument', result = Syntax.destruct_function_type rest in
      if not (Kernel.type_equal argument class_.parameter && Kernel.type_equal argument' class_.parameter) then raise Exit;
      result
    with Exit | Failure _ | Kernel.Refused _ | Refusal.Refused _ ->
      fail ("the method of " ^ class_name ^ " must take two arguments of the class's parameter") in
  class_, operation, result

module Vocabulary = Literal_equality.Vocabulary

type vocabulary = Vocabulary.t

let encode = Vocabulary.encode
let decode = Vocabulary.decode

let accept environment ~scope ~type_class ~terms ~facts =
  let class_, (operation : Type_class.operation), result = shape ~type_class in
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let term role = match List.assoc_opt role terms with
    | Some term -> term
    | None -> fail ("no term is bound to " ^ role) in
  let typed role ty =
    let value = term role in
    if not (Kernel.type_equal (Kernel.type_of value) ty) then
      fail (Printf.sprintf "%s must have type %s, not %s" role (show_type ty) (show_type (Kernel.type_of value)));
    value in
  let truth = typed "truth" result and falsity = typed "falsity" result in
  let conjunction = typed "conjunction" (Syntax.make_function_type (result, Syntax.make_function_type (result, result))) in
  let reflection = typed "reflection" (Syntax.make_function_type (result, Kernel.prop_type)) in
  let reflect value = Syntax.make_applications (reflection, [ value ]) in
  let a = make_variable ("a", result) and b = make_variable ("b", result) in
  let rule ~left ~right =
    match Derivation_handler.rule facts ~left ~right with
    | Some rule -> Logic.generalise_all rule
    | None -> fail (Printf.sprintf "no fact given rewrites %s to %s" (show left) (show right)) in
  let truth_rule = rule ~left:(reflect truth) ~right:Syntax.truth_term in
  let falsity_rule = rule ~left:(reflect falsity) ~right:Syntax.falsity_term in
  let conjunction_rule = rule ~left:(reflect (Syntax.make_applications (conjunction, [ a; b ])))
      ~right:(Syntax.make_conjunction (reflect a, reflect b)) in
  let law = Logic.generalise_all (snd (Internal_error.head class_.laws)) in
  let reflects = match Syntax.strip_forall (conclusion law) with
    | ([ _; _; _ ] as variables), body when Syntax.is_equation body ->
        (* Only this reflection law is the expected one. *)
        (match[@warning "-4"] Syntax.destruct_equation body with
         | (Application (reflected, test, _), equation) when Kernel.alpha_equal reflected reflection
                                                         && Syntax.is_equation equation ->
             let applied, arguments = Syntax.strip_applications test in
             let x, y = Syntax.destruct_equation equation in
             Kernel.alpha_equal applied operation.constant
             && (match arguments with
                 | [ dictionary; x'; y' ] ->
                     Kernel.alpha_equal x' x && Kernel.alpha_equal y' y
                     && List.for_all (fun v -> Syntax.term_member v variables) [ dictionary; x; y ]
                 | _ -> false)
         | _ -> false)
    | _ -> false in
  if not reflects then
    fail (Printf.sprintf "the law of %s must state %s (%s x y) = (x = y)"
            (Ident.basename class_.name) (show reflection) (Ident.basename operation.name));
  { Vocabulary.method_ = operation.constant; truth; falsity; conjunction; reflection; law; truth_rule; falsity_rule;
    conjunction_rule }

(* [⊢ T.index C = Suc (… Zero)] for the constructor at a position of an
   enumeration's [constructors], from the numeral of its index and the laws
   computing it, which its distinctness basis holds; none when the registry
   has no basis for them. *)
let successor_index datatypes constructors =
  match constructors with
  | [] -> None
  | first :: _ ->
      Option.bind (Datatype_registry.declared_at datatypes (Kernel.type_of first)) (fun datatype ->
          match Datatype_registry.distinctness datatype with
          | Stated _ -> None
          | Derived basis ->
              let laws = Constructor_distinctness.computing basis.laws and values = Array.of_list basis.values in
              Some (fun position ->
                  let value = values.(position) in
                  Kernel.transitivity value
                    (Constructor_distinctness.successor_form ~laws (Syntax.right_side (conclusion value)))))

(* The evaluation of a derived equality test between the constructors at
   two positions of an enumeration's [constructors], by [simplifier], from
   the test's equations [stated] at its first argument, and the procedure
   evaluating the comparison a term needs. The indices are stated as
   numerals, which the test of the index type compares only in successor
   form, so the two compared are first rewritten to that form
   ({!successor_index}). A theory image computes the procedure again from
   the same three. *)
let comparison datatypes simplifier constructors stated =
  let successor = successor_index datatypes constructors in
  let constructors = Array.of_list constructors in
  let evaluate first second =
    let comparison = Logic.specialise constructors.(second) (Logic.specialise constructors.(first) stated) in
    let compared = Syntax.right_side (conclusion comparison) in
    match match successor with
      | Some successor -> Rewrite.pure_rewrite_conversion [ successor first; successor second ] compared
      | None -> Kernel.reflexivity compared with
    | exception Refusal.Refused _ -> None
    | in_successors ->
        match Simp.simp_conversion simplifier (Syntax.right_side (conclusion in_successors)) with
        | reduced ->
            let evaluated = Kernel.transitivity comparison (Kernel.transitivity in_successors reduced) in
            if Syntax.is_constant (Syntax.right_side (conclusion evaluated)) then Some evaluated else None
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
  let positions = Hashtbl.create (Array.length constructors) in
  Array.iteri (fun index constructor -> Hashtbl.replace positions (fst (Syntax.destruct_constant constructor)) index) constructors;
  let position term = if Syntax.is_constant term then Hashtbl.find_opt positions (fst (Syntax.destruct_constant term)) else None in
  let procedure (_ : Simp.simpset) term =
    match List.rev (snd (Syntax.strip_applications term)) with
    | right :: left :: _ ->
        (match position left, position right with
         | Some first, Some second ->
             (match evaluate first second with
              | Some evaluated when Kernel.alpha_equal (Syntax.left_side (conclusion evaluated)) term -> evaluated
              | Some _ | None -> raise Simp.Not_applicable)
         | _ -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable in
  evaluate, procedure

let comparison_procedure environment ~constructors ~equations =
  let snapshot = Environment.snapshot environment in
  snd (comparison snapshot.syntax.datatypes snapshot.simplifier constructors equations)

let derive (vocabulary : Vocabulary.t) (context : Derivation_handler.context) : Derivation_handler.product =
  let checked = vocabulary in
  let class_, operation, result = shape ~type_class:context.type_class in
  if Option.is_some context.adopted then
    fail ("an instance of " ^ Ident.basename class_.name ^ " is derived, not adopted; declare an existing one as an instance");
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let signature = Environment.signature environment in
  let datatype = context.datatype in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refuse message =
    Refusal.refuse (Printf.sprintf "deriving %s for %s: %s" (Ident.basename class_.name) (show_type datatype.ty) message) in
  let {Vocabulary.truth; falsity; conjunction; reflection; law; truth_rule; falsity_rule; conjunction_rule; _} = vocabulary in
  let vocabulary = [ truth_rule; falsity_rule; conjunction_rule ] in
  let head = fst (Syntax.destruct_type datatype.ty) in
  (match Type_class.declared_instance environment ~type_class:class_.name ~head with
   | Some existing -> refuse ("the instance " ^ Ident.to_string existing ^ " is already declared")
   | None -> ());
  let parameter = Kernel.to_type_variable class_.parameter in
  let class_type ty = Kernel.substitute_types [ (ty, parameter) ] class_.ty in
  let method_at ty = Kernel.instantiate [ (ty, parameter) ] operation.constant in
  let constraints = match Derivation_constraints.infer syntax ~scope:context.scope ~type_class:class_.name datatype with
    | Ok constraints -> constraints
    | Error message -> refuse message in
  let dictionaries = List.map (fun (type_class, variable) ->
      make_variable (Instance_spec.dictionary_name ~type_class (Syntax.destruct_type_variable variable),
                     Kernel.make_type signature (Ident.to_string type_class, [ variable ]))) constraints in
  let scope = List.map Syntax.destruct_variable dictionaries in
  let dictionary ty = match Dictionary.resolve syntax ~scope (class_type ty) with
    | Ok dictionary -> dictionary
    | Error message -> refuse message in
  (* The grade of the instance is the grade its field instances record. *)
  let check_grade dictionaries =
    match List.filter (fun dictionary -> not (World.leq (Kernel.term_support dictionary) context.bound)) dictionaries with
    | [] -> ()
    | beyond ->
        refuse (Printf.sprintf "%s %s beyond the bound %s; derive it at a stronger grade"
                  (String.concat ", " (List.map (fun dictionary ->
                       Printer.string_of_term_in (Printer.options syntax) context.scope dictionary
                       ^ " (" ^ World_name.name (Kernel.term_support dictionary) ^ ")") beyond))
                  (if List.length beyond = 1 then "is" else "are")
                  (World_name.name context.bound)) in
  let instance_name = Instance_spec.default_name context.scope ~type_class:class_.name ~head:datatype.ty
      ~context:(List.map fst constraints) in
  let member name suffix = Ident.make (Ident.components name @ [ suffix ]) in
  let test_name = member instance_name (Ident.basename operation.name) in
  let signature_of_test = List.fold_right (fun dictionary ty -> Syntax.make_function_type (Kernel.type_of dictionary, ty))
      dictionaries (Syntax.make_function_type (datatype.ty, Syntax.make_function_type (datatype.ty, result))) in
  let variable name ty = make_variable (name, ty) in
  let x = variable "x" datatype.ty and y = variable "y" datatype.ty in
  let rewrites, definition, field_dictionaries, published =
    match Datatype_registry.as_enumeration datatype with
    | Some enumeration ->
        let index_type = snd (Syntax.destruct_function_type (Kernel.type_of enumeration.index)) in
        let index_dictionary = match Dictionary.resolve syntax ~scope:[] (class_type index_type) with
          | Ok dictionary -> dictionary
          | Error _ ->
              refuse ("an enumeration is compared by its index: import the "
                      ^ Ident.basename class_.name ^ " instance at " ^ show_type index_type) in
        let index value = Syntax.make_applications (enumeration.index, [ value ]) in
        let body = Syntax.make_applications (method_at index_type, [ index_dictionary; index x; index y ]) in
        let spec = { Definition_spec.name = test_name; signature = signature_of_test; context = [];
                     clauses = [ { quantified = []; arguments = [ Variable ("x", datatype.ty); Variable ("y", datatype.ty) ]; body } ] } in
        let equations = Definition.define environment ~simp:false spec in
        [ equations; law; enumeration.index_injective ], equations, [ index_dictionary ], member test_name "def"
    | None ->
        let eliminator = datatype.eliminator in
        let self = variable (Ident.to_string test_name) signature_of_test in
        let fields (constructor : Datatype.constructor) prefix =
          List.mapi (fun index argument ->
              let ty = Datatype.argument_type datatype.ty argument in
              argument, variable (prefix ^ string_of_int (index + 1)) ty) constructor.arguments in
        let branch_type (constructor : Datatype.constructor) =
          List.fold_right (fun (_, v) ty -> Syntax.make_function_type (Kernel.type_of v, ty)) (fields constructor "z") result in
        let case = Syntax.at_type eliminator.combinator
            (List.fold_right (fun constructor ty -> Syntax.make_function_type (branch_type constructor, ty))
               datatype.constructors (Syntax.make_function_type (datatype.ty, result))) in
        let equal_by (nesting : Datatype_registry.nesting) = match nesting.equal_by with
          | Some operation -> operation
          | None ->
              refuse ("the container of " ^ show_type (Datatype.argument_type datatype.ty (Datatype.Nested nesting))
                      ^ " records no test of its elements; adopt one with equal_by = … where its interface is registered") in
        let used = ref [] in
        let tested = Syntax.make_function_type (datatype.ty, result) in
        (* A field storing the datatype in a container is compared through
           the container's recorded test: by the tests of the images of the
           container's map, [equal_by (λg b. g b) (map (λt u. test d t u) x)
           y], whose calls are complete as structural recursion requires,
           and as written,
           [equal_by (test d) x y]. *)
        let test ~readable self argument left right = match argument with
          | Datatype.Rec -> Syntax.make_applications (self, dictionaries @ [ left; right ])
          | Datatype.Nested (nesting : Datatype_registry.nesting) ->
              let operation = equal_by nesting in
              let recursive = Syntax.make_applications (self, dictionaries) in
              let at element =
                let source = substitute_types [ element, to_type_variable nesting.hole ] nesting.body in
                let target = substitute_types [ datatype.ty, to_type_variable nesting.hole ] nesting.body in
                Syntax.at_type operation.constant
                  (List.fold_right (fun domain ty -> Syntax.make_function_type (domain, ty))
                     [ List.fold_right (fun domain ty -> Syntax.make_function_type (domain, ty))
                         [ element; datatype.ty ] result; source; target ] result) in
              if readable then Syntax.make_applications (at datatype.ty, [ recursive; left; right ])
              else
                let g = make_variable ("g", tested) and b = make_variable ("b", datatype.ty) in
                let t = make_variable ("t", datatype.ty) and u = make_variable ("u", datatype.ty) in
                let map = Kernel.instantiate [ datatype.ty, to_type_variable nesting.hole;
                                               tested, to_type_variable nesting.target ] nesting.map in
                Syntax.make_applications (at tested, [
                    Syntax.make_abstractions ([ g; b ], make_application (g, b));
                    Syntax.make_applications (map, [
                        Syntax.make_abstractions ([ t; u ], Syntax.make_applications (recursive, [ t; u ])); left ]);
                    right ])
          | Datatype.Field ty ->
              let dictionary = dictionary ty in
              used := dictionary :: !used;
              Syntax.make_applications (method_at ty, [ dictionary; left; right ]) in
        let conjoin tests = match List.rev tests with
          | [] -> truth
          | last :: earlier ->
              List.fold_left (fun rest test -> Syntax.make_applications (conjunction, [ test; rest ])) last earlier in
        let clause ~readable self (constructor : Datatype.constructor) =
          let test = test ~readable self in
          let xs = fields constructor "x" and ys = fields constructor "y" in
          let pairs = List.map2 (fun (argument, x) (_, y) -> argument, x, y) xs ys in
          let recursive (argument, _, _) = match argument with
            | Datatype.Rec | Datatype.Nested _ -> true | Datatype.Field _ -> false in
          let ordered = List.filter (fun pair -> not (recursive pair)) pairs @ List.filter recursive pairs in
          let matching = Syntax.make_abstractions (List.map snd ys,
                                                   conjoin (List.map (fun (argument, x, y) -> test argument x y) ordered)) in
          let branches = List.map (fun (other : Datatype.constructor) ->
              if Kernel.alpha_equal other.constant constructor.constant then matching
              else Syntax.make_abstractions (List.map snd (fields other "z"), falsity)) datatype.constructors in
          { Definition_spec.quantified = [];
            arguments = List.map (fun dictionary -> Definition_spec.Variable (Syntax.destruct_variable dictionary)) dictionaries
                        @ [ Constructor (constructor.constant, List.map (fun (_, x) -> Definition_spec.Variable (Syntax.destruct_variable x)) xs);
                            Variable ("y", datatype.ty) ];
            body = Syntax.make_applications (case, branches @ [ y ]) } in
        let spec ~readable self = { Definition_spec.name = test_name; signature = signature_of_test;
                                    context = List.map fst constraints;
                                    clauses = List.map (clause ~readable self) datatype.constructors } in
        let defined = Definition.define_function environment (spec ~readable:false self) in
        let nestings = List.concat_map (fun (constructor : Datatype.constructor) ->
            List.filter_map (function Datatype.Nested nesting -> Some nesting | Datatype.Rec | Datatype.Field _ -> None)
              constructor.arguments) datatype.constructors in
        let laws = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
            (equal_by nesting).laws @ [ nesting.identity; nesting.composition; nesting.every_member ]) nestings in
        let base = law :: vocabulary @ eliminator.equations @ datatype.injective @ Datatype.distinct datatype in
        (* The equations as written, proved from those defined through the
           containers' maps by the laws of their tests. *)
        let equations =
          if nestings = [] then defined.equations
          else
            let constant = Kernel.make_constant_at_type (Environment.signature environment)
                (Ident.to_string test_name, signature_of_test) in
            let ss = Simp.addsimps Simp.basic_ss (Logic.conjuncts defined.equations @ laws @ base) in
            Logic.list_conj (List.map (fun (clause : Definition_spec.clause) ->
                let variables = List.map (fun (name, ty) -> make_variable (name, ty))
                    (List.concat_map Definition_spec.pattern_variables clause.arguments) in
                let statement = Syntax.make_iterated_forall (variables, Syntax.make_equation (
                    Syntax.make_applications (constant, List.map Definition_spec.pattern_term clause.arguments),
                    clause.body)) in
                try Tactics.prove ~bound:context.bound statement Tactics.(repeat gen_tac >> Simp.simp_tactic ss [])
                with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the equations could not be stated through the containers' tests: " ^ message))
                (spec ~readable:true constant).clauses) in
        equations :: base @ laws, equations, !used, member test_name "simps" in
  check_grade field_dictionaries;
  let test = Syntax.make_applications (Kernel.make_constant_at_type (Environment.signature environment)
                                         (Ident.to_string test_name, signature_of_test),
                                       dictionaries) in
  let spec = { Instance_spec.name = instance_name; type_class = class_.name; head = datatype.ty;
               context = dictionaries; superclasses = []; methods = [ { name = operation.name; value = test } ] } in
  let reflected = Syntax.make_iterated_forall ([ x; y ], Syntax.make_equation (
      Syntax.make_applications (reflection, [ Syntax.make_applications (test, [ x; y ]) ]),
      Syntax.make_equation (x, y))) in
  let open Tactics in
  let tactic = match Datatype_registry.as_enumeration datatype with
    | Some _ -> rewrite_tac rewrites
    | None ->
        (* Strip a case of the induction on the first argument down to the
           quantifier over the second, assuming its hypotheses. *)
        let rec to_second goal =
          if Syntax.is_implication goal.w then (disch_then strip_assume_tac >> to_second) goal
          else if Syntax.is_forall goal.w && (let _, body = Syntax.destruct_forall goal.w in
                                              Syntax.is_forall body || Syntax.is_implication body)
          then (gen_tac >> to_second) goal
          else all_tac goal in
        let constructor_case = repeat gen_tac >> try_ (disch_then (fun _ -> all_tac)) in
        (* The hypothesis of a nested argument holds of its stored values
           through the container's universal predicate; the test's
           reflection law under the hypothesis closes the case. *)
        let nested = List.exists (fun (constructor : Datatype.constructor) ->
            List.exists (function Datatype.Nested _ -> true | Datatype.Rec | Datatype.Field _ -> false)
              constructor.arguments) datatype.constructors in
        let finish =
          if nested then
            let ss = Simp.addsimps Simp.basic_ss rewrites in
            Reasoner.auto ~ss [] >> Reasoner.force ~ss []
          else all_tac in
        Datatype.induction_tactic datatype >> repeat conj_tac >> to_second
        >> Datatype.induction_tactic datatype >> repeat conj_tac >> constructor_case
        >> asm_rewrite_tac rewrites >> finish in
  let reflected = try prove ~bound:context.bound reflected tactic
    with Failure message | Kernel.Refused message | Refusal.Refused message -> refuse ("the law could not be proved: " ^ message) in
  let obligation = Type_class.obligation class_ spec in
  let proof = if Kernel.alpha_equal (conclusion reflected) obligation then reflected
    else prove ~bound:context.bound obligation (rewrite_tac [ reflected ]) in
  let instance = context.define_instance class_ spec proof in
  (* The equations again with the method at the instance in place of the
     local test, as a reader writes them. *)
  let folded = List.map (fun unfolding ->
      let variables, unfolding = Logic.specialise_all_variables [] unfolding in
      Logic.generalise_list variables (Conversion.sym unfolding)) instance.unfoldings in
  let stated = Rewrite.pure_rewrite_rule folded definition in
  let simps_name = member instance_name "simps" in
  let simps, definition_attributes = match Datatype_registry.as_enumeration datatype with
    | Some _ ->
        let at (constructor : Datatype.constructor) = Logic.specialise constructor.constant stated in
        (* A comparison of two constructors is evaluated by the simplifier
           of the deriving theory, which sees the test of the index type, so
           that it simplifies wherever the enumeration's equality does
           without the importer seeing that test. There are quadratically
           many comparisons, so none is evaluated when the type is declared:
           the procedure [simps] evaluates the one a term needs when it
           arises, and a proof cites it by that name, as it cites an
           enumeration's [T.distinct]. The local test's definition reaches
           the indices, which are numerals the test of the index type
           compares only once computed, so a procedure [test.simps]
           evaluates a comparison through the local test likewise, in place
           of the definition as a rule. When the deriving theory cannot
           evaluate a comparison, the equations through the indices are
           published instead. *)
        let constructors = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) datatype.constructors in
        let snapshot = Environment.snapshot environment in
        let evaluate, procedure = comparison snapshot.syntax.datatypes snapshot.simplifier constructors stated in
        let probe = match constructors with [] -> None | _ :: _ -> evaluate 0 0 in
        begin match probe with
        | None -> List.map at datatype.constructors, [ Attribute.Simp ]
        | Some probe ->
            let method_head = fst (Syntax.strip_applications (Syntax.left_side (conclusion probe))) in
            Environment.add_proc ~citation:Citable ~procedure:(Enumeration_equality {constructors; equations = stated})
              environment (Ident.to_string simps_name) (Some (fst (Syntax.destruct_constant method_head))) procedure;
            let _, through_test = comparison snapshot.syntax.datatypes snapshot.simplifier constructors definition in
            Environment.add_proc ~citation:Citable ~procedure:(Enumeration_equality {constructors; equations = definition})
              environment (Ident.to_string (member test_name "simps")) (Some (Ident.to_string test_name)) through_test;
            [], []
        end
    | None -> Logic.conjuncts stated, [ Attribute.Simp ] in
  (* A datatype registered as a container records its test of two values
     through a test of their elements, by which a datatype stored in it
     derives its equality, unless the request adopts one. *)
  let container_test = match context.container with
    | Some container when Option.is_none container.spec.equal_by ->
        let field_test ty = match Dictionary.resolve syntax ~scope:[] (class_type ty) with
          | Ok dictionary -> Some (Syntax.make_applications (method_at ty, [ dictionary ]))
          | Error _ -> None in
        (match Equal_by_derivation.derive environment ~bound:context.bound ~name:context.name datatype checked
                 ~field_test container with
         | Some derived -> container.offer Container_interface_registry.Equal_by derived.constant derived.laws; derived.facts
         | None -> []
         | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> refuse ("the test of its container could not be derived: " ^ message))
    | Some _ | None -> [] in
  { instances = [ class_, instance ]; operations = []; laws = [];
    (* The test's own equations simplify as well as those of the method,
       or for an enumeration its procedure [test.simps] does: a term that
       has had the class unfolded, as compiled code and its evaluation
       leave it, computes on closed values like one that has not. *)
    facts = [ published, [ definition ], definition_attributes ]
            @ (if simps = [] then [] else [ simps_name, simps, [ Attribute.Simp ] ]) @ container_test }
