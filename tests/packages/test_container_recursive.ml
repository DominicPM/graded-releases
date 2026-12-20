(* Structural recursive datatype containers without inhabitance assumptions. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Recursive = Container_recursive_datatype.Make (Package) (Unit_representation)
module Tuple = (val bootstrap.tuple)
module Observations = Container_layer.Make (Package) (Unit_representation) (Tuple)

let rec public_constants term =
  if Syntax.is_constant term then not (Generated_name.is_internal (fst (Syntax.destruct_constant term)))
  else if Syntax.is_application term then let f,x = Syntax.destruct_application term in public_constants f && public_constants x
  else if Syntax.is_abstraction term then public_constants (snd (Syntax.destruct_abstraction term))
  else true

let check_mapping_equations (prepared : Container_recursive_datatype.prepared) (mapping : Container_map.t) equations =
  let c = prepared.presentation in
  List.iter2 (fun (constructor : Datatype.constructor) theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let f = List.hd variables and arguments = List.tl variables in
    let fields = List.map2 (fun kind argument -> match kind with
      | Datatype.Field ty when type_equal ty c.parameter -> make_application (f,argument)
      | Field _ -> argument
      | Rec -> Syntax.make_applications (mapping.constant,[f;argument])
      | Nested _ -> invalid_arg "a nested argument") constructor.arguments arguments in
    let expected = Syntax.make_equation (
      Syntax.make_applications (mapping.constant,[f;Syntax.make_applications (constructor.constant,arguments)]),
      Syntax.make_applications (instantiate [mapping.target_parameter,to_type_variable c.parameter] constructor.constant,fields)) in
    check (Ident.to_string constructor.name ^ ": the map equation changes live values and preserves every fixed field")
      (not (type_equal c.parameter mapping.target_parameter) && Kernel.alpha_equal body expected))
    prepared.erasure.source.constructors equations

let check_relation_preserves (prepared : Container_recursive_datatype.prepared)
    (relator : Container_recursive_datatype.relator) theorem =
  let variables,body = Syntax.strip_forall (conclusion theorem) in
  let relation,left,right = match variables with [relation;left;right] -> relation,left,right | _ -> assert false in
  check "structural relation preservation states exactly the public-to-semantic lifting implication"
    (Kernel.alpha_equal body (Syntax.make_implication (Syntax.make_applications (relator.constant,[relation;left;right]),
       Container.related prepared.presentation relation left right)))

let () =
  run "recursive list shapes erase live fields structurally" (fun () ->
      let source = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data recursive_list σ = RecursiveNil | RecursiveCons σ (recursive_list σ)")) in
      let parameter = make_type_variable "σ" in
      let shape = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.erase environment ~name:(Ident.of_string "erase_recursive_list") ~parameter source) in
      check "erasure has exactly the recursive source and singleton shape types"
        (type_equal (type_of shape.constant) (Syntax.make_function_type (source.ty,shape.target.ty)));
      check "recursive shape equations are closed constructive" (closed_constructive shape.equations);
      let x = make_variable ("x",parameter) and tail = make_variable ("tail",source.ty) in
      let cons = Logic.specialise_list [x;tail] (Logic.right_conjunct shape.equations) in
      let target_cons = (List.nth shape.target.constructors 1).constant in
      let expected = Syntax.make_applications (target_cons,[Unit_representation.unit_tm;make_application (shape.constant,tail)]) in
      check "a recursive constructor retains its recursively erased continuation"
        (Kernel.alpha_equal (Syntax.right_side (conclusion cons)) expected);
      let positions = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.positions environment ~name:(Ident.of_string "recursive_list_positions") shape) in
      check "recursive positions do not depend on the live parameter"
        (type_variables positions.paths.ty = [] && type_variables positions.slot_type.ty = []);
      check "live fields and recursive components receive separate checked slots"
        (match positions.slots with [[];[Some live;Some recursive]] ->
          not (term_equal live recursive) && List.length positions.slot_type.constructors = 2 | _ -> false);
      check "finite recursive paths retain closed constructive case and induction rules"
        (List.for_all closed_constructive [positions.paths.cases;positions.paths.induct;positions.slot_type.cases]);
      let prepared = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.prepare environment ~name:(Ident.of_string "recursive_list_graphs") ~parameter source) in
      check "recursive content and enabled equations are closed constructive"
        (List.for_all closed_constructive prepared.equations);
      check "recursive graph preparation states both exact certificate obligations"
        (let admissible,representation = Container.obligations prepared.obligations in
         Syntax.is_forall admissible && Syntax.is_forall representation);
      let admissible = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.admissibility prepared) in
      check "recursive list admissibility is the exact closed constructive obligation"
        (closed_constructive admissible && Kernel.alpha_equal (conclusion admissible) (fst (Container.obligations prepared.obligations)));
      let separating = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.separating prepared) in
      check "equal list shapes and graphs determine equal values constructively" (closed_constructive separating);
      let child_graphs = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.child_admissibility prepared) in
      check "recursive list graphs restrict admissibly to exactly their tail"
        (List.map List.length child_graphs = [0;1] && List.for_all closed_constructive (List.concat child_graphs));
      let inclusion = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.realisation_from_inclusion prepared) in
      check "list graph inclusion determines exact realisation constructively" (closed_constructive inclusion);
      let constructors = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.constructor_realisation prepared) in
      check "both list constructors reassemble their exact supplied shape and graph"
        (List.length constructors = 2 && List.for_all closed_constructive constructors);
      let existence = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.constructor_existence prepared) in
      check "list constructor existence only requires realised recursive children"
        (List.length existence = 2 && List.for_all closed_constructive existence);
      let existence = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.existence prepared) in
      check "every admissible recursive list graph has a constructive realisation" (closed_constructive existence);
      let graph_type = Syntax.make_function_type (prepared.presentation.position_type,Syntax.make_function_type (parameter,prop_type)) in
      let ambient_graph = make_variable ("graph",graph_type) in
      let ambient = make_application (make_variable ("ambient",Syntax.make_function_type (graph_type,prop_type)),ambient_graph) in
      let conditional = Container.representation_from_existence prepared.presentation
          ~existence:(Logic.add_assum ambient existence)
          ~separating:(lift (World.classical) (Logic.add_assum ambient separating)) in
      check "generic unique realisation preserves ambient graph hypotheses and joined grades"
        (List.equal term_equal (hypotheses conditional) [ambient] && List.exists (term_equal ambient_graph) (context conditional)
         && World.equal (grade conditional) (World.classical)
         && Kernel.alpha_equal (conclusion conditional) (snd (Container.obligations prepared.obligations)));
      let certified = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.certify (Environment.signature environment) prepared) in
      check "recursive list certification reconstructs both exact closed constructive obligations"
        (closed_constructive certified.admissibility && closed_constructive certified.representation
         && Kernel.alpha_equal (conclusion certified.representation) (snd (Container.obligations prepared.obligations)));
      let mapping = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_map.define environment ~name:(Ident.of_string "recursive_list_map") certified) in
      check "recursive list mapping has a closed constructive graph computation law" (closed_constructive mapping.computation);
      let reused = Container_map.certify (Environment.signature environment) certified
          ~target_parameter:mapping.target_parameter ~constant:mapping.constant ~computation:mapping.computation in
      check "checked map certification reuses an existing operation without redeclaration"
        (term_equal reused.constant mapping.constant && Kernel.alpha_equal (conclusion reused.computation) (conclusion mapping.computation));
      refused_with "an operation name and a different checked fact do not certify a map"
        ("container: the computation law supplied for the map " ^ fst (Syntax.destruct_constant mapping.constant)
         ^ " does not state its computation through the container's graph")
        (fun () -> Container_map.certify (Environment.signature environment) certified
          ~target_parameter:mapping.target_parameter ~constant:mapping.constant
          ~computation:(Container_map.identity_law certified mapping));
      let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        [Container_map.identity_law certified mapping;Container_map.composition_law certified mapping]) in
      check "recursive list maps preserve identity and composition at independent element types"
        (List.for_all closed_constructive laws);
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.mapping_equations prepared ~container:certified ~mapping) in
      check "recursive list mapping computes on both constructors at a distinct target type"
        (List.length equations = 2 && List.for_all closed_constructive equations);
      check_mapping_equations prepared mapping equations;
      let existing = Definition.define environment (Parser.parse_definition (Environment.syntax environment)
          "fun existing_recursive_map : (σ → τ) → recursive_list σ → recursive_list τ where existing_recursive_map f RecursiveNil = RecursiveNil | existing_recursive_map f (RecursiveCons x xs) = RecursiveCons (f x) (existing_recursive_map f xs)") in
      let constant = Kernel.make_constant_at_type (Environment.signature environment)
          ("existing_recursive_map",type_of mapping.constant) in
      let compatibility = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.mapping prepared.erasure.source ~derived:mapping
          ~rules:(Container_recursive_datatype.mapping_equations prepared ~container:certified ~mapping)
          ~constant ~equations:[existing]) in
      check "an independently defined recursive map agrees with the certified map constructively"
        (closed_constructive compatibility);
      let computation = Rewrite.pure_rewrite_rule [compatibility] mapping.computation in
      let supplied = Container_map.certify (Environment.signature environment) certified
          ~target_parameter:mapping.target_parameter ~constant ~computation in
      check "constructor compatibility certifies the existing public recursive map without replacing it"
        (term_equal supplied.constant constant && closed_constructive supplied.computation);
      let relator = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.relator environment ~name:(Ident.of_string "recursive_list_related") prepared) in
      check "recursive list structural relation has checked constructor equations"
        (List.length relator.equations = 2 && List.for_all closed_constructive relator.equations
         && List.for_all (fun theorem -> public_constants (conclusion theorem)) relator.equations);
      let preserves = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.relation_preserves prepared relator) in
      check "public recursive list relations preserve exact container graph semantics" (closed_constructive preserves);
      check_relation_preserves prepared relator preserves;
      ignore (Definition.define environment (Parser.parse_definition (Environment.syntax environment)
          "fun recursive_list_case : γ → (σ → recursive_list σ → γ) → recursive_list σ → γ where recursive_list_case n c RecursiveNil = n | recursive_list_case n c (RecursiveCons x xs) = c x xs"));
      Environment.add_mixfixes environment
        [Mixfix.make ~name:(Ident.of_string "recursive_list_case_analysis") ~pattern:[] ~precedence:Mixfix.atom_precedence
           ~expansion:(Cases ("recursive_list_case",["RecursiveNil";"RecursiveCons"])) ()];
      let existing_relation = Definition.define environment (Parser.parse_definition (Environment.syntax environment)
          "fun existing_recursive_related : (σ → σ → prop) → recursive_list σ → recursive_list σ → prop where existing_recursive_related R RecursiveNil ys = (ys = RecursiveNil) | existing_recursive_related R (RecursiveCons x xs) RecursiveNil = ⊥ | existing_recursive_related R (RecursiveCons x xs) (RecursiveCons y ys) = R x y ∧ existing_recursive_related R xs ys") in
      let public_relation = Kernel.make_constant_at_type (Environment.signature environment)
          ("existing_recursive_related",type_of relator.constant) in
      let compatibility = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.relator prepared.erasure.source ~derived:relator.constant ~rules:relator.equations
          ~constant:public_relation
          ~equations:[existing_relation]) in
      check "an independent public recursive relation agrees with the certified structural lift"
        (closed_constructive compatibility);
      let public_preserves = Rewrite.pure_rewrite_rule [compatibility] preserves in
      let public_layer = Container_layer.from_interface (Environment.signature environment) ~datatype:source
          ~container:certified ~mapping:supplied ~lifting:public_relation ~preserves:public_preserves
          ~map_equations:[existing] ~related_equations:[existing_relation] in
      check "checked observation assembly reuses both independent public operations"
        (term_equal public_layer.mapping.constant supplied.constant && term_equal public_layer.lifting public_relation);
      let layer = Container_layer.from_interface (Environment.signature environment) ~datatype:source ~container:certified ~mapping
          ~lifting:relator.constant ~preserves ~map_equations:equations ~related_equations:relator.equations in
      check "checked observation assembly preserves existing public map and relation operations"
        (term_equal layer.mapping.constant mapping.constant && term_equal layer.lifting relator.constant
         && closed_constructive layer.preserves && List.length layer.map_equations = 2);
      let derived = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Observations.recursive environment ~name:(Generated_name.internal "support" (Ident.of_string "recursive_list_observation"))
          ~related_name:(Ident.of_string "recursive_list.children.related") ~parameter source) in
      check "recursive observations expose a separately named public structural relation"
        (fst (Syntax.destruct_constant derived.lifting) = "recursive_list.children.related"
         && List.length derived.constructors = 2 && List.length derived.map_equations = 2
         && closed_constructive derived.mapping.computation && closed_constructive derived.preserves
         && public_constants derived.lifting);
      check "the generated public observation relation is available in source terms"
        (term_equal (Parser.parse_term (Environment.syntax environment) ~expected:(type_of derived.lifting)
           "recursive_list.children.related") derived.lifting);
      refused_with "public names and unrelated checked facts cannot establish relation preservation"
        ("container: the preservation law supplied for the relation lift " ^ fst (Syntax.destruct_constant relator.constant)
         ^ " does not state that the lift implies the container's relation")
        (fun () -> Container_layer.from_interface (Environment.signature environment) ~datatype:source ~container:certified ~mapping
          ~lifting:relator.constant ~preserves:(List.hd relator.equations) ~map_equations:equations
          ~related_equations:relator.equations);
      invalid_with "a different datatype cannot supply guarded constructor metadata"
        "container: the public interface datatype must match the certified carrier"
        (fun () -> Container_layer.from_interface (Environment.signature environment) ~datatype:prepared.erasure.target
          ~container:certified ~mapping ~lifting:relator.constant ~preserves ~map_equations:equations
          ~related_equations:relator.equations);
      let slots = List.nth prepared.positions.slots 1 in
      let live = Option.get (List.nth slots 0) and recursive = Option.get (List.nth slots 1) in
      let at_head = make_application (prepared.positions.here,live) in
      let at_tail = Syntax.make_applications (prepared.positions.descend,[recursive;at_head]) in
      let y = make_variable ("y",parameter) and element = make_variable ("element",parameter) in
      let nil = (List.hd source.constructors).constant and cons = (List.nth source.constructors 1).constant in
      let values = Syntax.make_applications (cons,[x;Syntax.make_applications (cons,[y;nil])]) in
      let rules = prepared.equations @ Datatype.distinct prepared.positions.paths @ prepared.positions.paths.injective
          @ Datatype.distinct prepared.positions.slot_type in
      let graph = Syntax.make_applications (prepared.presentation.contents,[values;at_tail;element]) in
      let graph = Rewrite.rewrite_conversion rules graph in
      check "recursive content paths retrieve exactly the second stored element"
        (Kernel.alpha_equal (Syntax.right_side (conclusion graph)) (Syntax.make_equation (element,y)));
      let enabled = Syntax.make_applications (prepared.presentation.enabled,
          [make_application (prepared.presentation.shape,values);at_tail]) in
      check "the erased shape enables precisely the same recursive position"
        (Kernel.alpha_equal (Syntax.right_side (conclusion (Rewrite.rewrite_conversion rules enabled))) Syntax.truth_term));
  run "recursive branching shapes retain empty-capable fixed fields" (fun () ->
      let source = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data shape_tree κ σ = ShapeLeaf κ σ | ShapeFork (shape_tree κ σ) (shape_tree κ σ)")) in
      let parameter = make_type_variable "σ" and fixed = make_type_variable "κ" in
      let shape = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.erase environment ~name:(Ident.of_string "erase_shape_tree") ~parameter source) in
      check "recursive shape types retain fixed parameters without the live parameter"
        (Syntax.type_member fixed (type_variables shape.target.ty) && not (Syntax.type_member parameter (type_variables shape.target.ty)));
      let left = make_variable ("left",source.ty) and right = make_variable ("right",source.ty) in
      let fork = Logic.specialise_list [left;right] (Logic.right_conjunct shape.equations) in
      let target_fork = (List.nth shape.target.constructors 1).constant in
      let expected = Syntax.make_applications (target_fork,[make_application (shape.constant,left);make_application (shape.constant,right)]) in
      check "branching erasure preserves every recursive component"
        (closed_constructive shape.equations && Kernel.alpha_equal (Syntax.right_side (conclusion fork)) expected);
      let positions = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.positions environment ~name:(Ident.of_string "shape_tree_positions") shape) in
      check "fixed fields receive no slot while every recursive branch remains distinct"
        (match positions.slots with [[None;Some _];[Some left;Some right]] ->
          not (term_equal left right) && List.length positions.slot_type.constructors = 3 | _ -> false);
      check "recursive positions are independent of empty-capable fixed fields" (type_variables positions.paths.ty = []);
      let prepared = Recursive.prepare environment ~name:(Ident.of_string "shape_tree_graphs") ~parameter source in
      let admissible = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.admissibility prepared) in
      check "branching recursive admissibility retains empty-capable fixed fields constructively"
        (closed_constructive admissible && Kernel.alpha_equal (conclusion admissible) (fst (Container.obligations prepared.obligations)));
      let separating = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.separating prepared) in
      check "branching shapes and content graphs determine equal values constructively" (closed_constructive separating);
      let child_graphs = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.child_admissibility prepared) in
      check "branching graphs restrict to both recursive children without choosing defaults"
        (List.map List.length child_graphs = [0;2] && List.for_all closed_constructive (List.concat child_graphs));
      let inclusion = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.realisation_from_inclusion prepared) in
      check "branching graph realisation from inclusion needs no fixed-field inhabitant" (closed_constructive inclusion);
      let constructors = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.constructor_realisation prepared) in
      check "leaf and branching constructors reassemble without selecting fixed-field defaults"
        (List.length constructors = 2 && List.for_all closed_constructive constructors);
      let existence = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.constructor_existence prepared) in
      check "branching constructor existence keeps both child obligations and empty-capable fixed fields"
        (List.length existence = 2 && List.for_all closed_constructive existence);
      let existence = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.existence prepared) in
      check "every admissible branching graph has a realisation without fixed-field inhabitants"
        (closed_constructive existence);
      let certified = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.certify (Environment.signature environment) prepared) in
      check "branching graph certification preserves empty-capable fixed parameters"
        (closed_constructive certified.admissibility && closed_constructive certified.representation
         && Kernel.alpha_equal (conclusion certified.representation) (snd (Container.obligations prepared.obligations)));
      let mapping = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_map.define environment ~name:(Ident.of_string "shape_tree_map") certified) in
      let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        [mapping.computation;Container_map.identity_law certified mapping;Container_map.composition_law certified mapping]) in
      check "branching maps retain fixed parameters while changing live element types constructively"
        (List.for_all closed_constructive laws);
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.mapping_equations prepared ~container:certified ~mapping) in
      check "branching map equations retain fixed fields and map both recursive children"
        (List.length equations = 2 && List.for_all closed_constructive equations);
      check_mapping_equations prepared mapping equations;
      let relator = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.relator environment ~name:(Ident.of_string "shape_tree_related") prepared) in
      check "branching structural relation retains fixed labels and both recursive children"
        (List.length relator.equations = 2 && List.for_all closed_constructive relator.equations
         && List.for_all (fun theorem -> public_constants (conclusion theorem)) relator.equations);
      let preserves = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_datatype.relation_preserves prepared relator) in
      check "public branching relations preserve fixed labels and both recursive graphs" (closed_constructive preserves);
      check_relation_preserves prepared relator preserves);
  finish ()
