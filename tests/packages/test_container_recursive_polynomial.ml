(* Recursive shapes retain independently certified fields and recursive holes. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Layers = Container_datatype.Make (Package) (Unit_representation)
module Shapes = Container_recursive_polynomial.Make (Package)
module Tuple = (val bootstrap.tuple)
module Container_layers = Container_layer.Make (Package) (Unit_representation) (Tuple)

let rec public_constants term =
  if Syntax.is_constant term then not (Generated_name.is_internal (fst (Syntax.destruct_constant term)))
  else if Syntax.is_application term then let f,x = Syntax.destruct_application term in public_constants f && public_constants x
  else if Syntax.is_abstraction term then public_constants (snd (Syntax.destruct_abstraction term)) else true

let () =
  run "recursive polynomial shapes use independent certified fields" (fun () ->
    let parameter = make_type_variable "σ" in
    let optional = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data optional σ = Absent | Present σ")) in
    let optional_prepared = Layers.prepare environment ~name:(Ident.of_string "optional_container") ~parameter optional in
    let optional = Layers.certify (Environment.signature environment) optional_prepared in
    let identity = Container.identity (Environment.signature environment) ~unit:Unit_representation.unit_tm
        ~unit_unique:Unit_representation.unit_unique ~parameter in
    let generic = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data recursive_layer α β = Stop | Fork α (recursive_layer α β) β (recursive_layer α β)")) in
    let empty = Environment.declare environment (fun signature -> Subtype.define signature {
      Subtype_spec.name=Ident.of_string "empty_field";representation=Ident.of_string "represent_empty_field";
      parameters=[];predicate=make_abstraction (make_variable ("p",prop_type),Syntax.falsity_term)}) in
    let fixed = Container.constant (Environment.signature environment) ~position_type:(make_type_variable "ι")
        ~parameter empty.ty in
    let certificates = List.map (fun (suffix,(field : Container.t)) ->
      let source = Datatype.instantiate [parameter,to_type_variable (make_type_variable "α");field.presentation.value_type,to_type_variable (make_type_variable "β")] generic in
      let fields = [[];[Some identity;None;Some field;None]] in
      let shape = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Shapes.shape environment ~name:(Ident.of_string ("recursive_shapes_" ^ suffix)) ~parameter source ~fields) in
      check "recursive shape carriers are independent of the live parameter"
        (not (List.exists (type_equal parameter) (type_variables shape.datatype.ty)));
      List.iteri (fun i theorem ->
        let _,equation = Syntax.strip_forall (conclusion theorem) in
        let left,right = Syntax.destruct_equation equation in
        let constructor_value = snd (Syntax.destruct_application left) in
        let _,arguments = Syntax.strip_applications constructor_value in
        let values = List.map2 (fun field argument -> match field with
          | None -> make_application (shape.constant,argument)
          | Some (field : Container.t) -> make_application (field.presentation.shape,argument)) (List.nth fields i) arguments in
        let expected = Syntax.make_applications ((List.nth shape.datatype.constructors i).constant,values) in
        check (Printf.sprintf "the shape equation of constructor %d preserves interleaved fields and both recursive children" i)
          (closed_constructive theorem && Kernel.alpha_equal right (Syntax.right_side (conclusion (Conversion.beta_normalise_conversion expected))))) shape.equations;
      let positions = Work_budget.with_limit ~steps:4000000 ~poll:(fun () -> ()) (fun () ->
        Shapes.positions environment ~name:(Ident.of_string ("recursive_positions_" ^ suffix)) shape) in
      List.iteri (fun i components -> List.iteri (fun j field ->
        let branch = List.nth (List.nth positions.branches i) j in
        let domain = match field with None -> positions.datatype.ty
          | Some (field : Container.t) -> field.presentation.position_type in
        check (Printf.sprintf "the path of constructor %d component %d retains its field index and recursive prefix type" i j)
          (type_equal (type_of branch) (Syntax.make_function_type (domain,positions.datatype.ty)))) components) fields;
      check "recursive position constructors have closed constructive structural laws"
        (List.for_all closed_constructive (positions.datatype.cases :: positions.datatype.induct ::
          Datatype.distinct positions.datatype @ positions.datatype.injective)
         && not (List.exists (type_equal parameter) (type_variables positions.datatype.ty))
         && type_equal (type_of positions.unused) positions.datatype.ty);
      let prepared = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Shapes.prepare environment ~name:(Ident.of_string ("recursive_graphs_" ^ suffix)) positions) in
      let admissibility,representation = Container.obligations prepared.obligations in
      check "recursive polynomial graphs expose exact closed but unproved container obligations"
        (free_variables admissibility = [] && free_variables representation = [] && List.for_all closed_constructive prepared.equations);
      let certificate = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.admissibility prepared) in
      check "source induction certifies the exact recursive polynomial graph admissibility"
        (closed_constructive certificate && Kernel.alpha_equal (conclusion certificate) admissibility);
      let separation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.separating prepared) in
      let c = prepared.presentation in
      let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
      let expected = Syntax.make_iterated_forall ([left;right],Syntax.make_implication (Syntax.make_conjunction (
        Syntax.make_equation (make_application (c.shape,left),make_application (c.shape,right)),
        Syntax.make_equation (make_application (c.contents,left),make_application (c.contents,right))),Syntax.make_equation (left,right))) in
      check "recursive polynomial shapes and contents uniquely determine the exact source value"
        (closed_constructive separation && Kernel.alpha_equal (conclusion separation) expected);
      let restrictions = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.component_admissibility prepared) in
      List.iteri (fun i proofs -> List.iteri (fun j theorem ->
        let variables,body = Syntax.strip_forall (conclusion theorem) in
        let shapes = List.take (List.length variables - 1) variables and graph = List.hd (List.rev variables) in
        let component = match List.nth (List.nth fields i) j with None -> c
          | Some (field : Container.t) -> field.presentation in
        let injection = List.nth (List.nth positions.branches i) j in
        let expected = Syntax.make_implication (Container.admissible c
          (Syntax.make_applications ((List.nth shape.datatype.constructors i).constant,shapes)) graph,
          Container.admissible component (List.nth shapes j) (Container_graph.reindex injection graph)) in
        check (Printf.sprintf "admissible root graphs restrict to the exact graph of constructor %d component %d" i j)
          (closed_constructive theorem && Kernel.alpha_equal body expected)) proofs) restrictions;
      let realisations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.constructor_realisation prepared) in
      List.iteri (fun i theorem ->
        let variables,body = Syntax.strip_forall (conclusion theorem) in
        let count = List.length (List.nth fields i) in
        let shapes = List.take count variables and arguments = List.take count (List.drop count variables)
        and graph = List.hd (List.rev variables) in
        let shape_value = Syntax.make_applications ((List.nth shape.datatype.constructors i).constant,shapes)
        and source_value = Syntax.make_applications ((List.nth source.constructors i).constant,arguments) in
        let properties = List.mapi (fun j field ->
          let component = match field with None -> c | Some (field : Container.t) -> field.presentation in
          Syntax.make_conjunction (Syntax.make_equation (make_application (component.shape,List.nth arguments j),List.nth shapes j),
            Syntax.make_equation (make_application (component.contents,List.nth arguments j),
              Container_graph.reindex (List.nth (List.nth positions.branches i) j) graph))) (List.nth fields i) in
        let expected = Syntax.make_implication (Syntax.make_conjunctions (Container.admissible c shape_value graph :: properties),
          Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,source_value),shape_value),
            Syntax.make_equation (make_application (c.contents,source_value),graph))) in
        check (Printf.sprintf "explicitly realised components reconstruct the exact supplied graph of constructor %d" i)
          (closed_constructive theorem && Kernel.alpha_equal body expected)) realisations;
      let existences = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.constructor_existence prepared) in
      List.iteri (fun i theorem ->
        let variables,body = Syntax.strip_forall (conclusion theorem) in
        let shapes = List.take (List.length variables - 1) variables and graph = List.hd (List.rev variables) in
        let root_shape = Syntax.make_applications ((List.nth shape.datatype.constructors i).constant,shapes) in
        let children = List.filter_map (fun (j,field) -> match field with Some _ -> None | None ->
          let child = make_variable ("child_" ^ string_of_int j,c.value_type) in
          Some (Syntax.make_exists (child,Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,child),List.nth shapes j),
            Syntax.make_equation (make_application (c.contents,child),Container_graph.reindex (List.nth (List.nth positions.branches i) j) graph)))))
            (List.mapi (fun j field -> j,field) (List.nth fields i)) in
        let value = make_variable ("value",c.value_type) in
        let expected = Syntax.make_implication (Syntax.make_conjunctions (Container.admissible c root_shape graph :: children),
          Syntax.make_exists (value,Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,value),root_shape),Syntax.make_equation (make_application (c.contents,value),graph)))) in
        check (Printf.sprintf "existence of constructor %d requires only recursive child witnesses, never ordinary field defaults" i)
          (closed_constructive theorem && Kernel.alpha_equal body expected)) existences;
      let existence = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.existence prepared) in
      let shape_value = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type)
      and graph = make_variable ("graph",Syntax.make_function_type (c.position_type,Syntax.make_function_type (c.parameter,prop_type))) in
      let expected = Syntax.make_iterated_forall ([shape_value;graph],Syntax.make_implication (Container.admissible c shape_value graph,
        Syntax.make_exists (value,Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,value),shape_value),Syntax.make_equation (make_application (c.contents,value),graph))))) in
      check "shape induction constructively realises every admissible recursive polynomial graph"
        (closed_constructive existence && Kernel.alpha_equal (conclusion existence) expected);
      let certified = Work_budget.with_limit ~steps:4000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.certify (Environment.signature environment) prepared) in
      check "recursive polynomial certification discharges both exact closed constructive obligations"
        (closed_constructive certified.admissibility && closed_constructive certified.representation
         && Kernel.alpha_equal (conclusion certified.admissibility) admissibility
         && Kernel.alpha_equal (conclusion certified.representation) representation);
      let projections = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.component_contents prepared) in
      List.iteri (fun i proofs -> List.iteri (fun j theorem ->
        let arguments,body = Syntax.strip_forall (conclusion theorem) in
        let component = match List.nth (List.nth fields i) j with None -> c
          | Some (field : Container.t) -> field.presentation in
        let candidate = Syntax.make_applications ((List.nth source.constructors i).constant,arguments) in
        let expected = Syntax.make_equation (Container_graph.reindex (List.nth (List.nth positions.branches i) j) (make_application (c.contents,candidate)),
          make_application (component.contents,List.nth arguments j)) in
        check (Printf.sprintf "the graph projection of constructor %d component %d recovers its exact contents" i j)
          (closed_constructive theorem && Kernel.alpha_equal body expected)) proofs) projections;
      let related_laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.constructor_related prepared) in
      List.iteri (fun i theorem ->
        let variables,body = Syntax.strip_forall (conclusion theorem) in
        let relation = List.hd variables and count = List.length (List.nth fields i) in
        let lefts = List.take count (List.tl variables) and rights = List.drop (count + 1) variables in
        let conditions = List.mapi (fun j field ->
          let component = match field with None -> c | Some (field : Container.t) -> field.presentation in
          Container.related component relation (List.nth lefts j) (List.nth rights j)) (List.nth fields i) in
        let constructor = (List.nth source.constructors i).constant in
        let expected = Syntax.make_implication (Syntax.make_conjunctions conditions,Container.related c relation
          (Syntax.make_applications (constructor,lefts)) (Syntax.make_applications (constructor,rights))) in
        check (Printf.sprintf "matching constructors %d preserve every supplied field and child semantic relation" i)
          (closed_constructive theorem && Kernel.alpha_equal body expected)) related_laws;
      (* Both directions, at the parameter and at an independent target,
         and the relation on constructors they give. *)
      List.iter (fun (label,target) ->
        let at_target = [target,to_type_variable parameter] in
        let parts i theorem =
          let variables,body = Syntax.strip_forall (conclusion theorem) in
          let relation = List.hd variables and count = List.length (List.nth fields i) in
          let lefts = List.take count (List.tl variables) and rights = List.drop (count + 1) variables in
          let components = List.mapi (fun j field ->
            let component = match field with None -> c | Some (field : Container.t) -> field.presentation in
            Container.related component relation (List.nth lefts j) (List.nth rights j)) (List.nth fields i) in
          let constructor = (List.nth source.constructors i).constant in
          let aggregate = Container.related c relation
            (Syntax.make_applications (constructor,lefts)) (Syntax.make_applications (instantiate at_target constructor,rights)) in
          let typed = type_equal (type_of relation) (Syntax.make_function_type (parameter,Syntax.make_function_type (target,prop_type))) in
          body,aggregate,Syntax.make_conjunctions components,typed && closed_constructive theorem in
        let law make name theorems = List.iteri (fun i theorem ->
          let body,aggregate,components,valid = parts i theorem in
          check (Printf.sprintf "matching constructors %d %s %s" i name label)
            (valid && Kernel.alpha_equal body (make aggregate components))) theorems in
        let reflections = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_recursive_polynomial.constructor_reflects ~target prepared) in
        law (fun aggregate components -> Syntax.make_implication (aggregate,components))
          "related relate every field and child" reflections;
        law (fun aggregate components -> Syntax.make_implication (components,aggregate))
          "are related by related fields and children" (Container_recursive_polynomial.constructor_related ~target prepared);
        let same,different = Container_recursive_polynomial.constructor_relation_equations ~target prepared in
        law (fun aggregate components -> Syntax.make_equation (aggregate,components))
          "are related exactly when every field and child is" same;
        let constructors = source.constructors in
        check (Printf.sprintf "values of different constructors are unrelated %s" label)
          (List.length different = 2 && List.for_all2 (fun theorem (i,k) ->
            let variables,body = Syntax.strip_forall (conclusion theorem) in
            let relation = List.hd variables and count = List.length (List.nth fields i) in
            let lefts = List.take count (List.tl variables) and rights = List.drop (count + 1) variables in
            let value constructor values = Syntax.make_applications (constructor,values) in
            closed_constructive theorem && Kernel.alpha_equal body (Syntax.make_equation (Container.related c relation
              (value (List.nth constructors i).constant lefts)
              (value (instantiate at_target (List.nth constructors k).constant) rights),Syntax.falsity_term)))
            different [0,1;1,0]))
        ["at the parameter",parameter;"at a fresh target",Container.fresh_element ~name:"τ" certified];
      let relation_type = Syntax.make_function_type (parameter,Syntax.make_function_type (parameter,prop_type)) in
      let lifts = List.map (List.map (Option.map (fun (field : Container.t) ->
        let r = make_variable ("R",relation_type) and x = make_variable ("x",field.presentation.value_type)
        and y = make_variable ("y",field.presentation.value_type) in
        let body = if type_equal field.presentation.value_type parameter then Syntax.make_applications (r,[x;y])
          else if type_equal field.presentation.value_type optional.presentation.value_type then Container_datatype.related optional_prepared r x y
          else Syntax.make_equation (x,y) in
        Syntax.make_abstractions ([r;x;y],body)))) fields in
      let snapshot = Environment.snapshot environment in
      invalid_with "public recursive lifts reject wrongly typed ordinary relations"
        "recursive polynomial: a field relation has the wrong type or signature"
        (fun () -> Shapes.relator environment ~name:(Ident.of_string ("invalid_related_" ^ suffix)) prepared
          ~fields:(List.map (List.map (Option.map (fun _ -> Syntax.truth_term))) lifts));
      check "invalid public recursive lifts restore the exact environment" (Environment.snapshot environment == snapshot);
      let relator = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Shapes.relator environment ~name:(Ident.of_string ("public_recursive_related_" ^ suffix)) prepared ~fields:lifts) in
      let snapshot = Environment.snapshot environment in
      refused_by_kernel "duplicate public recursive lift declarations roll back"
        ("new_specification: constant public_recursive_related_" ^ suffix ^ " is already declared")
        (fun () -> Shapes.relator environment ~name:(Ident.of_string ("public_recursive_related_" ^ suffix)) prepared ~fields:lifts);
      check "failed public recursive lift publication restores the exact environment" (Environment.snapshot environment == snapshot);
      List.iteri (fun i theorem ->
        let _,equation = Syntax.strip_forall (conclusion theorem) in
        let left,body = Syntax.destruct_equation equation in
        let _,applied = Syntax.strip_applications left in
        let relation = List.nth applied 0 and candidate = List.nth applied 1 and right = List.nth applied 2 in
        let constructor,arguments = Syntax.strip_applications candidate in
        let others = List.mapi (fun j argument -> make_variable ("right_" ^ string_of_int j,type_of argument)) arguments in
        let constraints = List.mapi (fun j -> function
          | Some lift -> Syntax.make_applications (lift,[relation;List.nth arguments j;List.nth others j])
          | None -> Syntax.make_applications (relator.constant,[relation;List.nth arguments j;List.nth others j])) (List.nth lifts i) in
        let expected = Syntax.make_iterated_exists (others,Syntax.make_conjunctions (Syntax.make_equation (right,Syntax.make_applications (constructor,others)) :: constraints)) in
        check (Printf.sprintf "the public relation equation of constructor %d exposes exact field lifts and recursive child comparisons" i)
          (closed_constructive theorem && public_constants (conclusion theorem)
           && Kernel.alpha_equal body (Syntax.right_side (conclusion (Conversion.beta_normalise_conversion expected))))) relator.equations;
      let proofs = List.map2 (List.map2 (fun component lifting -> match component,lifting with
        | None,None -> None
        | Some (field : Container.t),Some lift ->
            let r = make_variable ("R",relation_type) and x = make_variable ("x",field.presentation.value_type)
            and y = make_variable ("y",field.presentation.value_type) in
            let premise = Syntax.make_applications (lift,[r;x;y]) in
            let proof = if type_equal field.presentation.value_type optional.presentation.value_type then
              Logic.modus_ponens (Logic.specialise_list [r;x;y] (Container_datatype.relation_preserves optional_prepared))
                (Conversion.beta_rule (Conversion.assumption premise))
            else
              let equality = if type_equal field.presentation.value_type parameter then
                Container.identity_related ~unit:Unit_representation.unit_tm field else Container.constant_related field in
              equality_modus_ponens (Conversion.sym (Logic.specialise_list [r;x;y] equality)) (Conversion.beta_rule (Conversion.assumption premise)) in
            Some (Logic.generalise_list [r;x;y] (Logic.discharge premise proof))
        | _ -> assert false)) fields lifts in
      invalid_with "unrelated facts cannot certify recursive public relation preservation"
        "recursive polynomial: a field relation proof has the wrong conclusion"
        (fun () -> Container_recursive_polynomial.relation_preserves (Environment.signature environment) prepared relator
          ~fields:(List.map (List.map (Option.map (fun _ -> Logic.truth))) proofs));
      invalid_with "open field proofs cannot certify recursive public relation preservation"
        "recursive polynomial: field relation proofs must be closed and in the current signature"
        (fun () -> Container_recursive_polynomial.relation_preserves (Environment.signature environment) prepared relator
          ~fields:(List.map (List.map (Option.map (Logic.add_assum Syntax.truth_term))) proofs));
      invalid_with "recursive child induction cannot be replaced by supplied ordinary field facts"
        "recursive polynomial: only ordinary fields need supplied relation proofs"
        (fun () -> Container_recursive_polynomial.relation_preserves (Environment.signature environment) prepared relator
          ~fields:(List.map (List.map (fun proof -> Some (Option.value proof ~default:Logic.truth))) proofs));
      invalid_with "recursive preservation rejects a foreign receiving signature"
        "recursive polynomial: the relation belongs to another signature"
        (fun () -> Container_recursive_polynomial.relation_preserves (Environment.signature (Environment.create Environment.initial))
          prepared relator ~fields:proofs);
      check "rejected recursive preservation leaves the exact environment unchanged" (Environment.snapshot environment == snapshot);
      let preserved = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_recursive_polynomial.relation_preserves (Environment.signature environment) prepared relator ~fields:proofs) in
      let r = make_variable ("R",relation_type) and x = make_variable ("left",c.value_type) and y = make_variable ("right",c.value_type) in
      let expected = Syntax.make_iterated_forall ([r;x;y],Syntax.make_implication (
        Syntax.make_applications (relator.constant,[r;x;y]),Container.related c r x y)) in
      check "source induction certifies the exact public recursive relation from checked field lifts"
        (closed_constructive preserved && Kernel.alpha_equal (conclusion preserved) expected);
      List.iter (fun (contents,equations) ->
        List.iteri (fun i theorem ->
          let _,equation = Syntax.strip_forall (conclusion theorem) in
          let graph,body = Syntax.destruct_equation equation in
          let constructor_value = snd (Syntax.destruct_application graph) in
          let _,arguments = Syntax.strip_applications constructor_value in
          let graph_type = type_of graph in
          let index_type,_ = Syntax.destruct_function_type graph_type in
          let position = make_variable ("p",index_type) in
          let entry = make_variable ("x",parameter) in
          let operation = if contents then prepared.presentation.contents else prepared.presentation.enabled in
          let alternatives = List.mapi (fun j field ->
            let domain = match field with None -> positions.datatype.ty
              | Some (field : Container.t) -> field.presentation.position_type in
            let index = make_variable ("q_" ^ string_of_int j,domain) in
            let component = match field with
              | None -> make_application (operation,List.nth arguments j)
              | Some (field : Container.t) -> make_application ((if contents then field.presentation.contents else field.presentation.enabled),List.nth arguments j) in
            let at = make_application (component,index) in
            let at = if contents then make_application (at,entry) else at in
            Syntax.make_exists (index,Syntax.make_conjunction (Syntax.make_equation (position,make_application (List.nth (List.nth positions.branches i) j,index)),at))) (List.nth fields i) in
          let expected = Syntax.make_abstractions ((if contents then [position;entry] else [position]),
            match alternatives with [] -> Syntax.falsity_term | _ -> Syntax.make_disjunctions alternatives) in
          check (Printf.sprintf "the %s equation of constructor %d selects exact typed component paths"
                   (if contents then "content" else "enable") i)
            (Kernel.alpha_equal body (Syntax.right_side (conclusion (Conversion.beta_normalise_conversion expected))))) equations)
        [true,List.take (List.length source.constructors) (List.drop (List.length source.constructors) prepared.equations);
         false,List.drop (2 * List.length source.constructors) prepared.equations];
      let foreign_parameter = make_type_variable "κ" in
      let captured = Container.constant (Environment.signature environment) ~position_type:(type_of Unit_representation.unit_tm)
          ~parameter foreign_parameter |> Container.instantiate [parameter,to_type_variable foreign_parameter] in
      let snapshot = Environment.snapshot environment in
      refused_with "raw field instantiation cannot capture the live type in its shape"
        "container: shapes and positions cannot depend on the live parameter"
        (fun () -> Shapes.shape environment ~name:(Ident.of_string ("captured_shapes_" ^ suffix)) ~parameter source
          ~fields:[[];[Some captured;None;Some field;None]]);
      check "captured field shapes are rejected before declarations" (Environment.snapshot environment == snapshot);
      let snapshot = Environment.snapshot environment in
      invalid_with "recursive holes cannot masquerade as ordinary certified fields"
        "recursive polynomial: recursive arguments need no field container"
        (fun () -> Shapes.shape environment ~name:(Ident.of_string ("invalid_shapes_" ^ suffix)) ~parameter source
          ~fields:[[];[Some identity;Some identity;Some field;None]]);
      check "invalid recursive polynomial shapes restore the exact environment" (Environment.snapshot environment == snapshot);
      suffix,(prepared,certified)) ["optional",optional;"empty",fixed] in
    List.iter (fun (suffix,((prepared : Container_recursive_polynomial.prepared),certified)) ->
    let c = certified.Container.presentation in
    let mapping = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      Container_map.define environment ~name:(Ident.of_string ("recursive_polynomial_map_" ^ suffix)) certified) in
    let expected_type = Syntax.make_function_type (Syntax.make_function_type (c.parameter,mapping.target_parameter),
      Syntax.make_function_type (c.value_type,substitute_types [mapping.target_parameter,to_type_variable c.parameter] c.value_type)) in
    check "certified recursive polynomial maps change every live occurrence at an independent target"
      (closed_constructive mapping.computation && type_equal (type_of mapping.constant) expected_type
       && not (type_equal c.parameter mapping.target_parameter));
    let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      [Container_map.identity_law certified mapping;Container_map.composition_law certified mapping]) in
    check "recursive polynomial maps satisfy both checked constructive functor laws" (List.for_all closed_constructive laws);
    let fields = List.mapi (fun i fields -> List.mapi (fun j -> Option.map (fun field ->
      Container_map.define environment ~name:(Ident.of_string ("recursive_field_map_" ^ suffix ^ "_" ^ string_of_int i ^ "_" ^ string_of_int j)) field)) fields)
        prepared.positions.shape.fields in
    invalid_with "recursive map fields cannot override aggregate recursion"
      "recursive polynomial: only ordinary fields need supplied maps"
      (fun () -> Container_recursive_polynomial.mapping_equations (Environment.signature environment) prepared ~container:certified ~mapping
        ~fields:(List.map (List.map (fun field -> Some (Option.value field ~default:mapping))) fields));
    let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      Container_recursive_polynomial.mapping_equations (Environment.signature environment) prepared ~container:certified ~mapping ~fields) in
    List.iteri (fun i theorem ->
      let variables,body = Syntax.strip_forall (conclusion theorem) in
      let f = List.hd variables and arguments = List.tl variables in
      let constructor = (List.nth prepared.positions.shape.source.constructors i).constant in
      let values = List.map2 (fun component argument ->
        let component = Option.value component ~default:mapping in
        Syntax.make_applications (instantiate [mapping.target_parameter,to_type_variable component.Container_map.target_parameter] component.constant,[f;argument])) (List.nth fields i) arguments in
      let expected = Syntax.make_equation (Syntax.make_applications (mapping.constant,[f;Syntax.make_applications (constructor,arguments)]),
        Syntax.make_applications (instantiate [mapping.target_parameter,to_type_variable c.parameter] constructor,values)) in
      check (Printf.sprintf "the map law of constructor %d uses each field map and recurses at the aggregate target type" i)
        (closed_constructive theorem && Kernel.alpha_equal body expected)) equations) certificates;
    let prepared,_ = List.assoc "optional" certificates in
    let direct = Container_layers.create environment ~name:(Ident.of_string "direct_observation") ~parameter parameter in
    let optional = Container_layers.create environment ~name:(Ident.of_string "optional_observation") ~parameter
      optional.presentation.value_type in
    let fields = [[];[Some direct;None;Some optional;None]] in
    let related_name = Ident.of_string "recursive_polynomial_related" in
    let assembled = Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
      Container_layers.recursive_polynomial environment ~name:(Ident.of_string "recursive_observation") ~related_name ~parameter
        prepared.positions.shape.source ~fields) in
    check "recursive polynomial observation assembly exposes checked maps and exact constructor metadata"
      (List.map (fun (constructor : Datatype.constructor) -> constructor.constant) prepared.positions.shape.source.constructors = assembled.constructors
       && List.length assembled.components = 2
       && List.for_all closed_constructive (assembled.preserves :: assembled.map_equations)
       && Kernel.alpha_equal assembled.lifting (make_constant (Environment.signature environment) (Ident.to_string related_name,[])));
    let snapshot = Environment.snapshot environment in
    refused_by_kernel "late recursive public relation failure rolls back all support declarations"
      ("new_specification: constant " ^ Ident.to_string related_name ^ " is already declared")
      (fun () -> Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
        Container_layers.recursive_polynomial environment ~name:(Ident.of_string "rollback_recursive_observation") ~related_name ~parameter
          prepared.positions.shape.source ~fields));
    check "failed recursive layer publication preserves the exact environment" (Environment.snapshot environment == snapshot));
  run "a recursive datatype with function fields is a layer of its own" (fun () ->
    let parameter = make_type_variable "σ" in
    let branching = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data branching ρ σ = Leaf | Branch (ρ → σ) (ρ → ρ → σ) ρ (branching ρ σ)")) in
    let layer = Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
      Container_layers.create environment ~name:(Ident.of_string "branching_observation") ~parameter branching.ty) in
    check "the layer keeps the datatype's constructors"
      (List.equal Kernel.alpha_equal
         (List.map (fun (constructor : Datatype.constructor) -> constructor.constant) branching.constructors)
         layer.constructors);
    check "its three fields are layers of their own" (List.length layer.components = 3);
    check "its map equations, relation preservation and membership laws are closed and constructive"
      (List.for_all closed_constructive (layer.preserves :: layer.member_law :: layer.every_law :: layer.map_equations)));
  finish ()
