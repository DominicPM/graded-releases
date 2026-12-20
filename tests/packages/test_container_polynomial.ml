(* Different live constructor fields retain their own certified shapes. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Layers = Container_datatype.Make (Package) (Unit_representation)
module Polynomials = Container_polynomial.Make (Package)
module Tuple = (val bootstrap.tuple)
module Container_layers = Container_layer.Make (Package) (Unit_representation) (Tuple)

let check_equations (shape : Container_polynomial.shape) =
  List.iteri (fun i theorem ->
    let variables,equation = Syntax.strip_forall (conclusion theorem) in
    let fields = List.map2 (fun (field : Container.t) variable -> make_application (field.presentation.shape,variable))
        (List.nth shape.fields i) variables in
    let expected = Syntax.make_equation (
      make_application (shape.constant,Syntax.make_applications ((List.nth shape.source.constructors i).constant,variables)),
      Syntax.make_applications ((List.nth shape.datatype.constructors i).constant,fields)) in
    check (Printf.sprintf "the shape equation of constructor %d preserves constructor identity and all component shapes" i)
      (closed_constructive theorem && Kernel.alpha_equal equation expected)) shape.equations

let check_positions (positions : Container_polynomial.positions) =
  List.iteri (fun i fields -> List.iteri (fun j (field : Container.t) ->
    let constructor = List.nth (List.nth positions.branches i) j in
    check (Printf.sprintf "the position injection of constructor %d field %d retains its own field index type" i j)
      (type_equal (type_of constructor) (Syntax.make_function_type (field.presentation.position_type,positions.datatype.ty)))) fields)
    positions.shape.fields;
  check "the unused polynomial index exists without assuming field positions inhabited"
    (type_equal (type_of positions.unused) positions.datatype.ty);
  check "polynomial position constructors have checked distinction and injection laws"
    (List.for_all closed_constructive (positions.datatype.cases :: Datatype.distinct positions.datatype @ positions.datatype.injective))

let check_prepared (prepared : Container_polynomial.prepared) =
  let admissibility,representation = Container.obligations prepared.obligations in
  check "polynomial graph definitions retain closed constructive constructor equations"
    (List.for_all closed_constructive prepared.equations);
  check "polynomial graph definitions expose exact closed container obligations"
    (free_variables admissibility = [] && free_variables representation = []);
  let proof = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.admissibility prepared) in
  check "polynomial graph admissibility follows from its actual certified fields"
    (closed_constructive proof && Kernel.alpha_equal (conclusion proof) admissibility);
  let proof = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.separating prepared) in
  let c = prepared.presentation in
  let variables,body = Syntax.strip_forall (conclusion proof) in
  let left,right = match variables with [left;right] -> left,right | _ -> assert false in
  let expected = Syntax.make_implication (Syntax.make_conjunction (
    Syntax.make_equation (make_application (c.shape,left),make_application (c.shape,right)),
    Syntax.make_equation (make_application (c.contents,left),make_application (c.contents,right))),Syntax.make_equation (left,right)) in
  check "polynomial separation follows from the actual field separation laws"
    (closed_constructive proof && Kernel.alpha_equal body expected);
  let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.field_admissibility prepared) in
  List.iteri (fun i laws -> List.iteri (fun j theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let shapes,graph = List.rev variables |> fun variables -> List.rev (List.tl variables),List.hd variables in
    let root_shape = Syntax.make_applications ((List.nth prepared.positions.shape.datatype.constructors i).constant,shapes) in
    let field = List.nth (List.nth prepared.positions.shape.fields i) j in
    let restricted = Container_graph.reindex (List.nth (List.nth prepared.positions.branches i) j) graph in
    let expected = Syntax.make_implication (Container.admissible c root_shape graph,
      Container.admissible field.presentation (List.nth shapes j) restricted) in
    check (Printf.sprintf "the restriction to constructor %d field %d preserves the exact supplied admissibility predicate" i j)
      (closed_constructive theorem && Kernel.alpha_equal body expected)) laws) laws;
  let projections = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.field_contents prepared) in
  List.iteri (fun i laws -> List.iteri (fun j theorem ->
    let arguments,body = Syntax.strip_forall (conclusion theorem) in
    let source = Syntax.make_applications ((List.nth prepared.positions.shape.source.constructors i).constant,arguments) in
    let field = List.nth (List.nth prepared.positions.shape.fields i) j in
    let restricted = Container_graph.reindex (List.nth (List.nth prepared.positions.branches i) j)
        (make_application (c.contents,source)) in
    check (Printf.sprintf "the graph projection of constructor %d field %d recovers the exact source field contents" i j)
      (closed_constructive theorem && Kernel.alpha_equal body
        (Syntax.make_equation (restricted,make_application (field.presentation.contents,List.nth arguments j))))) laws) projections;
  let realisations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.constructor_realisation prepared) in
  List.iteri (fun i theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let count = List.length (List.nth prepared.positions.shape.fields i) in
    let shapes = List.filteri (fun index _ -> index < count) variables
    and arguments = List.filteri (fun index _ -> count <= index && index < 2 * count) variables in
    let graph = List.nth variables (2 * count) in
    let candidate = Syntax.make_applications ((List.nth prepared.positions.shape.source.constructors i).constant,arguments)
    and shape = Syntax.make_applications ((List.nth prepared.positions.shape.datatype.constructors i).constant,shapes) in
    let _,result = Syntax.destruct_implication body in
    let expected = Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,candidate),shape),
      Syntax.make_equation (make_application (c.contents,candidate),graph)) in
    check (Printf.sprintf "constructor %d reassembles its exact supplied shape and graph" i)
      (closed_constructive theorem && List.length variables = 2 * count + 1 && Kernel.alpha_equal result expected)) realisations;
  let existences = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.constructor_existence prepared) in
  List.iteri (fun i theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let shapes,graph = List.rev variables |> fun variables -> List.rev (List.tl variables),List.hd variables in
    let shape = Syntax.make_applications ((List.nth prepared.positions.shape.datatype.constructors i).constant,shapes) in
    let condition,result = Syntax.destruct_implication body in
    let value,property = Syntax.destruct_exists result in
    let expected = Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,value),shape),
      Syntax.make_equation (make_application (c.contents,value),graph)) in
    check (Printf.sprintf "admissible graphs shaped as constructor %d have exact constructive realising values" i)
      (closed_constructive theorem && Kernel.alpha_equal condition (Container.admissible c shape graph)
       && Kernel.alpha_equal property expected)) existences;
  let proof = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.existence prepared) in
  let variables,body = Syntax.strip_forall (conclusion proof) in
  let shape,graph = match variables with [shape;graph] -> shape,graph | _ -> assert false in
  let condition,result = Syntax.destruct_implication body in
  let value,property = Syntax.destruct_exists result in
  check "every admissible polynomial graph has an exact constructive realisation"
    (closed_constructive proof && Kernel.alpha_equal condition (Container.admissible c shape graph)
     && Kernel.alpha_equal property (Syntax.make_conjunction (Syntax.make_equation (make_application (c.shape,value),shape),
       Syntax.make_equation (make_application (c.contents,value),graph))));
  let certified = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.certify (Environment.signature environment) prepared) in
  check "polynomial certification discharges both exact constructive representation obligations"
    (closed_constructive certified.admissibility && closed_constructive certified.representation
     && Kernel.alpha_equal (conclusion certified.admissibility) admissibility
     && Kernel.alpha_equal (conclusion certified.representation) representation);
  let name = Generated_name.internal "map" (Ident.of_string (fst (Syntax.destruct_constant prepared.positions.shape.constant))) in
  let mapping = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_map.define environment ~name certified) in
  let expected_type = Syntax.make_function_type (Syntax.make_function_type (c.parameter,mapping.target_parameter),
    Syntax.make_function_type (c.value_type,substitute_types [mapping.target_parameter,to_type_variable c.parameter] c.value_type)) in
  check "polynomial maps change every live occurrence and preserve all fixed parameters"
    (type_equal (type_of mapping.constant) expected_type && not (type_equal c.parameter mapping.target_parameter)
     && closed_constructive mapping.computation);
  let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    [Container_map.identity_law certified mapping;Container_map.composition_law certified mapping]) in
  check "maps of polynomial datatypes satisfy both constructive functor laws" (List.for_all closed_constructive laws);
  let fields = List.mapi (fun i fields -> List.mapi (fun j field ->
    Container_map.define environment ~name:(Generated_name.internal ("field_" ^ string_of_int i ^ "_" ^ string_of_int j) name) field)
    fields) prepared.positions.shape.fields in
  let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.mapping_equations (Environment.signature environment) prepared ~container:certified ~mapping ~fields) in
  List.iteri (fun i theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let f = List.hd variables and arguments = List.tl variables in
    let constructor = (List.nth prepared.positions.shape.source.constructors i).constant in
    let values = List.map2 (fun (field : Container_map.t) value -> Syntax.make_applications (
      instantiate [mapping.target_parameter,to_type_variable field.target_parameter] field.constant,[f;value])) (List.nth fields i) arguments in
    let expected = Syntax.make_equation (Syntax.make_applications (mapping.constant,[f;Syntax.make_applications (constructor,arguments)]),
      Syntax.make_applications (instantiate [mapping.target_parameter,to_type_variable c.parameter] constructor,values)) in
    check (Printf.sprintf "the equation of constructor %d applies each distinct field map at the exact aggregate target" i)
      (closed_constructive theorem && Kernel.alpha_equal body expected)) equations;
  let related_laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.constructor_related prepared) in
  List.iteri (fun i theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let relation = List.hd variables in
    let components = List.nth prepared.positions.shape.fields i in
    let lefts = List.take (List.length components) (List.tl variables)
    and rights = List.drop (List.length components + 1) variables in
    let conditions = List.map2 (fun (field : Container.t) (left,right) -> Container.related field.presentation relation left right)
        components (List.combine lefts rights) in
    let constructor = (List.nth prepared.positions.shape.source.constructors i).constant in
    let expected = Syntax.make_implication (Syntax.make_conjunctions conditions,Container.related c relation
        (Syntax.make_applications (constructor,lefts)) (Syntax.make_applications (constructor,rights))) in
    check (Printf.sprintf "corresponding field relations of constructor %d preserve the exact aggregate shape and stored values" i)
      (closed_constructive theorem && Kernel.alpha_equal body expected)) related_laws;
  (* The converse, at an independent target. *)
  let target = Container.fresh_element ~name:"τ" certified in
  let reflections = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.constructor_reflects ~target prepared) in
  List.iteri (fun i theorem ->
    let variables,body = Syntax.strip_forall (conclusion theorem) in
    let relation = List.hd variables in
    let components = List.nth prepared.positions.shape.fields i in
    let lefts = List.take (List.length components) (List.tl variables)
    and rights = List.drop (List.length components + 1) variables in
    let consequences = List.map2 (fun (field : Container.t) (left,right) -> Container.related field.presentation relation left right)
        components (List.combine lefts rights) in
    let constructor = (List.nth prepared.positions.shape.source.constructors i).constant in
    let expected = Syntax.make_implication (Container.related c relation (Syntax.make_applications (constructor,lefts))
        (Syntax.make_applications (instantiate [target,to_type_variable c.parameter] constructor,rights)),
      Syntax.make_conjunctions consequences) in
    check (Printf.sprintf "matching constructors %d related at a fresh target relate every field" i)
      (closed_constructive theorem && Kernel.alpha_equal body expected)) reflections;
  let same,_ = Container_polynomial.constructor_relation_equations ~target prepared in
  List.iteri (fun i theorem ->
    let reflected = List.nth reflections i in
    let _,body = Syntax.strip_forall (conclusion theorem) and _,expected = Syntax.strip_forall (conclusion reflected) in
    let aggregate,components = Syntax.destruct_implication expected in
    check (Printf.sprintf "matching constructors %d are related at a fresh target exactly when their fields are" i)
      (closed_constructive theorem && Kernel.alpha_equal body (Syntax.make_equation (aggregate,components)))) same;
  let relation_type = Syntax.make_function_type (c.parameter,Syntax.make_function_type (c.parameter,prop_type)) in
  let lifts = List.map (List.map (fun (field : Container.t) ->
    let r = make_variable ("R",relation_type) in
    let x = make_variable ("x",field.presentation.value_type) and y = make_variable ("y",field.presentation.value_type) in
    Syntax.make_abstractions ([r;x;y],Syntax.make_equation (x,y)))) prepared.positions.shape.fields in
  let snapshot = Environment.snapshot environment in
  invalid_with "wrong public field lifts fail before declaring a relation"
    "container: a polynomial field relation has the wrong type or signature"
    (fun () -> Polynomials.relator environment ~name:(Generated_name.internal "invalid_related" name) prepared
      ~fields:(List.map (List.map (fun _ -> Syntax.truth_term)) lifts));
  check "invalid polynomial relators preserve the exact environment" (Environment.snapshot environment == snapshot);
  let relator = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Polynomials.relator environment ~name:(Generated_name.internal "related" name) prepared ~fields:lifts) in
  List.iteri (fun i theorem ->
    let variables,equation = Syntax.strip_forall (conclusion theorem) in
    let relation = List.hd variables and right = List.hd (List.rev variables) in
    let arguments = List.take (List.length variables - 2) (List.tl variables) in
    let constructor = (List.nth prepared.positions.shape.source.constructors i).constant in
    let others = List.mapi (fun j argument -> make_variable ("other_" ^ string_of_int j,type_of argument)) arguments in
    let conditions = List.map2 (fun lift (left,right) -> Syntax.make_applications (lift,[relation;left;right]))
        (List.nth lifts i) (List.combine arguments others) in
    let expected = Syntax.make_equation (Syntax.make_applications (relator.constant,
        [relation;Syntax.make_applications (constructor,arguments);right]),
      Syntax.make_iterated_exists (others,Syntax.make_conjunctions (Syntax.make_equation (right,Syntax.make_applications (constructor,others)) :: conditions))) in
    check (Printf.sprintf "the public relation equation of constructor %d uses the original constructor and exact supplied field lifts" i)
      (closed_constructive theorem && Kernel.alpha_equal equation expected)) relator.equations;
  let semantic_lifts = List.map (List.map (fun (field : Container.t) ->
    let r = make_variable ("R",relation_type) in
    let x = make_variable ("x",field.presentation.value_type) and y = make_variable ("y",field.presentation.value_type) in
    Syntax.make_abstractions ([r;x;y],Container.related field.presentation r x y))) prepared.positions.shape.fields in
  let semantic_relator = Polynomials.relator environment ~name:(Generated_name.internal "semantic_related" name) prepared ~fields:semantic_lifts in
  let proofs = List.map2 (List.map2 (fun (field : Container.t) lift ->
    let r = make_variable ("R",relation_type) in
    let x = make_variable ("x",field.presentation.value_type) and y = make_variable ("y",field.presentation.value_type) in
    let premise = Syntax.make_applications (lift,[r;x;y]) in
    Logic.generalise_list [r;x;y] (Logic.discharge premise (Conversion.beta_rule (Conversion.assumption premise))))) prepared.positions.shape.fields semantic_lifts in
  invalid_with "unrelated closed facts cannot certify public relation preservation"
    "container: a polynomial field relation proof has the wrong conclusion"
    (fun () -> Container_polynomial.relation_preserves (Environment.signature environment) prepared semantic_relator
      ~fields:(List.map (List.map (fun _ -> Logic.truth)) proofs));
  let preserved = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_polynomial.relation_preserves (Environment.signature environment) prepared semantic_relator ~fields:proofs) in
  let r = make_variable ("R",relation_type) and left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let expected = Syntax.make_iterated_forall ([r;left;right],Syntax.make_implication (
    Syntax.make_applications (semantic_relator.constant,[r;left;right]),Container.related c r left right)) in
  check "public polynomial relation preservation requires and reconstructs exact component certificates"
    (closed_constructive preserved && Kernel.alpha_equal (conclusion preserved) expected);
  let graph = make_variable ("graph",Syntax.make_function_type (c.position_type,Syntax.make_function_type (c.parameter,prop_type)))
  and f = make_variable ("f",Syntax.make_function_type (c.parameter,mapping.target_parameter)) in
  List.iteri (fun i injections -> List.iteri (fun j injection ->
    let proof = Container_graph.reindex_transport injection f graph in
    let expected = Syntax.make_equation (Container_graph.reindex injection (Container_graph.transport f graph),
      Container_graph.transport f (Container_graph.reindex injection graph)) in
    check (Printf.sprintf "restriction to constructor %d position %d commutes with element transport at the whole-graph level" i j)
      (Kernel.alpha_equal (conclusion proof) expected && closed_constructive (Logic.generalise_list [f;graph] proof))) injections)
    prepared.positions.branches;
  let fields = List.mapi (fun i fields -> List.mapi (fun j (field : Container.t) ->
    Container_layers.create environment ~name:(Generated_name.internal ("component_" ^ string_of_int i ^ "_" ^ string_of_int j) name)
      ~parameter:c.parameter field.presentation.value_type) fields)
      prepared.positions.shape.fields in
  let related_name = Ident.make ["public_polynomial_related_" ^ Digest.to_hex (Digest.string (Ident.to_string name))] in
  let assembled = Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
    Container_layers.polynomial environment ~name:(Generated_name.internal "assembled" name) ~related_name ~parameter:c.parameter
      prepared.positions.shape.source ~fields) in
  check "polynomial observation assembly retains actual constructors and checked component interfaces"
    (List.map (fun (constructor : Datatype.constructor) -> constructor.constant) prepared.positions.shape.source.constructors = assembled.constructors
     && List.length assembled.components = List.length (List.concat fields)
     && List.for_all closed_constructive (assembled.preserves :: assembled.map_equations)
     && Kernel.alpha_equal assembled.lifting (make_constant (Environment.signature environment) (Ident.to_string related_name,[])));
  let snapshot = Environment.snapshot environment in
  refused_by_kernel "late public relation declaration failure rolls back polynomial support"
    ("new_specification: constant " ^ Ident.to_string related_name ^ " is already declared") (fun () ->
      Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
        Container_layers.polynomial environment ~name:(Generated_name.internal "rollback_assembly" name) ~related_name ~parameter:c.parameter
          prepared.positions.shape.source ~fields));
  check "failed polynomial interface publication restores the exact environment" (Environment.snapshot environment == snapshot);
  let value = make_variable ("value",c.value_type) and entry = make_variable ("entry",c.parameter) in
  let unused = prepared.positions.unused in
  let statement = Syntax.make_iterated_forall ([value;entry],Syntax.make_negation (Syntax.make_applications (c.contents,[value;unused;entry]))) in
  let source = prepared.positions.shape.source in
  let law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Tactics.prove ~bound:(World.intuitionistic) statement Tactics.(repeat gen_tac >>
      strip_assume_tac (Logic.specialise value source.cases) >> assum_list (fun assumptions ->
        rewrite_tac (assumptions @ prepared.equations @ Datatype.distinct prepared.positions.datatype) >>
        Iprover.iprover ~depth:2 []))) in
  check "the unused polynomial position stores no value" (closed_constructive law)

let () =
  run "polynomial shape fields may use different certified functors" (fun () ->
    let parameter = make_type_variable "σ" in
    let optional = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data optional σ = Absent | Present σ")) in
    let prepared = Layers.prepare environment ~name:(Ident.of_string "optional_container") ~parameter optional in
    let optional = Layers.certify (Environment.signature environment) prepared in
    let identity = Container.identity (Environment.signature environment) ~unit:Unit_representation.unit_tm
        ~unit_unique:Unit_representation.unit_unique ~parameter in
    let nullary_shape = Polynomials.shape environment ~name:(Ident.of_string "nullary_shapes") ~parameter prepared.datatype
        ~fields:[[];[identity]] in
    check_equations nullary_shape;
    let nullary_positions = Polynomials.positions environment ~name:(Ident.of_string "nullary_positions") nullary_shape in
    check_positions nullary_positions;
    check_prepared (Polynomials.prepare environment ~name:(Ident.of_string "nullary_graphs") nullary_positions);
    let generic = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
        "data split α β = Single α | Both α β")) in
    let source = Datatype.instantiate [parameter,to_type_variable (make_type_variable "α");optional.presentation.value_type,to_type_variable (make_type_variable "β")] generic in
    let shape = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      Polynomials.shape environment ~name:(Ident.of_string "different_shapes") ~parameter source
        ~fields:[[identity];[identity;optional]]) in
    check_equations shape;
    let positions = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
      Polynomials.positions environment ~name:(Ident.of_string "different_positions") shape) in
    check_positions positions;
    check_prepared (Polynomials.prepare environment ~name:(Ident.of_string "different_graphs") positions);
    check "polynomial position types do not depend on the live element type"
      (not (List.exists (type_equal parameter) (type_variables positions.datatype.ty)));
    check "polynomial shapes are independent of the live element type"
      (not (List.exists (type_equal parameter) (type_variables shape.datatype.ty)));
    let captured = Container.constant (Environment.signature environment) ~position_type:(type_of Unit_representation.unit_tm)
        ~parameter (make_type_variable "κ") |> Container.instantiate [parameter,to_type_variable (make_type_variable "κ")] in
    let snapshot = Environment.snapshot environment in
    refused_with "raw field instantiation cannot introduce live-dependent finite shapes"
      "container: shapes and positions cannot depend on the live parameter"
      (fun () -> Polynomials.shape environment ~name:(Ident.of_string "captured_finite_shapes") ~parameter source
        ~fields:[[captured];[identity;optional]]);
    check "live-dependent finite field shapes reject before declarations" (Environment.snapshot environment == snapshot);
    let snapshot = Environment.snapshot environment in
    invalid_with "wrong component carriers are rejected before declaring support"
      "container: a polynomial field has the wrong carrier or live parameter"
      (fun () -> Polynomials.shape environment ~name:(Ident.of_string "invalid_shapes") ~parameter source
        ~fields:[[identity];[optional;identity]]);
    check "invalid polynomial interfaces restore the exact environment" (Environment.snapshot environment == snapshot);
    let empty = Environment.declare environment (fun signature -> Subtype.define signature {
      Subtype_spec.name=Ident.of_string "empty_field";representation=Ident.of_string "represent_empty_field";
      parameters=[];predicate=make_abstraction (make_variable ("p",prop_type),Syntax.falsity_term)}) in
    let fixed = Container.constant (Environment.signature environment) ~position_type:(type_of Unit_representation.unit_tm)
        ~parameter empty.ty in
    let source = Datatype.instantiate [parameter,to_type_variable (make_type_variable "α");empty.ty,to_type_variable (make_type_variable "β")] generic in
    let shape = Polynomials.shape environment ~name:(Ident.of_string "empty_fixed_shapes") ~parameter source
        ~fields:[[identity];[identity;fixed]] in
    check_equations shape;
    let positions = Polynomials.positions environment ~name:(Ident.of_string "empty_fixed_positions") shape in
    check_positions positions;
    check_prepared (Polynomials.prepare environment ~name:(Ident.of_string "empty_fixed_graphs") positions);
    check "fixed empty fields remain exactly present in the shape carrier"
      (List.exists (type_equal empty.ty) (snd (Syntax.destruct_type shape.datatype.ty))));
  finish ()
