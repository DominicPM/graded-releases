(* Checked graphs for substitution of certified observation functors. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Tuple = (val bootstrap.tuple)
module Layers = Container_datatype.Make (Package) (Unit_representation)
module Observations = Container_layer.Make (Package) (Unit_representation) (Tuple)

let identity parameter = Container.identity (Environment.signature environment)
    ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter

let rec public_constants term =
  if Syntax.is_constant term then not (Generated_name.is_internal (fst (Syntax.destruct_constant term)))
  else if Syntax.is_application term then let f,x = Syntax.destruct_application term in public_constants f && public_constants x
  else if Syntax.is_abstraction term then public_constants (snd (Syntax.destruct_abstraction term))
  else true

let mapping_terms prepared (mapping : Container_map.t) law =
  let a = prepared.Container_composition.outer.Container.presentation
  and b = prepared.inner.Container.presentation in
  let variables,_ = Syntax.strip_forall (conclusion law) in
  let f,value = match variables with [f;value] -> f,value | _ -> assert false in
  let _,target = Syntax.destruct_function_type (type_of f) in
  let target_inner = substitute_types [target,to_type_variable b.parameter] b.value_type in
  let inner_map = make_application (instantiate [target,to_type_variable mapping.target_parameter] mapping.constant,f) in
  let outer = prepared.outer_mapping in
  let mapped = Syntax.make_applications (instantiate [b.value_type,to_type_variable a.parameter;target_inner,to_type_variable outer.target_parameter]
      outer.constant,[inner_map;value]) in
  f,value,target,mapped

let check_mapping_shape prepared (mapping : Container_map.t) =
  let b = prepared.Container_composition.inner.Container.presentation in
  let law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_composition.mapping_shape prepared ~inner:mapping) in
  let f,value,target,mapped = mapping_terms prepared mapping law in
  let source,_ = Syntax.destruct_function_type (type_of f) in
  let _,body = Syntax.strip_forall (conclusion law) in
  let expected = Syntax.make_equation (make_application (instantiate [target,to_type_variable b.parameter] prepared.presentation.shape,mapped),
      make_application (prepared.presentation.shape,value)) in
  let normalize = Conversion.then_conversion Conversion.beta_normalise_conversion Matching.eta_conversion in
  check "shape law states exactly shape (outer_map (inner_map f) value) = shape value"
    (type_equal source b.parameter && not (type_equal source target)
     && Kernel.alpha_equal (Syntax.right_side (conclusion (normalize body))) (Syntax.right_side (conclusion (normalize expected))));
  check "componentwise mapping preserves the composite shape constructively" (closed_constructive law)

let check_mapping_contents prepared (mapping : Container_map.t) =
  let law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
    Container_composition.mapping_contents ~tuple:(module Tuple) prepared ~inner:mapping) in
  let b = prepared.Container_composition.inner.Container.presentation in
  let f,value,target,mapped = mapping_terms prepared mapping law in
  let _,body = Syntax.strip_forall (conclusion law) in
  let expected = Syntax.make_equation (make_application (instantiate [target,to_type_variable b.parameter] prepared.presentation.contents,mapped),
      Container_graph.transport f (make_application (prepared.presentation.contents,value))) in
  check "the content law states exactly transport of the original composite graph" (Kernel.alpha_equal body expected);
  check "componentwise mapping has a closed constructive exact composite graph equation"
    (closed_constructive law)

(* Both directions, at the inner parameter and heterogeneously at another
   target. *)
let check_relation_preserves prepared =
  let b = prepared.Container_composition.inner.Container.presentation in
  List.iter (fun target ->
      let law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.relation_preserves ~tuple:(module Tuple) ?target prepared) in
      let variables,body = Syntax.strip_forall (conclusion law) in
      let relation,left,right = match variables with [relation;left;right] -> relation,left,right | _ -> assert false in
      let a = prepared.outer.Container.presentation in
      let target_inner = match target with
        | Some target -> substitute_types [target,to_type_variable b.parameter] b.value_type
        | None -> b.value_type in
      let outer = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer in
      let outer_target = Container.instantiate [target_inner,to_type_variable a.parameter] prepared.outer in
      let x = make_variable ("x",b.value_type) and y = make_variable ("y",target_inner) in
      let inner_relation = Syntax.make_abstractions ([x;y],Container.related b relation x y) in
      let nested = Container.related_between outer.presentation outer_target.presentation inner_relation left right
      and composite = Container.related prepared.presentation relation left right in
      let expected = Syntax.make_implication (nested,composite) in
      let converse = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.relation_reflects ~tuple:(module Tuple) ?target prepared) in
      let reflected = Syntax.make_iterated_forall ([relation;left;right],Syntax.make_implication (composite,nested)) in
      check "the converse states the composite relation implies exactly the nested lifting"
        (Kernel.alpha_equal (conclusion converse) reflected && closed_constructive converse);
      check "relation theorem states nested lifting implies exactly the composite relation"
        (Kernel.alpha_equal body expected && closed_constructive law
         && type_equal (type_of right) (match target with
           | Some target -> substitute_types [target,to_type_variable b.parameter] (type_of left)
           | None -> type_of left)))
    [ None; Some (make_type_variable "related_target") ]

let () =
  run "opaque disabled graphs retain empty-capable phantom indices" (fun () ->
      let parameter = make_type_variable "source" and position = make_type_variable "possibly_empty_index" in
      let base = Container.constant (Environment.signature environment) ~position_type:position
          ~parameter (make_type_variable "fixed") in
      let opaque name term =
        let definition = Environment.declare environment (fun signature ->
            new_basic_definition signature (Syntax.make_equation (make_variable (name,type_of term),term))) in
        make_constant (Environment.signature environment) (name,[]),definition in
      let contents,contents_definition = opaque "opaque_constant_contents" base.presentation.contents
      and enabled,enabled_definition = opaque "opaque_constant_enabled" base.presentation.enabled in
      let presentation = {base.presentation with contents;enabled} in
      let prepared = Container.prepare (Environment.signature environment) presentation in
      let admissibility,representation = Container.obligations prepared in
      let normalize = Rewrite.pure_rewrite_conversion [contents_definition;enabled_definition] in
      let reconstruct expected theorem = equality_modus_ponens (Conversion.sym (normalize expected)) (Conversion.conversion_rule normalize theorem) in
      let container = Container.certify (Environment.signature environment) prepared
          (reconstruct admissibility base.admissibility) (reconstruct representation base.representation) in
      let mapping,laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          let mapping = Container_map.define environment ~name:(Ident.of_string "opaque_constant_map") container in
          mapping,[Container_map.constant_equation mapping;Container_map.identity_law container mapping;
            Container_map.composition_law container mapping]) in
      let expected = Syntax.make_function_type (Syntax.make_function_type (parameter,mapping.target_parameter),
          Syntax.make_function_type (presentation.value_type,presentation.value_type)) in
      check "opaque phantom-index maps retain the exact public operation type"
        (type_equal (type_of mapping.constant) expected && free_variables mapping.constant = []);
      check "opaque computation and both functor laws are closed constructive certificates"
        (List.for_all closed_constructive (mapping.computation :: laws));
      let checked = Container_map.certify (Environment.signature environment) container
          ~target_parameter:mapping.target_parameter ~constant:mapping.constant ~computation:mapping.computation in
      let canonical = Conversion.then_conversion Conversion.beta_normalise_conversion Matching.eta_conversion in
      check "the applied operation retains the exact checked computation interface"
        (same_theorem (Conversion.conversion_rule canonical mapping.computation) (Conversion.conversion_rule canonical checked.computation));
      check "opaque phantom indices are retained by an applied map operation"
        (not (Syntax.is_constant mapping.constant));
      let composed = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          let prepared = Container_composition.prepare ~tuple:(module Tuple) (Environment.signature environment)
              ~outer:container ~mapping ~inner:(identity (make_type_variable "inner_live")) in
          Container_composition.certify ~tuple:(module Tuple) (Environment.signature environment) prepared) in
      check "composition preserves applied phantom-index maps and proves both exact certificates"
        (closed_constructive composed.admissibility && closed_constructive composed.representation
         && type_equal composed.presentation.position_type
              (Tuple.product_type position (type_of Unit_representation.unit_tm)));
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name=Ident.of_string "empty_map_index";
            representation=Ident.of_string "represent_empty_map_index";parameters=[];
            predicate=make_abstraction (make_variable ("p",prop_type),Syntax.falsity_term) }) in
      check "the same computation and functor laws instantiate at a genuinely empty index"
        (List.for_all (fun theorem -> closed_constructive (instantiate_type_variables [empty.ty,to_type_variable position] theorem))
           (mapping.computation :: laws));
      let indexed = Container.instantiate [make_type_variable "γ",to_type_variable position] container in
      let law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          let mapping = Container_map.define environment ~name:(Ident.of_string "opaque_gamma_index_map") indexed in
          Container_map.composition_law indexed mapping) in
      let variables,_ = Syntax.strip_forall (conclusion law) in
      let _,target = Syntax.destruct_function_type (type_of (List.nth variables 1)) in
      check "the final composition target is independent of fixed empty-capable index types"
        (not (Syntax.type_member target (type_variables indexed.presentation.position_type)) && closed_constructive law));
  run "composite identity graphs are constructively admissible" (fun () ->
      let alpha = make_type_variable "α" and outer_parameter = make_type_variable "ξ" in
      let outer = identity outer_parameter and inner = identity alpha in
      let mapping = Container_map.define environment ~name:(Ident.of_string "outer_identity_map") outer in
      let supplied = Container_map.certify (Environment.signature environment) outer
          ~target_parameter:mapping.target_parameter ~constant:mapping.constant ~computation:mapping.computation in
      check "supplied identity maps certify lambda-defined observation graphs"
        (term_equal supplied.constant mapping.constant && closed_constructive supplied.computation);
      check "canonical identity maps satisfy the generic identity and composition laws"
        (closed_constructive (Container_map.identity_law outer mapping)
         && closed_constructive (Container_map.composition_law outer mapping));
      let prepared = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.prepare ~tuple:(module Tuple) (Environment.signature environment) ~outer ~mapping ~inner) in
      check "composition retains the inner live value type" (type_equal prepared.presentation.value_type alpha);
      check "composite admissibility is closed and constructive" (closed_constructive prepared.admissibility);
      check "relation lifting is constructively monotone without inhabited elements"
        (closed_constructive (Container.related_mono prepared.presentation));
      let inclusion = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container.realisation_from_inclusion prepared.presentation prepared.admissibility) in
      check "composite graph inclusion determines exact realisation without recursive datatypes"
        (closed_constructive inclusion);
      let fixed = Container.constant (Environment.signature environment) ~position_type:(make_type_variable "ι")
          ~parameter:alpha (make_type_variable "κ") in
      let inclusion = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container.realisation_from_inclusion fixed.presentation fixed.admissibility) in
      check "graph inclusion needs no fixed value or position inhabitance" (closed_constructive inclusion);
      check_relation_preserves prepared;
      check "identity reconstruction transports lambda-defined shapes"
        (closed_constructive (Container_composition.reconstruction_shape ~tuple:(module Tuple) prepared));
      check "identity reconstruction transports lambda-defined content graphs"
        (closed_constructive (Container_composition.reconstruction_contents ~tuple:(module Tuple) prepared));
      check "identity source fibres compute through lambda-defined observations"
        (closed_constructive (Container_composition.source_fibres ~tuple:(module Tuple) prepared));
      check "identity reconstruction is complete for lambda-defined graphs"
        (closed_constructive (Container_composition.reconstruction_complete ~tuple:(module Tuple) prepared));
      let certified = Container_composition.certify ~tuple:(module Tuple) (Environment.signature environment) prepared in
      check "composite identity representation is certified constructively" (closed_constructive certified.representation));
  run "finite layers compose their enabled content graphs" (fun () ->
      let layer = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data optional σ = Absent | Present σ")) in
      let outer_parameter = make_type_variable "ξ" and alpha = make_type_variable "α" in
      let layer_at parameter = Datatype.instantiate [parameter,to_type_variable (make_type_variable "σ")] layer in
      let outer_layer = Layers.prepare environment ~name:(Ident.of_string "outer_optional")
          ~parameter:outer_parameter (layer_at outer_parameter) in
      let outer = Layers.certify (Environment.signature environment) outer_layer in
      let inner_layer = Layers.prepare environment ~name:(Ident.of_string "inner_optional")
          ~parameter:alpha (layer_at alpha) in
      let inner = Layers.certify (Environment.signature environment) inner_layer in
      let mapping = Container_map.define environment ~name:(Ident.of_string "outer_optional_map") outer in
      let inner_mapping = Container_map.define environment ~name:(Ident.of_string "inner_optional_map") inner in
      let prepared = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.prepare ~tuple:(module Tuple) (Environment.signature environment) ~outer ~mapping ~inner) in
      let expected = Kernel.substitute_types [inner.presentation.value_type,to_type_variable outer_parameter] outer.presentation.value_type in
      check "the composite value type is the substituted outer functor" (type_equal prepared.presentation.value_type expected);
      check "nested optional graph admissibility is closed and constructive" (closed_constructive prepared.admissibility);
      check_mapping_shape prepared inner_mapping;
      check_mapping_contents prepared inner_mapping;
      check_relation_preserves prepared;
      let fibres = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.fibre_realisation ~tuple:(module Tuple) prepared) in
      check "enabled outer fibres have closed constructive unique realisations" (closed_constructive fibres);
      let outer_realisation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.outer_realisation ~tuple:(module Tuple) prepared) in
      let reconstructed_shape = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.reconstruction_shape ~tuple:(module Tuple) prepared) in
      check "outer reconstruction preserves the complete composite shape" (closed_constructive reconstructed_shape);
      let reconstructed_contents = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.reconstruction_contents ~tuple:(module Tuple) prepared) in
      check "outer reconstruction preserves the complete composite content graph" (closed_constructive reconstructed_contents);
      let source_fibres = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.source_fibres ~tuple:(module Tuple) prepared) in
      check "actual source fibres have exact shape and restricted graph" (closed_constructive source_fibres);
      let complete = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.reconstruction_complete ~tuple:(module Tuple) prepared) in
      check "composite observations recover the exact outer representation" (closed_constructive complete);
      let certified = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.certify ~tuple:(module Tuple) (Environment.signature environment) prepared) in
      let _,expected_representation = Container.obligations prepared.obligations in
      check "composite representation is exact, closed and constructive"
        (closed_constructive certified.representation && Kernel.alpha_equal (conclusion certified.representation) expected_representation);
      let deeper = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.prepare ~tuple:(module Tuple) (Environment.signature environment)
            ~outer ~mapping ~inner:certified) in
      let deeper_goal,_ = Container.obligations deeper.obligations in
      check "three finite layers reconstruct exact closed constructive admissibility"
        (closed_constructive deeper.admissibility && Kernel.alpha_equal (conclusion deeper.admissibility) deeper_goal);
      let derived_map = Container_map.define environment ~name:(Ident.of_string "nested_optional_map") certified in
      check "the composite certificate supports actual derived maps" (closed_constructive derived_map.computation);
      let equation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.mapping_equation ~tuple:(module Tuple) prepared ~container:certified
          ~mapping:derived_map ~inner:inner_mapping) in
      let f,value,target,candidate = mapping_terms prepared inner_mapping equation in
      let _,body = Syntax.strip_forall (conclusion equation) in
      let expected = Syntax.make_equation (Syntax.make_applications (instantiate [target,to_type_variable derived_map.target_parameter]
          derived_map.constant,[f;value]),candidate) in
      check "the composite map is exactly the composition of the checked component maps"
        (closed_constructive equation && Kernel.alpha_equal body expected);
      let identity = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_map.identity_law certified derived_map) in
      let composition = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_map.composition_law certified derived_map) in
      check "derived composite maps preserve identity" (closed_constructive identity);
      check "derived composite maps preserve composition at independent types" (closed_constructive composition);
      check "enabled fibres assemble into a closed constructive unique outer value"
        (closed_constructive outer_realisation);
      let variables,body = Syntax.strip_forall (conclusion outer_realisation) in
      let condition,unique = Syntax.destruct_implication body in
      let candidate,_ = Syntax.destruct_unique_exists unique in
      check "outer realisation quantifies the entire composite shape and graph"
        (match variables with [shape;graph] ->
          Kernel.alpha_equal condition (Container.admissible prepared.presentation shape graph)
          && type_equal (type_of candidate) prepared.presentation.value_type | _ -> false);
      let same_parameter = Container_composition.prepare ~tuple:(module Tuple)
          (Environment.signature environment) ~outer:inner
          ~mapping:(Container_map.define environment ~name:(Ident.of_string "same_parameter_optional_map") inner) ~inner in
      check "composition keeps source and live parameters independent by role"
        (closed_constructive same_parameter.admissibility);
      check_mapping_shape same_parameter inner_mapping;
      check_mapping_contents same_parameter inner_mapping;
      check_relation_preserves same_parameter;
      check "shared parameter roles preserve unique outer reassembly"
        (closed_constructive (Container_composition.outer_realisation ~tuple:(module Tuple) same_parameter));
      let fixed = Container.constant (Environment.signature environment) ~position_type:prop_type
          ~parameter:alpha (make_type_variable "possibly_empty") in
      let fixed_composition = Container_composition.prepare ~tuple:(module Tuple)
          (Environment.signature environment) ~outer ~mapping ~inner:fixed in
      let fixed_inner_map = Container_map.define environment ~name:(Ident.of_string "fixed_inner_map") fixed in
      check_mapping_shape fixed_composition fixed_inner_map;
      check_mapping_contents fixed_composition fixed_inner_map;
      check_relation_preserves fixed_composition;
      check "disabled inner graphs require no fixed-field inhabitant"
        (closed_constructive fixed_composition.admissibility);
      check "fixed empty-capable fibres are realised without default values"
        (closed_constructive (Container_composition.fibre_realisation ~tuple:(module Tuple) fixed_composition));
      check "empty-capable fixed fibres reassemble into an outer value constructively"
        (closed_constructive (Container_composition.outer_realisation ~tuple:(module Tuple) fixed_composition));
      check "fixed-field reconstruction preserves composite shapes"
        (closed_constructive (Container_composition.reconstruction_shape ~tuple:(module Tuple) fixed_composition));
      check "fixed-field reconstruction preserves disabled contents"
        (closed_constructive (Container_composition.reconstruction_contents ~tuple:(module Tuple) fixed_composition));
      check "fixed-field source fibres retain their empty content graph"
        (closed_constructive (Container_composition.source_fibres ~tuple:(module Tuple) fixed_composition));
      check "empty-capable fixed-field reconstruction is complete"
        (closed_constructive (Container_composition.reconstruction_complete ~tuple:(module Tuple) fixed_composition));
      let fixed_certified = Container_composition.certify ~tuple:(module Tuple) (Environment.signature environment) fixed_composition in
      check "empty-capable fixed-field composition has a full constructive certificate"
        (closed_constructive fixed_certified.representation);
      let fixed_mapping = Container_map.define environment ~name:(Ident.of_string "fixed_composite_map") fixed_certified in
      let fixed_equation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.mapping_equation ~tuple:(module Tuple) fixed_composition ~container:fixed_certified
          ~mapping:fixed_mapping ~inner:fixed_inner_map) in
      check "composed map equations preserve empty-capable fixed fields without defaults"
        (closed_constructive fixed_equation);
      let fixed_laws = [Container_map.identity_law fixed_certified fixed_mapping;
                        Container_map.composition_law fixed_certified fixed_mapping] in
      check "fixed empty-capable fields satisfy both generic functor laws" (List.for_all closed_constructive fixed_laws));
  run "function containers compose over empty-capable index types" (fun () ->
      let layer = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data indexed_optional σ = IndexedAbsent | IndexedPresent σ")) in
      let outer_parameter = make_type_variable "outer" and alpha = make_type_variable "inner" in
      let inner_layer = Layers.prepare environment ~name:(Ident.of_string "indexed_optional_layer")
          ~parameter:alpha (Datatype.instantiate [alpha,to_type_variable (make_type_variable "σ")] layer) in
      let inner = Layers.certify (Environment.signature environment) inner_layer in
      let outer = Container_function.make ~tuple:(module Tuple) (Environment.signature environment)
          ~domain:(make_type_variable "possibly_empty_index") (identity outer_parameter) in
      let mapping = Container_map.define environment ~name:(Ident.of_string "function_outer_map") outer in
      let prepared = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.prepare ~tuple:(module Tuple) (Environment.signature environment) ~outer ~mapping ~inner) in
      let expected,_ = Container.obligations prepared.obligations in
      check "indexed composition proves exactly the closed constructive admissibility obligation"
        (closed_constructive prepared.admissibility && Kernel.alpha_equal (conclusion prepared.admissibility) expected);
      let inner_map = Container_map.define environment ~name:(Ident.of_string "indexed_inner_map") inner in
      check_mapping_shape prepared inner_map;
      check_mapping_contents prepared inner_map;
      check_relation_preserves prepared;
      let certified = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_composition.certify ~tuple:(module Tuple) (Environment.signature environment) prepared) in
      let _,expected = Container.obligations prepared.obligations in
      check "indexed composition proves exactly the closed constructive representation obligation"
        (closed_constructive certified.representation && Kernel.alpha_equal (conclusion certified.representation) expected));
  run "map targets remain independent of fixed empty-capable position types" (fun () ->
      let parameter = make_type_variable "σ" and position = make_type_variable "β" and target = make_type_variable "τ" in
      let container = Container.constant (Environment.signature environment) ~position_type:position
          ~parameter (make_type_variable "κ") in
      let mapping,laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        let mapping = Container_map.define environment ~name:(Ident.of_string "fixed_position_map") container in
        mapping,[Container_map.identity_law container mapping;Container_map.composition_law container mapping]) in
      let _,law = Logic.specialise_all_variables [] (instantiate_type_variables [target,to_type_variable mapping.target_parameter] mapping.computation) in
      let graph = Syntax.left_side (conclusion (Logic.right_conjunct law)) in
      let specialised_position,_ = Syntax.destruct_function_type (type_of graph) in
      check "specialising the map target preserves its original fixed position type"
        (type_equal specialised_position position && not (type_equal mapping.target_parameter position));
      check "fixed-position maps have closed constructive computation and generic functor laws"
        (List.for_all closed_constructive (mapping.computation :: laws));
      let certified = Container_map.certify (Environment.signature environment) container
          ~target_parameter:mapping.target_parameter ~constant:mapping.constant ~computation:mapping.computation in
      check "derived fixed-position maps retain their exact checked computation interface"
        (closed_constructive certified.computation);
      invalid_with "supplied maps reject target aliases of their fixed position type"
        "container: a supplied map needs an independent target type variable"
        (fun () -> Container_map.certify (Environment.signature environment) container ~target_parameter:position
          ~constant:(instantiate [position,to_type_variable mapping.target_parameter] mapping.constant)
          ~computation:(instantiate_type_variables [position,to_type_variable mapping.target_parameter] mapping.computation)));
  run "fixed-domain function container maps satisfy generic functor laws" (fun () ->
      let alpha = make_type_variable "α" and index = make_type_variable "possibly_empty_index" in
      let container = Container_function.make ~tuple:(module Tuple) (Environment.signature environment)
          ~domain:index (identity alpha) in
      let mapping = Container_map.define environment ~name:(Ident.of_string "indexed_container_map") container in
      let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        [Container_map.identity_law container mapping;Container_map.composition_law container mapping]) in
      check "empty-capable function domains preserve identity and composition" (List.for_all closed_constructive laws));
  run "source-facing observation interfaces compose finite certified layers" (fun () ->
      let alpha = make_type_variable "live" and outer_parameter = make_type_variable "outer_live" in
      let result parameter = make_type (Environment.signature environment) ("optional",[parameter]) in
      let outer = Observations.create environment ~name:(Ident.of_string "public_outer")
          ~parameter:outer_parameter (result outer_parameter)
      and inner = Observations.create environment ~name:(Ident.of_string "public_inner")
          ~parameter:alpha (result alpha) in
      let composite = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Observations.compose environment ~name:(Ident.of_string "public_composite") outer inner) in
      check "composed source-facing interfaces remain closed constructive"
        (List.for_all closed_constructive
          (composite.container.representation :: composite.mapping.computation :: composite.preserves :: composite.map_equations));
      check "composition retains only the live inner mapping as a component"
        (match composite.components with [component] -> type_equal component.container.presentation.value_type inner.container.presentation.value_type | _ -> false);
      check "nested relation lifting exposes only public constructors and logical operations"
        (public_constants composite.lifting);
      check "composite root maps stay abstract during certified graph reconstruction"
        (List.is_empty composite.unfold_rules);
      let target = make_type_variable "new_element" in
      let f = make_variable ("f",Syntax.make_function_type (alpha,target)) and x = make_variable ("x",alpha) in
      let datatype = Datatype.datatype environment (Ident.of_string "optional") in
      let constructor = (List.nth datatype.constructors 1).constant in
      let present parameter = instantiate [parameter,to_type_variable (make_type_variable "σ")] constructor in
      let source = make_application (present inner.container.presentation.value_type,make_application (present alpha,x)) in
      let target_inner = substitute_types [target,to_type_variable alpha] inner.container.presentation.value_type in
      let expected = make_application (present target_inner,make_application (present target,make_application (f,x))) in
      let mapped = Syntax.make_applications (instantiate [target,to_type_variable composite.mapping.target_parameter] composite.mapping.constant,[f;source]) in
      let computed = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Rewrite.pure_rewrite_conversion composite.map_equations mapped) in
      check "nested constructor maps change both layers to the independent target type"
        (Kernel.alpha_equal (Syntax.right_side (conclusion computed)) expected
         && closed_constructive (Logic.generalise_list [f;x] computed)));
  run "graph transport treats deeply nested representations abstractly" (fun () ->
      let alpha = make_type_variable "source" and beta = make_type_variable "intermediate" and gamma = make_type_variable "target" in
      let position = make_variable ("position",prop_type) and child = make_variable ("child",alpha) in
      let witnesses = List.init 20 (fun i -> make_variable ("witness_" ^ string_of_int i,alpha)) in
      let chain = List.map2 (fun left right -> Syntax.make_equation (left,right))
          (child :: List.filteri (fun i _ -> i < 19) witnesses) witnesses in
      let graph = Syntax.make_abstractions ([position;child],Syntax.make_iterated_exists (witnesses,Syntax.make_conjunctions chain)) in
      let f = make_variable ("f",Syntax.make_function_type (alpha,beta)) and g = make_variable ("g",Syntax.make_function_type (beta,gamma)) in
      let laws = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        [Container_graph.identity graph;Logic.generalise_list [f;g] (Container_graph.composition f g graph)]) in
      check "deep graph transport has closed constructive laws without intermediate inhabitants"
        (List.for_all closed_constructive laws));
  run "graph substitution commutes with outer and inner transport" (fun () ->
      let alpha = make_type_variable "α" and beta = make_type_variable "β" and gamma = make_type_variable "γ" in
      let p = make_type_variable "possibly_empty_outer" and q = make_type_variable "possibly_empty_inner" in
      let outer = make_variable ("outer",Syntax.make_function_type (p,Syntax.make_function_type (alpha,prop_type))) in
      let inner = make_variable ("inner",Syntax.make_function_type (beta,Syntax.make_function_type (q,Syntax.make_function_type (gamma,prop_type)))) in
      let f = make_variable ("f",Syntax.make_function_type (alpha,beta)) in
      let outer_law = Logic.generalise_list [outer;inner;f] (Container_graph.transport_outer f outer inner) in
      let inner = make_variable ("inner",Syntax.make_function_type (alpha,Syntax.make_function_type (q,Syntax.make_function_type (beta,prop_type)))) in
      let f = make_variable ("f",Syntax.make_function_type (beta,gamma)) in
      let inner_law = Logic.generalise_list [outer;inner;f] (Container_graph.transport_inner f outer inner) in
      check "both graph-substitution laws are closed constructive proofs at empty-capable types"
        (List.for_all closed_constructive [outer_law;inner_law]));
  run "graph transport congruence preserves exactly the enabled domain" (fun () ->
      let p = make_type_variable "possibly_empty_position" and a = make_type_variable "source"
      and b = make_type_variable "other_source" and c = make_type_variable "target" in
      let left = make_variable ("left",Syntax.make_function_type (p,Syntax.make_function_type (a,prop_type)))
      and right = make_variable ("right",Syntax.make_function_type (p,Syntax.make_function_type (b,prop_type))) in
      let f = make_variable ("f",Syntax.make_function_type (a,c)) and g = make_variable ("g",Syntax.make_function_type (b,c)) in
      let theorem = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Logic.generalise_list [left;right;f;g] (Container_graph.congruent_transport f left g right)) in
      check "transport congruence is closed constructive without totality or inhabitants"
        (closed_constructive theorem));
  finish ()
