[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

module Make (D : Datatype.Package) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  module Layers = Container_layer.Make (D) (Unit) (Tuple)
  module Trees = Final_tree.Make (D)

  let define environment (presentation : Codata_spec.t) = Environment.transaction environment (fun () ->
    let parameter = List.find_map (fun (observation : Codata_spec.observation) -> Codata_spec.nested_parameter observation.result) presentation.observations |> Internal_error.expected "the nested observation's parameter" in
    if not (is_type_variable parameter) then Refusal.refuse "codata: the recursive layer parameter must be a type variable";
    let parameters = List.map make_type_variable presentation.parameters in
    if type_member parameter parameters then Refusal.refuse "codata: the recursive layer parameter must be fresh";
    let check_type ?(nested=false) ty =
      if not (Signature.admits_type (Environment.signature environment) ty) then
        Refusal.refuse "codata: a field type belongs to another signature";
      if not (List.for_all (fun tv -> (nested && type_equal tv parameter) || type_member tv parameters) (type_variables ty)) then
        Refusal.refuse "codata: a field mentions an undeclared type parameter" in
    List.iter (fun (observation : Codata_spec.observation) -> match observation.result with
      | Value ty -> check_type ty
      | Recursive domains -> List.iter (check_type ~nested:false) domains
      | Nested {parameter=live;body} ->
          if not (type_equal live parameter) then Refusal.refuse "codata: observation layers must share one live parameter";
          check_type ~nested:true body) presentation.observations;
    let generated role = Generated_name.internal role presentation.name in
    (* Each observation's layer is that of its result type, with the
       continuation standing for the live parameter. *)
    let layers = List.mapi (fun i (observation : Codata_spec.observation) ->
        let interface_name = Ident.make (Ident.components presentation.name @ [Ident.basename observation.name]) in
        let body = match observation.result with
          | Value ty -> ty
          | Recursive domains -> List.fold_right (fun domain range -> make_function_type (domain,range)) domains parameter
          | Nested {body;_} -> body in
        Layers.create environment ~name:(generated ("observation_" ^ string_of_int i)) ~interface_name ~parameter body)
        presentation.observations in
    let aggregate = Layers.combine environment ~name:(generated "observations") layers in
    let container = aggregate.container and mapping = aggregate.mapping in
    let tree = Trees.create environment ~name:presentation.name ~parameters:presentation.parameters container in
    let corecursor = Final_corec.define environment
        ~name:(Generated_name.sibling "unfold" presentation.name) tree container in
    let count = List.length layers in
    let value = make_variable ("value",tree.subtype.ty) in
    let observer_laws = List.mapi (fun i (observation : Codata_spec.observation) ->
      let body = Tuple.project count i (make_application (tree.out,value)) in
      Environment.declare environment (fun signature -> new_basic_definition signature
        (make_equation (make_variable (Ident.to_string observation.name,make_function_type (tree.subtype.ty,type_of body)),make_abstraction (value,body)))))
        presentation.observations in
    let observers = List.map (fun law -> left_side (conclusion law)) observer_laws in
    let observer_rules = List.map (fun law -> generalise value (beta_rule (apply_to_theorem law value))) observer_laws in
    let coalgebra_type,_ = destruct_function_type (type_of corecursor.constant) in
    let coalgebra = make_variable ("step",coalgebra_type) and state = make_variable ("state",corecursor.state_type) in
    let unfold = make_application (corecursor.constant,coalgebra) in
    let left = make_application (tree.out,make_application (unfold,state)) in
    let map = instantiate [corecursor.state_type,to_type_variable parameter;tree.subtype.ty,to_type_variable mapping.target_parameter] mapping.constant in
    let right = make_applications (map,[unfold;make_application (coalgebra,state)]) in
    let map_law = instantiate_type_variables [corecursor.state_type,to_type_variable parameter;tree.subtype.ty,to_type_variable mapping.target_parameter] mapping.computation in
    let map_shape,map_contents = conjunct_pair (specialise_list [unfold;make_application (coalgebra,state)] map_law) in
    let out_shape,out_contents = conjunct_pair (specialise_list [coalgebra;state] corecursor.computation) in
    (* Function containers expose lambda-defined shapes and contents. The
       corecursor's extensional law also eta-contracts its graph, whereas a
       map's specified graph may still contain beta-redexes. Compare the
       checked computation laws in one normal form before composing them. *)
    let normalize = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion [Schemas.eta_ax]) in
    let equal out mapped = transitivity (conversion_rule normalize out) (sym (conversion_rule normalize mapped)) in
    let shape_equal = equal out_shape map_shape and contents_equal = equal out_contents map_contents in
    let target = Container.instantiate [tree.subtype.ty,to_type_variable parameter] container in
    let separation = specialise_list [left;right] (Container.separating target) in
    let premise,_ = destruct_implication (conclusion separation) in
    let properties = equality_modus_ponens (sym (normalize premise)) (conversion_rule normalize (conj shape_equal contents_equal)) in
    let equation = modus_ponens separation properties in
    let map_rules = List.map (instantiate_type_variables [corecursor.state_type,to_type_variable parameter;tree.subtype.ty,to_type_variable mapping.target_parameter])
        (aggregate.tuple_equations @ List.concat_map (fun (layer : Container_layer.t) -> layer.unfold_rules) layers) in
    let unfold_simps = List.mapi (fun i (observation : Codata_spec.observation) ->
      let output = make_variable ("layer",type_of left) in
      let projected = apply_to_term (make_abstraction (output,Tuple.project count i output)) equation |> beta_rule in
      let folded = transitivity (specialise (make_application (unfold,state)) (Internal_error.nth observer_rules i)) projected in
      let domains = match observation.result with Recursive domains -> domains | Value _ | Nested _ -> [] in
      let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i,ty)) domains in
      let indexed = List.fold_left apply_to_theorem folded indices in
      generalise_list (coalgebra :: state :: indices) (Rewrite.rewrite_rule (map_rules @ Tuple.rewrites) indexed)) presentation.observations in
    let relation_rules = List.map (instantiate_type_variables [tree.subtype.ty,to_type_variable parameter]) aggregate.related_equations in
    let representation_coinduct = Rewrite.pure_rewrite_rule
        (relation_rules @ List.map (fun law -> generalise value (sym (specialise value law))) observer_rules @ Tuple.rewrites) tree.coinduct in
    let relation = make_variable ("R",make_function_type (tree.subtype.ty,make_function_type (tree.subtype.ty,prop_type))) in
    let x = make_variable ("x",tree.subtype.ty) and y = make_variable ("y",tree.subtype.ty) in
    let related = make_applications (relation,[x;y]) in
    let public_parts = List.map2 (fun (layer : Container_layer.t) observer ->
        make_applications (instantiate [tree.subtype.ty,to_type_variable parameter] layer.lifting,
          [relation;make_application (observer,x);make_application (observer,y)]) |> beta_normalise_conversion |> conclusion |> right_side) layers observers in
    let premise = make_iterated_forall ([x;y],make_implication (related,make_conjunctions public_parts)) in
    let preserved_parts = conj_parts count (modus_ponens (specialise_list [x;y] (assumption premise)) (assumption related)) in
    let semantic = List.map2 (fun (layer : Container_layer.t) (observer,part) ->
        let law = instantiate_type_variables [tree.subtype.ty,to_type_variable parameter] layer.preserves in
        modus_ponens (specialise_list [relation;make_application (observer,x);make_application (observer,y)] law) part)
        layers (List.combine observers preserved_parts) in
    let preservation = generalise_list [x;y] (discharge related (list_conj semantic)) in
    let coinduct = generalise relation (discharge premise (modus_ponens (specialise relation representation_coinduct) preservation)) in
    let inhabited = Final_corec.inhabited (Environment.syntax environment) ~parameters
        ~unit:Unit.unit_tm ~unit_unique:Unit.unit_unique tree container corecursor in
    let rec layer_mapping (layer : Container_layer.t) = {
      Codata_registry.constant=layer.mapping.constant;computation=layer.mapping.computation;
      equations=layer.map_equations;reductions=layer.unfold_rules;admissibility=layer.container.admissibility;
      separating=Container.separating layer.container;
      composition=Container_map.composition_law layer.container layer.mapping;constructors=layer.constructors;
      components=List.map layer_mapping layer.components} in
    let observations = List.map2 (fun (observation : Codata_spec.observation) (observer,(layer : Container_layer.t)) ->
      let mapping = if Codata_spec.is_nested observation.result then Some (layer_mapping layer) else None in
      Codata_registry.observation ~name:observation.name ~constant:observer ~result:observation.result ~mapping)
      presentation.observations (List.combine observers layers) in
    let layer_ty = substitute_types [corecursor.state_type,to_type_variable parameter] container.presentation.value_type in
    let result = Codata_registry.make ~ty:tree.subtype.ty ~observations ~coinduct ~representation_coinduct ~inhabited
        ~unfold:corecursor.constant ~unfold_simps ~state_ty:corecursor.state_type ~layer_ty in
    Environment.register_codata environment presentation.name result;
    Environment.add_simps environment (unfold_simps @ List.concat_map (fun (layer : Container_layer.t) -> layer.observation_rules) layers);
    result)
end
