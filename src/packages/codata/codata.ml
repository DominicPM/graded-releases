[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Rewrite

type t = Codata_registry.t
module type Package = sig
  val define : Environment.t -> Codata_spec.t -> t
  val register_container : Environment.t -> name:Ident.t -> Container_interface_spec.t -> facts:thm list -> unit
  val corec : Environment.t -> Corec_spec.t -> thm list
end

module Direct (D : Datatype.Package) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  let internal name role = Generated_name.internal role name
  let function_type arguments result = List.fold_right (fun argument result -> make_function_type (argument, result)) arguments result
  let tuple_type = function [] -> Unit.unit_ty | fields -> Tuple.tuple_type fields
  let tuple = function [] -> Unit.unit_tm | fields -> Tuple.tuple fields
  let fresh base names =
    let rec find name = if List.mem name names then find (name ^ "'") else name in find base
  (* The observations this backend represents: nesting is not expressible. *)
  type result = Value of simple_type | Recursive of simple_type list
  type observation = { name : Ident.t; result : result }
  let rec flat : Codata_spec.observation list -> observation list option = function
    | [] -> Some []
    | {result=Nested _; _} :: _ -> None
    | {name; result=Value field} :: rest -> Option.map (List.cons {name; result=Value field}) (flat rest)
    | {name; result=Recursive domains} :: rest -> Option.map (List.cons {name; result=Recursive domains}) (flat rest)
  let specified = function Value field -> Codata_spec.Value field | Recursive domains -> Codata_spec.Recursive domains
  let define environment (presentation : Codata_spec.t) presented = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    let parameters = List.map make_type_variable presentation.parameters in
    let check_type ty =
      if not (Signature.admits_type signature ty) then Refusal.refuse "codata: a field type belongs to another signature";
      if not (List.for_all (fun tv -> List.exists (type_equal tv) parameters) (type_variables ty)) then
        Refusal.refuse "codata: a field mentions an undeclared type parameter" in
    List.iter (fun o -> match o.result with
      | Value ty -> check_type ty
      | Recursive indices -> List.iter check_type indices) presented;
    let recursive = List.filter_map (fun (i, o) -> match o.result with
        | Recursive indices -> Some (i, indices)
        | Value _ -> None) (List.mapi (fun i o -> i, o) presented) in
    let values = List.filter_map (fun (i, o) -> match o.result with
        | Value ty -> Some (i, ty)
        | Recursive _ -> None) (List.mapi (fun i o -> i, o) presented) in
    let path_parameters = List.sort_uniq String.compare (List.concat_map (fun (_, indices) ->
        List.concat_map (fun ty -> List.map destruct_type_variable (type_variables ty)) indices) recursive) in
    let root_name = internal presentation.name "root" in
    let step_names = List.mapi (fun i _ -> internal presentation.name ("step_" ^ string_of_int i)) recursive in
    let paths = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=path_parameters;
         sorts=[{name=internal presentation.name "path";
           constructors={name=root_name;arguments=[]} ::
           List.map2 (fun name (_, indices) ->
             {Datatype_spec.name;arguments=List.map (fun ty -> Datatype_spec.Field ty) indices @ [Rec 0]}) step_names recursive}]}) in
    let root = (Internal_error.head paths.constructors).constant in
    let steps = List.map (fun (c : Datatype.constructor) -> c.constant) (Internal_error.tail paths.constructors) in
    let carrier = tuple_type (List.map (fun (_, ty) -> make_function_type (paths.ty, ty)) values) in
    let raw = make_variable ("raw", carrier) in
    (* Mention every parameter without assuming its inhabitance, including
       parameters that occur only through recursive observations. *)
    let validity = list_conj (List.map (fun ty ->
        let a = make_variable ("parameter", ty) in generalise a (reflexive a)) parameters) in
    let predicate = make_abstraction (raw, conclusion validity) in
    let subtype = Environment.declare environment (fun signature -> Subtype.define signature
        {Subtype_spec.name=presentation.name;representation=internal presentation.name "rep";
         parameters=presentation.parameters;predicate}) in
    let ty = subtype.ty in
    let represent value = make_application (subtype.rep, value) in
    let component raw j = Tuple.project (List.length values) j raw in
    let at value j path = make_application (component (represent value) j, path) in
    let p = make_variable ("path", paths.ty) in
    let shift raw step indices = tuple (List.mapi (fun j _ ->
        make_abstraction (p, make_application (component raw j, make_applications (step, indices @ [p])))) values) in
    let value_position i =
      let rec find j = function (index, _) :: _ when index=i -> j | _ :: rest -> find (j+1) rest | [] -> assert false in
      find 0 values in
    let recursive_position i =
      let rec find j = function (index, _) :: _ when index=i -> j | _ :: rest -> find (j+1) rest | [] -> assert false in
      find 0 recursive in
    let observation_laws = List.mapi (fun i observation ->
      let x = make_variable ("value", ty) in
      match observation.result with
      | Value field ->
          Environment.declare environment (fun signature -> new_basic_definition signature
            (make_equation (make_variable (Ident.to_string observation.name, make_function_type (ty, field)),
                    make_abstraction (x, at x (value_position i) root))))
      | Recursive indices ->
          let arguments = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i, ty)) indices in
          let raw = shift (represent x) (Internal_error.nth steps (recursive_position i)) arguments in
          let unique = Subtype.unique_element subtype raw validity in
          Environment.declare environment (fun signature -> new_specification signature
            (Ident.to_string observation.name)
            (Schemas.unique_skolem (x :: arguments) (generalise_list (x :: arguments) unique)))) presented in
    let observations = List.map (fun o ->
        Codata_registry.observation ~mapping:None ~name:o.name ~result:(specified o.result)
          ~constant:(make_constant (Environment.signature environment) (Ident.to_string o.name, []))) presented in
    let observation i value indices = make_applications ((Internal_error.nth observations i).constant, value :: indices) in
    let prove_equal rules left right =
      let l = rewrite_conversion (rules @ Tuple.rewrites) left and r = rewrite_conversion (rules @ Tuple.rewrites) right in
      if not (alpha_equal (right_side (conclusion l)) (right_side (conclusion r))) then Internal_error.violated "codata observation reconstruction did not agree";
      transitivity l (sym r) in
    (* Equality is established by induction over finite observation paths. *)
    let relation = make_variable ("R", function_type [ty;ty] prop_type) in
    let x = make_variable ("x", ty) and y = make_variable ("y", ty) in
    let related x y = make_applications (relation, [x;y]) in
    let preservation x y = List.mapi (fun i o -> match o.result with
      | Value _ -> make_equation (observation i x [], observation i y [])
      | Recursive domains ->
          let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i, ty)) domains in
          make_iterated_forall (indices, related (observation i x indices) (observation i y indices))) presented |> make_conjunctions in
    let premise = make_iterated_forall ([x;y], make_implication (related x y, preservation x y)) in
    let preservation x y h = modus_ponens (specialise_list [x;y] (assumption premise)) h |> conj_parts (List.length observations) in
    let field_equal j =
      let property path = make_iterated_forall ([x;y], make_implication (related x y, make_equation (at x j path, at y j path))) in
      let initial =
        let equal = Internal_error.nth (preservation x y (assumption (related x y))) (fst (Internal_error.nth values j)) in
        generalise_list [x;y] (discharge (related x y) (rewrite_rule observation_laws equal)) in
      let cases = List.mapi (fun k (i, domains) ->
        let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i, ty)) domains in
        let next_x = observation i x indices and next_y = observation i y indices in
        let next_related = specialise_list indices (Internal_error.nth (preservation x y (assumption (related x y))) i) in
        let equal = modus_ponens (specialise_list [next_x;next_y] (assumption (property p))) next_related in
        let at_step value =
          let law = specialise_list (value :: indices) (Internal_error.nth observation_laws i) in
          let law = apply_to_theorem (apply_to_term (make_abstraction (raw, component raw j)) law) p in
          rewrite_rule Tuple.rewrites law in
        let equal = transitivity (sym (at_step x)) (transitivity equal (at_step y)) in
        let result = generalise_list [x;y] (discharge (related x y) equal) in
        ignore k;
        generalise_list (indices @ [p]) (discharge (property p) result)) recursive in
      let induction = beta_rule (specialise (make_abstraction (p, property p)) paths.induct) in
      let all = modus_ponens induction (list_conj (initial :: cases)) in
      let pointwise = generalise p (modus_ponens (specialise_list [p;x;y] all) (assumption (related x y))) in
      let _, equation = destruct_forall (conclusion pointwise) in
      let equal = specialise p pointwise in
      ignore equation;
      pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence p equal) in
    let raw_equal = match values with
      | [] -> transitivity (specialise (represent x) Unit.unit_unique) (sym (specialise (represent y) Unit.unit_unique))
      | _ ->
          let fields = List.mapi (fun j _ -> field_equal j) values in
          transitivity (sym (Tuple.tuple_eta (List.length values) (represent x)))
            (transitivity (Tuple.tuple_congr fields) (Tuple.tuple_eta (List.length values) (represent y))) in
    let equal = modus_ponens (specialise_list [x;y] subtype.injective) raw_equal in
    let coinduct = generalise relation (discharge premise (generalise_list [x;y] (discharge (related x y) equal))) in
    (* A coalgebra computes each finite path by ordinary datatype recursion. *)
    let state_ty = make_type_variable (fresh "σ" presentation.parameters) in
    let layer_ty = tuple_type (List.map (fun o -> match o.result with
      | Value field -> field | Recursive domains -> function_type domains state_ty) presented) in
    let coalgebra = make_variable ("step", make_function_type (state_ty, layer_ty)) in
    let state = make_variable ("state", state_ty) in
    let step_observation i state indices = make_applications
        (Tuple.project (List.length observations) i (make_application (coalgebra, state)), indices) in
    let evaluations = List.mapi (fun j (i, field) ->
      let root_case = make_abstraction (state, step_observation i state []) in
      let cases = List.mapi (fun k (index, domains) ->
        let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i, ty)) domains in
        let continuation = make_variable ("continuation", make_function_type (state_ty, field)) in
        ignore k;
        make_abstractions (indices @ [p;continuation;state],
          make_application (continuation, step_observation index state indices))) recursive in
      let recursion = instantiate_type_variables [make_function_type (state_ty, field), to_type_variable paths.result_ty] paths.recursion in
      let unique = beta_rule (specialise_list (root_case :: cases) recursion) in
      Environment.declare environment (fun signature -> new_specification signature
        (Ident.to_string (internal presentation.name ("evaluate_" ^ string_of_int j)))
        (Schemas.unique_skolem [coalgebra] (generalise coalgebra unique)))) values in
    let evaluation_terms = List.map (fun law ->
        let equation = Internal_error.head (conj_parts (1 + List.length recursive) (specialise coalgebra law)) in
        fst (strip_applications (left_side (conclusion equation)))) evaluations in
    let evaluation_rules = List.concat_map (fun law ->
        let parts = conj_parts (1 + List.length recursive) (specialise coalgebra law) in
        List.map (fun law -> generalise coalgebra law) parts) evaluations in
    let raw_state = tuple (List.map (fun evaluation -> make_abstraction (p, make_applications (evaluation, [coalgebra;p;state]))) evaluation_terms) in
    let unique = Subtype.unique_element subtype raw_state validity in
    let unfold_law = Environment.declare environment (fun signature -> new_specification signature
        (Ident.to_string (Generated_name.sibling "unfold" presentation.name))
        (Schemas.unique_skolem [coalgebra;state] (generalise_list [coalgebra;state] unique))) in
    let unfold = make_constant (Environment.signature environment)
        (Ident.to_string (Generated_name.sibling "unfold" presentation.name), []) in
    let unfolded state = make_applications (unfold, [coalgebra;state]) in
    let unfold_simps = List.mapi (fun i o ->
      let domains = match o.result with Value _ -> [] | Recursive domains -> domains in
      let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i, ty)) domains in
      let left = observation i (unfolded state) indices in
      let right = step_observation i state indices in
      let rules = observation_laws @ [unfold_law] @ evaluation_rules in
      let equation = match o.result with
        | Value _ -> prove_equal rules left right
        | Recursive _ ->
            let right = unfolded right in
            modus_ponens (specialise_list [left;right] subtype.injective)
              (prove_equal rules (represent left) (represent right)) in
      generalise_list ([coalgebra;state] @ indices) equation) presented in
    (* A representation is built from one value of each value observation,
       observed along every path, so the codata is as inhabited as those
       observations' types when the search finds no value. *)
    let observed = List.mapi (fun j (_, field) -> make_variable ("observed" ^ string_of_int j, field)) values in
    let constant_observations = make_abstractions (observed, tuple (List.map (fun value -> make_abstraction (p, value)) observed)) in
    let raw_exists = Inhabitance.prove ~chosen:constant_observations (Environment.syntax environment) ~parameters carrier in
    let raw_exists = undischarge_all raw_exists in
    let raw = make_variable ("representation", carrier) in
    let element_exists = existence (Subtype.unique_element subtype raw validity) in
    let element = make_variable ("element", ty) in
    let inhabited = choose raw raw_exists
        (choose element element_exists (exists (Inhabitance.proposition ty) element truth)) in
    let inhabited = List.fold_right discharge (hypotheses inhabited) inhabited in
    let result = Codata_registry.make ~ty ~observations ~coinduct ~representation_coinduct:coinduct
        ~inhabited ~unfold ~unfold_simps ~state_ty ~layer_ty in
    Environment.register_codata environment presentation.name result;
    Environment.add_simps environment unfold_simps;
    result)
end

module Make (D : Datatype.Package) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  module Direct = Direct (D) (Unit) (Tuple)
  module Nested = Codata_nested.Make (D) (Unit) (Tuple)
  module Interfaces = Container_layer.Make (D) (Unit) (Tuple)
  let register_container = Interfaces.register
  let corec environment = Corec.define ~datatype:(module D) ~unit:(module Unit) ~tuple:(module Tuple) environment
  (* What the kernel would refuse when a name is declared, a name already
     taken or given twice, is refused before anything is declared, in the
     package's own terms, as a datatype's names are. *)
  let check_names environment (presentation : Codata_spec.t) =
    let signature = Environment.signature environment in
    let distinct names = List.compare_lengths names (List.sort_uniq String.compare names) = 0 in
    if not (distinct presentation.parameters) then Refusal.refuse "codata: type parameters must be distinct";
    let observations = List.map (fun (observation : Codata_spec.observation) -> Ident.to_string observation.name)
        presentation.observations in
    if not (distinct observations) then Refusal.refuse "codata: observation names must be distinct";
    let unfold = Ident.to_string (Generated_name.sibling "unfold" presentation.name) in
    if List.mem unfold observations then
      Refusal.refuse ("codata: " ^ unfold ^ " names both an observation and the corecursor");
    let name = Ident.to_string presentation.name in
    if declares_type signature name then Refusal.refuse ("codata: type " ^ name ^ " is already declared");
    List.iter (fun constant ->
        if declares_constant signature constant then
          Refusal.refuse ("codata: constant " ^ constant ^ " is already declared")) (observations @ [ unfold ])
  let define environment (presentation : Codata_spec.t) =
    check_names environment presentation;
    match Direct.flat presentation.observations with
    | Some presented -> Direct.define environment presentation presented
    | None -> Nested.define environment presentation
end
