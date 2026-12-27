[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Rewrite

type row = {
  observation : int; inputs : term list; indices : term list; body : term;
  patterns : Match_spec.pattern list; guard : term option;
}
type prepared = {
  presentation : Corec_spec.t;
  codata : Codata_registry.t;
  substitution : (simple_type * type_variable) list;
  input_types : simple_type list;
  rows : row list;
}

let rec function_domains ty = match as_function_type ty with
  | None -> [],ty
  | Some (domain,range) -> let domains,result = function_domains range in domain :: domains,result

let observation_domains = function
  | Codata_spec.Value _ -> []
  | Recursive domains -> domains
  | Nested {body;_} -> fst (function_domains body)

let rec component_mappings (mapping : Codata_registry.mapping) =
  mapping :: List.concat_map component_mappings mapping.components

let observation_mappings (observation : Codata_registry.observation) =
  match observation.mapping with None -> [] | Some mapping -> component_mappings mapping

let layer_constructor observation head =
  is_constant head && List.exists (fun (mapping : Codata_registry.mapping) ->
    List.exists (fun constructor -> fst (destruct_constant constructor) = fst (destruct_constant head)) mapping.constructors)
    (observation_mappings observation)

let layer_mapping observation head =
  if not (is_constant head) then None else
    List.find_opt (fun (mapping : Codata_registry.mapping) ->
      fst (destruct_constant mapping.constant) = fst (destruct_constant head)) (observation_mappings observation)

(* {1 The guard grammar}

   Below an observation's result type, a corecursive right side is read by
   one grammar, which compiling a definition, reading its equations back
   and checking computation rules share: an abstraction, a case analysis
   by a registered case combinator over a scrutinee, a certified map of a
   sublayer applied to a function and a source, or a constructor of a
   datatype or of the observation's layers applied to arguments. Anything
   else holds no guarded recursive call. Each reader decides what a form's
   parts may contain. *)
type layer_form =
  | Bound of term * term  (* the bound variable and the body *)
  | Case of string * term list * term  (* the combinator, its branches and the scrutinee *)
  | Mapped of string * term * term  (* the map, the function mapped and the source *)
  | Constructed of string * term * term list  (* the constructor's name, the constructor and its arguments *)
  | Other

let layer_form ~operators syntax observation term =
  match[@warning "-4"] term with
  | Abstraction (variable,body,_) -> Bound (var_term variable,body)
  | _ ->
    let head,arguments = strip_applications term in
    let name = if is_constant head then fst (destruct_constant head) else "" in
    match List.assoc_opt name operators with
    | Some constructors when List.length arguments = List.length constructors + 1 ->
        let count = List.length constructors in
        Case (name,List.filteri (fun i _ -> i < count) arguments,Internal_error.nth arguments count)
    | _ -> match arguments with
      | [f;source] when Option.is_some (layer_mapping observation head) -> Mapped (name,f,source)
      | _ when Datatype_registry.is_constructor syntax.Syntax_context.datatypes name || layer_constructor observation head ->
          Constructed (name,head,arguments)
      | _ -> Other

(* The number of fields of a constructor the grammar reads: a datatype's
   by its declaration, a layer's by its type. *)
let constructor_arity syntax head =
  let name = fst (destruct_constant head) in
  if Datatype_registry.is_constructor syntax.Syntax_context.datatypes name then
    let datatype = Datatype_registry.datatype_of_constructor syntax.datatypes (Ident.of_string name) in
    match List.find_opt (fun (constructor : Datatype_registry.constructor) ->
        Ident.to_string constructor.name = name) datatype.constructors with
    | Some constructor -> List.length constructor.arguments
    | None -> Internal_error.violated ("a datatype does not declare its constructor " ^ name)
  else List.length (fst (function_domains (type_of head)))

let prepare ?(proof = false) syntax (presentation : Corec_spec.t) =
  if not (Signature.admits_type syntax.Syntax_context.signature presentation.signature) then
    Refusal.refuse "cofun: the function type belongs to another signature";
  if presentation.clauses = [] then Refusal.refuse "cofun: expected observation equations";
  let function_ = make_variable (Ident.to_string presentation.name, presentation.signature) in
  let read_left (clause : Corec_spec.clause) =
    let observer, arguments = strip_applications clause.left in
    match arguments with
    | value :: indices when is_constant observer ->
        let head, inputs = strip_applications value in
        if not (term_equal head function_) then
          Refusal.refuse "cofun: each equation must observe the function declared in its header";
        let found = List.find_map (fun (_, (codata : Codata_registry.t)) ->
          List.find_index (fun (o : Codata_registry.observation) ->
            fst (destruct_constant o.constant) = fst (destruct_constant observer)) codata.observations
          |> Option.map (fun index -> codata,index)) (Codata_registry.entries syntax.codata) in
        (match found with
         | None -> Refusal.refuse "cofun: the equation's head is not a declared observation"
         | Some (codata,observation) -> codata,{observation;inputs;indices;body=clause.right;
             patterns=clause.patterns;guard=clause.guard})
    | _ -> Refusal.refuse "cofun: expected an observation on the left of the equation" in
  let clauses = List.map read_left presentation.clauses in
  let codata,first = Internal_error.head clauses in
  let arity = List.length first.inputs in
  let rec domains n ty = if n=0 then [],ty else
    let domain,range = destruct_function_type ty in
    let rest,result = domains (n-1) range in domain :: rest,result in
  let input_types,result_type = domains arity presentation.signature in
  let substitution = type_match codata.ty result_type [] in
  let rows = List.map (fun (other,row) ->
    if not (type_equal other.Codata_registry.ty codata.ty) then
      Refusal.refuse "cofun: equations must observe the same result type";
    if List.length row.inputs <> arity then
      Refusal.refuse "cofun: observation clauses disagree on the function's arity";
    let observer = Internal_error.nth codata.observations row.observation in
    (if not proof then match observer.result with
     | Nested _ ->
         if List.length row.indices <> List.length (observation_domains observer.result) then
           Refusal.refuse "cofun: supply all indexed observation arguments"
     | Value _ ->
         if term_member function_ (free_variables row.body) then
           Refusal.refuse "cofun: a value observation depends circularly on the function being defined"
     | Recursive indices ->
         if List.length indices <> List.length row.indices then
           Refusal.refuse "cofun: supply all indexed observation arguments";
         let head,next_inputs = strip_applications row.body in
         if term_member function_ (free_variables row.body) &&
            (not (term_equal head function_) || List.length next_inputs <> arity) then
           Refusal.refuse "cofun: a recursive observation must return a fully applied corecursive call";
         if List.exists (fun input -> term_member function_ (free_variables input)) next_inputs then
           Refusal.refuse "cofun: a recursive result is inspected before an observation is produced");
    row) clauses in
  List.iteri (fun i (observation : Codata_registry.observation) ->
    if not (List.exists (fun row -> row.observation=i) rows) then
      Refusal.refuse ("cofun: missing observation " ^ Ident.to_string observation.name)) codata.observations;
  {presentation;codata;substitution;input_types;rows}

let compile_steps ~unit:(module Unit : Unit_representation.S) ~tuple:(module Tuple : Tuple.S) environment prepared =
  Environment.transaction environment (fun () ->
    let state_type = match prepared.input_types with [] -> Unit.unit_ty | types -> Tuple.tuple_type types in
    let tuple = function [] -> Unit.unit_tm | inputs -> Tuple.tuple inputs in
    List.mapi (fun i (observation : Codata_registry.observation) ->
      let rows = List.filter (fun row -> row.observation=i) prepared.rows in
      let recursive,extra_types,result = match observation.result with
        | Nested _ -> Internal_error.violated "a nested layer reached direct step compilation"
        | Value ty -> false,[],substitute_types prepared.substitution ty
        | Recursive indices -> true,List.map (substitute_types prepared.substitution) indices,state_type in
      let helper_type = List.fold_right (fun domain range -> make_function_type (domain,range))
          (prepared.input_types @ extra_types) result in
      let name = Generated_name.internal ("observe_" ^ string_of_int i) prepared.presentation.name in
      let clauses = List.map (fun row ->
        if recursive && not (term_member (make_variable (Ident.to_string prepared.presentation.name,
            prepared.presentation.signature)) (free_variables row.body)) then
          Refusal.refuse "cofun: an existing continuation requires resume compilation";
        let body = if recursive then tuple (snd (strip_applications row.body)) else row.body in
        {Match_spec.arguments=row.patterns;guard=row.guard;body}) rows in
      let presentation = {Match_spec.name;signature=helper_type;context=[];clauses} in
      let definition = Definition.define_match_function environment presentation in
      let constant = make_constant (Environment.signature environment) (Ident.to_string name, []) in
      constant,definition.equations,recursive) prepared.codata.observations)

let construct ~unit:(module Unit : Unit_representation.S) ~tuple:(module Tuple : Tuple.S) environment prepared helpers =
  let tuple = function [] -> Unit.unit_tm | inputs -> Tuple.tuple inputs in
  let state_type = match prepared.input_types with [] -> Unit.unit_ty | types -> Tuple.tuple_type types in
  let arity = List.length prepared.input_types in
  let state = make_variable ("state",state_type) in
  let inputs = List.mapi (fun i _ -> Tuple.project arity i state) prepared.input_types in
  let layer = tuple (List.map (fun (helper,_,_) -> make_applications (helper,inputs)) helpers) in
  let substitution = (state_type,to_type_variable prepared.codata.state_ty) :: prepared.substitution in
  let corecursor = instantiate substitution prepared.codata.unfold in
  let arguments = List.mapi (fun i ty -> make_variable ("argument" ^ string_of_int i,ty)) prepared.input_types in
  let body = make_abstractions (arguments,make_applications (corecursor,[make_abstraction (state,layer);tuple arguments])) in
  let variable = make_variable (Ident.to_string prepared.presentation.name,prepared.presentation.signature) in
  Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (variable,body)))

let reconstruct ~tuple:(module Tuple : Tuple.S) prepared helpers definition =
  let constant = left_side (conclusion definition) in
  let arity = List.length prepared.input_types in
  let state_type =
    let body = right_side (conclusion definition) in
    let _,body = strip_abstractions body in
    type_of (Internal_error.nth (snd (strip_applications body)) 1) in
  let projections state = List.mapi (fun i _ -> Tuple.project arity i state) prepared.input_types in
  let substitution = (state_type,to_type_variable prepared.codata.state_ty) :: prepared.substitution in
  let rules = definition :: List.map (instantiate_type_variables substitution) prepared.codata.unfold_simps @ Tuple.rewrites in
  List.concat (List.mapi (fun i (_,helper_equations,recursive) ->
    conjuncts helper_equations |> List.map (fun equation ->
      let variables,equation = specialise_all_variables [] equation in
      let rec assumptions premises equation =
        if is_implication (conclusion equation) then
          let premise,_ = destruct_implication (conclusion equation) in assumptions (premise :: premises) (undischarge equation)
        else List.rev premises,equation in
      let premises,equation = assumptions [] equation in
      let _,inputs = strip_applications (left_side (conclusion equation)) in
      let arguments = List.filteri (fun index _ -> index < arity) inputs in
      let indices = List.filteri (fun index _ -> index >= arity) inputs in
      let observer = instantiate prepared.substitution (Internal_error.nth prepared.codata.observations i).constant in
      let left = make_applications (observer,make_applications (constant,arguments) :: indices) in
      let right = right_side (conclusion equation) in
      let right = if not recursive then right else
        let inputs = List.map (fun projection -> right_side (conclusion (rewrite_conversion Tuple.rewrites projection))) (projections right) in
        make_applications (constant,inputs) in
      let l = rewrite_conversion (equation :: rules) left and r = rewrite_conversion (equation :: rules) right in
      if not (alpha_equal (right_side (conclusion l)) (right_side (conclusion r))) then
        Internal_error.violated "cofun observation equation reconstruction did not agree";
      generalise_list variables (List.fold_right discharge premises (transitivity l (sym r))))) helpers)

let define_resuming ~datatype:(module D : Datatype.Package) ~unit:(module Unit : Unit_representation.S)
    ~tuple:(module Tuple : Tuple.S) environment prepared =
  let signature () = Environment.signature environment in
  let tuple = function [] -> Unit.unit_tm | inputs -> Tuple.tuple inputs in
  let state_type = match prepared.input_types with [] -> Unit.unit_ty | types -> Tuple.tuple_type types in
  let result_type = substitute_types prepared.substitution prepared.codata.ty in
  let alpha = make_type_variable "σ" and beta = make_type_variable "τ" in
  let generated role = Generated_name.internal role prepared.presentation.name in
  let resume = Internal_error.head (D.define_types environment
      {Datatype_spec.parameters=["σ";"τ"];
       sorts=[{name=generated "resume";
         constructors=[{name=generated "continue";arguments=[Field alpha]};
                     {name=generated "existing";arguments=[Field beta]}]}]}) in
  let substitution = [state_type,to_type_variable alpha;result_type,to_type_variable beta] in
  let resume_type = substitute_types substitution resume.ty in
  let continue = instantiate substitution (Internal_error.head resume.constructors).constant in
  let existing = instantiate substitution (Internal_error.nth resume.constructors 1).constant in
  let function_ = make_variable (Ident.to_string prepared.presentation.name,prepared.presentation.signature) in
  let define name signature clauses =
    let definition = Definition.define_match_function environment {Match_spec.name;signature;context=[];clauses} in
    make_constant (Environment.signature environment) (Ident.to_string name,[]),definition.equations in
  let arrow arguments result = List.fold_right (fun domain range -> make_function_type (domain,range)) arguments result in
  let arity = List.length prepared.input_types in
  let state = make_variable ("state",state_type) and value = make_variable ("value",result_type) in
  let projections state = List.mapi (fun i _ -> Tuple.project arity i state) prepared.input_types in
  let mapping_renamings = List.map (fun (mapping : Codata_registry.mapping) ->
        (* Fixed parameters belong to this map's source functor. An unrelated
           codata field may reuse the map's auxiliary target-variable name. *)
        let function_type,rest = destruct_function_type (type_of mapping.constant) in
        let parameter,_ = destruct_function_type function_type in
        let source_type,_ = destruct_function_type rest in
        let fixed = List.filter (fun ty -> not (type_equal ty parameter)) (type_variables source_type) in
        let auxiliary = List.filter (fun ty -> not (type_member ty fixed))
            (List.sort_uniq type_compare (term_type_variables (conclusion mapping.computation)
               @ term_type_variables (conclusion mapping.composition))) in
        let avoid = ref (type_variables prepared.presentation.signature @ type_variables prepared.codata.ty @ fixed @ auxiliary) in
        let renaming = List.map (fun ty ->
          let rec fresh name = let candidate = make_type_variable name in
            if type_member candidate !avoid then fresh (name ^ "'") else candidate in
          let renamed = fresh (destruct_type_variable ty) in
          avoid := renamed :: !avoid;
          renamed,to_type_variable ty) auxiliary in
        (fst (destruct_constant mapping.constant),renaming))
      (List.concat_map observation_mappings prepared.codata.observations) in
  let mapping_law ?source (observation : Codata_registry.observation) (mapping : Codata_registry.mapping) theorem =
    let renaming = List.assoc (fst (destruct_constant mapping.constant)) mapping_renamings in
    let substitution = match source,Codata_spec.nested_parameter observation.result with
    | Some source,Some parameter -> (source,to_type_variable (substitute_types renaming parameter)) :: prepared.substitution
    | _ -> prepared.substitution in
    instantiate_type_variables substitution (instantiate_type_variables renaming theorem) in
  let mapped_with (mapping : Codata_registry.mapping) f value =
    let source,target = destruct_function_type (type_of f) in
    let rec replace ty = if type_equal ty source then target else match ty with
      | Type_variable _ -> ty
      | Type_application (name,arguments, _) -> make_type (signature ()) (name.name,List.map replace arguments) in
    let ty = arrow [type_of f;type_of value] (replace (type_of value)) in
    let constant = make_constant_at_type (signature ()) (fst (destruct_constant mapping.constant),ty) in
    make_applications (constant,[f;value]) in
  let mapped observation f value =
    match List.find_map (fun mapping ->
      try Some (mapped_with mapping f value) with Refusal.Refused _ -> None) (observation_mappings observation) with
    | Some mapped -> mapped
    | None -> Refusal.refuse "cofun: an existing sublayer has no certified map" in
  let rec replace_result ty = if type_equal ty result_type then resume_type else match ty with
    | Type_variable _ -> ty | Type_application (name,arguments, _) -> make_type (signature ()) (name.name,List.map replace_result arguments) in
  let syntax = Environment.syntax environment in
  let operators = Recursive_expression.case_operators environment in
  let rec encode observation term =
    if type_equal (type_of term) result_type then (
      let head,inputs = strip_applications term in
      if term_equal head function_ && List.length inputs = arity then (
        if List.exists (fun input -> term_member function_ (free_variables input)) inputs then
          Refusal.refuse "cofun: a recursive result is inspected before an observation is produced";
        make_application (continue,tuple inputs))
      else if not (term_member function_ (free_variables term)) then make_application (existing,term)
      else Refusal.refuse "cofun: a recursive position must contain a fully applied corecursive call")
    else if type_equal (replace_result (type_of term)) (type_of term) then (
      if term_member function_ (free_variables term) then Refusal.refuse "cofun: a fixed layer field inspects a recursive result";
      term)
    else match layer_form ~operators syntax observation term with
    | Bound (variable,body) -> make_abstraction (variable,encode observation body)
    | Case (name,branches,scrutinee) ->
        if term_member function_ (free_variables scrutinee) then Refusal.refuse "cofun: a case scrutinee inspects a recursive result";
        let branches = List.map (fun branch ->
          let binders,body = strip_abstractions branch in make_abstractions (binders,encode observation body)) branches in
        Recursive_expression.apply_constant (signature ()) name (branches @ [scrutinee]) (replace_result (type_of term))
    | Mapped (name,mapper,source) ->
        if term_member function_ (free_variables source) then
          Refusal.refuse "cofun: a certified map source inspects a recursive result";
        let domain,_ = destruct_function_type (type_of mapper) in
        let entry = variant (free_variables term) (make_variable ("entry",domain)) in
        let body = right_side (conclusion (beta_normalise_conversion (make_application (mapper,entry)))) in
        let encoded = make_abstraction (entry,encode observation body) in
        Recursive_expression.apply_constant (signature ()) name [encoded;source] (replace_result (type_of term))
    | Constructed (name,head,arguments) ->
        if List.length arguments <> constructor_arity syntax head then
          Refusal.refuse "cofun: a layer constructor must be fully applied";
        let arguments = List.map (encode observation) arguments in
        Recursive_expression.apply_constant (signature ()) name arguments (replace_result (type_of term))
    | Other when not (term_member function_ (free_variables term)) -> mapped observation existing term
    | Other -> Refusal.refuse "cofun: recursive calls must be guarded by certified layer constructors or maps" in
  let helpers = List.mapi (fun i (observation : Codata_registry.observation) ->
    let recursive,domains,result = match observation.result with
      | Nested {parameter;body} ->
          let domains,range = function_domains body in
          true,List.map (substitute_types prepared.substitution) domains,
            substitute_types [resume_type,to_type_variable parameter] (substitute_types prepared.substitution range)
      | Value ty -> false,[],substitute_types prepared.substitution ty
      | Recursive domains -> true,List.map (substitute_types prepared.substitution) domains,resume_type in
    let rows = List.filter (fun row -> row.observation=i) prepared.rows in
    let clauses = List.map (fun row ->
      let head,inputs = strip_applications row.body in
      let body = if Codata_spec.is_nested observation.result then encode observation row.body
        else if not recursive then row.body else if term_equal head function_
        then make_application (continue,tuple inputs) else make_application (existing,row.body) in
      {Match_spec.arguments=row.patterns;guard=row.guard;body}) rows in
    let helper,equations = define (generated ("observe_" ^ string_of_int i))
        (arrow (prepared.input_types @ domains) result) clauses in
    let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i,ty)) domains in
    let variables = List.map (fun term -> Match_spec.Variable (destruct_variable term)) in
    let observer = instantiate prepared.substitution observation.constant in
    let observed = make_applications (observer,value :: indices) in
    let clauses = [
      {Match_spec.arguments=Match_spec.Constructor (continue,[Variable (destruct_variable state)]) :: variables indices;
       guard=None;body=make_applications (helper,projections state @ indices)};
      {Match_spec.arguments=Match_spec.Constructor (existing,[Variable (destruct_variable value)]) :: variables indices;
       guard=None;body=(if Codata_spec.is_nested observation.result then mapped observation existing observed
         else if recursive then make_application (existing,observed) else observed)}] in
    let lifted,lifted_equations = define (generated ("resume_observe_" ^ string_of_int i))
        (arrow (resume_type :: domains) result) clauses in
    helper,equations,recursive,lifted,lifted_equations) prepared.codata.observations in
  let resume_state = make_variable ("resume",resume_type) in
  let coalgebra = make_abstraction (resume_state,tuple (List.map (fun (_,_,_,lifted,_) -> make_application (lifted,resume_state)) helpers)) in
  let corec_substitution = (resume_type,to_type_variable prepared.codata.state_ty) :: prepared.substitution in
  let unfold = instantiate corec_substitution prepared.codata.unfold in
  let unfolded state = make_applications (unfold,[coalgebra;state]) in
  let rules = List.map (instantiate_type_variables corec_substitution) prepared.codata.unfold_simps @
      List.concat_map (fun (_,_,_,_,equations) -> conjuncts equations) helpers @ Tuple.rewrites in
  let observation_rules = List.map (fun (observation : Codata_registry.observation) ->
    let domains = List.map (substitute_types prepared.substitution) (observation_domains observation.result) in
    let indices = List.mapi (fun i ty -> make_variable ("index" ^ string_of_int i,ty)) domains in
    let observer = instantiate prepared.substitution observation.constant in
    let left = make_applications (observer,unfolded (make_application (existing,value)) :: indices) in
    generalise_list (value :: indices) (rewrite_conversion rules left)) prepared.codata.observations in
  let x = make_variable ("x",result_type) and y = make_variable ("y",result_type) in
  let relation = make_abstractions ([x;y],make_equation (x,unfolded (make_application (existing,y)))) in
  let coinduction = beta_rule (specialise relation (instantiate_type_variables prepared.substitution prepared.codata.representation_coinduct)) in
  let premise,_ = destruct_implication (conclusion coinduction) in
  let mapping_rules = List.concat_map (fun (observation : Codata_registry.observation) ->
    List.concat_map (fun (mapping : Codata_registry.mapping) ->
      let variables,law = specialise_all_variables [] (mapping_law observation mapping mapping.computation) in
      List.map (generalise_list variables) (conjuncts law)) (observation_mappings observation)) prepared.codata.observations in
  let mapping_reductions = List.concat_map (fun (observation : Codata_registry.observation) ->
    List.concat_map (fun (mapping : Codata_registry.mapping) -> List.map (mapping_law observation mapping) mapping.reductions)
      (observation_mappings observation)) prepared.codata.observations in
  let functionality = List.filter_map (fun (observation : Codata_registry.observation) ->
    Option.map (fun (mapping : Codata_registry.mapping) ->
        let law = mapping_law ~source:result_type observation mapping mapping.admissibility in
        let variables,law = specialise_all_variables [] law in
        beta_rule (generalise_list variables (right_conjunct law))) observation.mapping) prepared.codata.observations in
  let bound = List.fold_left (fun grade theorem -> World.join grade (Kernel.grade theorem))
      (Kernel.grade coinduction) (observation_rules @ mapping_rules @ mapping_reductions @ functionality) in
  (* Reconstruct nested observation preservation through the root map graph.
     Searching after beta reduction unfolds composite content predicates and
     turns a fixed transport argument into an unbounded witness search. *)
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let variables,body = strip_forall premise in
  let left,right = match variables with [left;right] -> left,right | _ -> assert false in
  let related,properties = destruct_implication body in
  let related = assumption related in
  let properties = List.map conclusion (conj_parts (List.length prepared.codata.observations) (assumption properties)) in
  let computation observation (mapping : Codata_registry.mapping) f value =
    let law = mapping_law observation mapping mapping.computation in
    let variables,_ = strip_forall (conclusion law) in
    let substitution = List.fold_left2 (fun substitution variable actual ->
        type_match (type_of variable) (type_of actual) substitution) [] variables [f;value] in
    specialise_list [f;value] (instantiate_type_variables substitution law) in
  let nested_preserved (observation : Codata_registry.observation) (mapping : Codata_registry.mapping) expected =
    let observer = instantiate prepared.substitution observation.constant in
    let source = make_application (observer,right) in
    let unfolder = make_abstraction (resume_state,unfolded resume_state) in
    let once = mapped_with mapping existing source in
    let twice = mapped_with mapping unfolder once in
    let first_shape,first_contents = conjunct_pair (computation observation mapping existing source)
    and second_shape,second_contents = conjunct_pair (computation observation mapping unfolder once) in
    let observed = Tactics.prove ~bound (make_implication (conclusion related,make_equation (make_application (observer,left),twice))) Tactics.(
      disch_then (fun related -> assume_tac related >> repeat (fun_ext_tac >> gen_tac) >>
        rewrite_tac (related :: observation_rules @ mapping_reductions) >> conv_tac normalize >> refl_tac)) in
    let observed = modus_ponens observed related in
    let shape_goal,points_goal = destruct_conjunction expected in
    let point_variables,point_body = strip_forall points_goal in
    let position,a,b = match point_variables with [position;a;b] -> position,a,b | _ -> assert false in
    let premise,conclusion = destruct_implication point_body in
    let mapped_member,source_member = conjunct_pair (assumption premise) in
    let source_graph = make_abstractions ([position;b],Kernel.conclusion source_member) in
    let shape = transitivity (conversion_rule normalize (pure_rewrite_rule [sym observed] second_shape))
        (conversion_rule normalize first_shape) in
    let graph = make_variable ("graph",type_of (left_side (Kernel.conclusion first_contents))) in
    let transport = make_abstraction (graph,Container_graph.transport unfolder graph) in
    let transported = conversion_rule normalize (apply_to_term transport first_contents) in
    let contents = transitivity (conversion_rule normalize (pure_rewrite_rule [sym observed] second_contents)) transported in
    let contents = transitivity contents
        (conversion_rule normalize (Container_graph.composition existing unfolder source_graph)) in
    let point = conversion_rule normalize (apply_to_theorem (apply_to_theorem contents position) a) in
    let transported = equality_modus_ponens point (by_normal (left_side (Kernel.conclusion point)) mapped_member) in
    let witness,witness_properties = destruct_exists (Kernel.conclusion transported) in
    let member,image = conjunct_pair (assumption witness_properties) in
    let admissibility = mapping_law ~source:result_type observation mapping mapping.admissibility in
    let functional = right_conjunct (beta_rule (specialise_list [source;position] admissibility)) in
    let same = specialise_list [witness;b] functional in
    let hypothesis,_ = destruct_implication (Kernel.conclusion same) in
    let same = modus_ponens same (by_normal hypothesis (conj member source_member)) in
    let composite = make_abstraction (witness,make_application (unfolder,make_application (existing,witness))) in
    let equal = transitivity image (conversion_rule normalize (apply_to_term composite same)) in
    let equal = by_normal conclusion equal in
    let equal = choose witness transported equal in
    let points = generalise_list point_variables (discharge premise equal) in
    by_normal expected (conj (by_normal shape_goal shape) points) in
  let preserved_parts = List.map2 (fun (observation : Codata_registry.observation) expected ->
    match observation.mapping with
    | Some mapping when Codata_spec.is_nested observation.result -> nested_preserved observation mapping expected
    | _ ->
        let proof = Tactics.prove ~bound (make_implication (conclusion related,expected)) Tactics.(
          disch_then (fun related -> assume_tac related >>
            rewrite_tac (related :: observation_rules @ mapping_reductions @ mapping_rules) >>
            Iprover.iprover ~depth:8 functionality)) in
        modus_ponens proof related) prepared.codata.observations properties in
  let preserved = generalise_list variables (discharge (conclusion related) (list_conj preserved_parts)) in
  let equal = modus_ponens coinduction preserved in
  let unrolled = unfolded (make_application (existing,value)) in
  let related = reflexive unrolled in
  let resolve = generalise value (modus_ponens (specialise_list [unrolled;value] equal) related) in
  let arguments = List.mapi (fun i ty -> make_variable ("argument" ^ string_of_int i,ty)) prepared.input_types in
  let body = make_abstractions (arguments,unfolded (make_application (continue,tuple arguments))) in
  let definition = Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (function_,body))) in
  let constant = left_side (conclusion definition) in
  let resume_maps = List.concat_map (fun (observation : Codata_registry.observation) ->
    match Codata_spec.nested_parameter observation.result with
    | Some parameter -> List.map (fun (mapping : Codata_registry.mapping) ->
        let _,rest = destruct_function_type (type_of mapping.constant) in
        let body,_ = destruct_function_type rest in
        let layer_type = substitute_types ((result_type,to_type_variable parameter) :: prepared.substitution) body in
        let layer = make_variable ("layer",layer_type) in
        let projected = mapped_with mapping (make_abstraction (resume_state,unfolded resume_state))
            (mapped_with mapping existing layer) in
        let separation = mapping_law ~source:result_type observation mapping mapping.separating in
        let separated = specialise_list [projected;layer] separation in
        let properties,_ = destruct_implication (conclusion separated) in
        let shape,contents = destruct_conjunction properties in
        let unfolder = make_abstraction (resume_state,unfolded resume_state) in
        let once = mapped_with mapping existing layer in
        let first_shape,first_contents = conjunct_pair (computation observation mapping existing layer)
        and second_shape,second_contents = conjunct_pair (computation observation mapping unfolder once) in
        let shape_proof = by_normal shape
            (transitivity (conversion_rule normalize second_shape) (conversion_rule normalize first_shape)) in
        let graph = make_variable ("graph",type_of (left_side (conclusion first_contents))) in
        let transport = make_abstraction (graph,Container_graph.transport unfolder graph) in
        let transported = conversion_rule normalize (apply_to_term transport first_contents) in
        let contents_proof = transitivity (conversion_rule normalize second_contents) transported in
        let source_graph = right_side contents in
        let contents_proof = transitivity contents_proof
            (conversion_rule normalize (Container_graph.composition existing unfolder source_graph)) in
        let child = make_variable ("child",result_type) in
        let functions = abstraction_congruence child (specialise child resolve) in
        let function_ = make_variable ("function",type_of (left_side (conclusion functions))) in
        let transport = make_abstraction (function_,Container_graph.transport function_ source_graph) in
        let identity = conversion_rule normalize (apply_to_term transport functions) in
        let contents_proof = transitivity contents_proof (transitivity identity
            (conversion_rule normalize (Container_graph.identity source_graph))) in
        let contents_proof = by_normal contents contents_proof in
        generalise layer (modus_ponens separated (conj shape_proof contents_proof))) (observation_mappings observation)
    | None -> []) prepared.codata.observations in
  let fixed_rules i observation =
    let _,_,_,_,lifted_equations = Internal_error.nth helpers i in
    let unfold_rule = instantiate_type_variables corec_substitution (Internal_error.nth prepared.codata.unfold_simps i) in
    definition :: resolve :: Tuple.Product.pair_eta :: unfold_rule :: resume_maps @
      conjuncts lifted_equations @ Tuple.rewrites @
      List.concat_map (fun (mapping : Codata_registry.mapping) ->
        List.map (mapping_law observation mapping) (mapping.composition :: mapping.equations)) (observation_mappings observation) in
  let fixed_rules = List.mapi fixed_rules prepared.codata.observations in
  (* The simplifier's rules for the case operators met in the steps and in
     the rules, and in those rules in turn, read once: not every case
     operator of the environment, whose rules grow with the library. *)
  let case_rules =
    let simplifier = (Environment.snapshot environment).simplifier in
    let seen = Hashtbl.create 16 in
    let rec collect found = function
      | [] -> List.concat (List.rev found)
      | terms ->
          let met = ref [] in
          Term_nodes.visit (fun term -> match[@warning "-4"] term with
            | Constant _ ->
                let name = fst (destruct_constant term) in
                if List.mem_assoc name operators && not (Hashtbl.mem seen name) then (
                  Hashtbl.replace seen name ();
                  met := name :: !met)
            | _ -> ()) terms;
          let rules = List.map (Simp.rules_for simplifier) (List.rev !met) in
          collect (List.rev_append rules found) (List.concat_map (List.map conclusion) rules) in
    collect [] (List.concat_map (fun (_,equations,_,_,_) -> [conclusion equations]) helpers
                @ List.concat_map (List.map conclusion) fixed_rules) in
  let rules i _ = Internal_error.nth fixed_rules i @ case_rules in
  let rec restore_type ty = if type_equal ty resume_type then result_type else match ty with
    | Type_variable _ -> ty | Type_application (name,arguments, _) -> make_type (signature ()) (name.name,List.map restore_type arguments) in
  let rec decode observation term =
    let head,arguments = strip_applications term in
    if type_equal (type_of term) resume_type then match arguments with
      | [state] when term_equal head continue -> make_applications (constant,List.map (fun projection ->
          right_side (conclusion (rewrite_conversion Tuple.rewrites projection))) (projections state))
      | [value] when term_equal head existing -> value
      | _ -> Internal_error.violated "a malformed cofun resume equation"
    else if type_equal (restore_type (type_of term)) (type_of term) then term
    else
      (* A map of a sublayer applied to the existing value's injection
         preserves the value. *)
      match layer_form ~operators syntax observation term with
      | Mapped (_,f,value) when term_equal f existing -> value
      | Mapped (name,f,value) ->
          Recursive_expression.apply_constant (signature ()) name [decode observation f;value] (restore_type (type_of term))
      | Bound (variable,body) -> make_abstraction (variable,decode observation body)
      | Case (name,branches,scrutinee) ->
          let branches = List.map (fun branch ->
            let binders,body = strip_abstractions branch in make_abstractions (binders,decode observation body)) branches in
          Recursive_expression.apply_constant (signature ()) name (branches @ [scrutinee]) (restore_type (type_of term))
      | Constructed (name,_,arguments) ->
          Recursive_expression.apply_constant (signature ()) name (List.map (decode observation) arguments)
            (restore_type (type_of term))
      | Other -> Internal_error.violated "a malformed cofun guarded layer equation" in
  let rec case_scrutinee term =
    let head,arguments = strip_applications term in
    let name = if is_constant head then fst (destruct_constant head) else "" in
    match List.assoc_opt name operators with
    | Some constructors when List.length arguments = List.length constructors + 1 ->
        Some (Internal_error.nth arguments (List.length constructors))
    | _ -> match term with
      | Application (f,x,_) -> (match case_scrutinee f with Some _ as found -> found | None -> case_scrutinee x)
      | Abstraction _ | Kernel.Variable _ | Constant _ -> None in
  let finish rules equation =
    let computation = rewrite_conversion (equation :: rules) in
    let rec finish goal =
      let split goal = match case_scrutinee goal.Tactics.w with
        | None -> Refusal.refuse "cofun: guarded observation equation reconstruction did not agree"
        | Some scrutinee ->
            let head,_ = strip_applications scrutinee in
            if is_constant head && Datatype_registry.is_constructor (Environment.datatypes environment) (fst (destruct_constant head)) then
              Refusal.refuse "cofun: case equations must be registered as simplifier rules";
            let name,_ = destruct_type (type_of scrutinee) in
            let datatype = Datatype.datatype environment (Ident.of_string name) in
            let cases = instantiate_type_variables (type_match datatype.ty (type_of scrutinee) []) datatype.cases in
            Tactics.(strip_assume_tac (specialise scrutinee cases) >> finish) goal in
      Tactics.(conv_tac computation >>
        (refl_tac <|> (asm_rewrite_tac rules >> (refl_tac <|> split)))) goal in
    finish in
  List.concat (List.mapi (fun i (_,equations,recursive,_,_) -> conjuncts equations |> List.map (fun equation ->
    let variables,equation = specialise_all_variables [] equation in
    let rec premises accumulated equation = if is_implication (conclusion equation) then
      let premise,_ = destruct_implication (conclusion equation) in premises (premise :: accumulated) (undischarge equation)
      else List.rev accumulated,equation in
    let premises,equation = premises [] equation in
    let _,inputs = strip_applications (left_side (conclusion equation)) in
    let arguments = List.filteri (fun index _ -> index < arity) inputs in
    let indices = List.filteri (fun index _ -> index >= arity) inputs in
    let observation = Internal_error.nth prepared.codata.observations i in
    let observer = instantiate prepared.substitution observation.constant in
    let left = make_applications (observer,make_applications (constant,arguments) :: indices) in
    let right = right_side (conclusion equation) in
    let right = if Codata_spec.is_nested observation.result then decode observation right else if not recursive then right else
      let head,arguments = strip_applications right in
      match arguments with
      | [state] when term_equal head continue -> make_applications (constant,List.map (fun projection ->
          right_side (conclusion (rewrite_conversion Tuple.rewrites projection))) (projections state))
      | [value] when term_equal head existing -> value
      | _ -> Internal_error.violated "a malformed cofun resume equation" in
    let goal = List.fold_right (fun premise body -> make_implication (premise,body)) premises (make_equation (left,right)) in
    let bound = World.join bound (grade definition) in
    generalise_list variables (Tactics.prove ~bound goal Tactics.(repeat disch_tac >> finish (rules i observation) equation)))) helpers)

(* The definition applied to its parameters is the executable presentation,
   one clause [f x₁ … xₙ = unfold c (x₁, …, xₙ)]; the copattern equations ride
   along so that an exporter can present each observation lazily without
   unfolding the corecursor. *)
let retain_code environment (presentation : Corec_spec.t) copatterns =
  let signature = Environment.signature environment in
  let name = Ident.to_string presentation.name in
  let definition = match Kernel.definition signature name with
    | Some definition -> definition
    | None -> Refusal.refuse "cofun: the corecursive definition was not declared" in
  let arguments,_ = strip_abstractions (right_side (conclusion definition)) in
  let applied = List.fold_left (fun equation argument ->
    conversion_rule (operand_conversion beta_conversion) (apply_to_theorem equation argument)) definition arguments in
  let clause = {Match_spec.arguments=List.map (fun argument -> Match_spec.Variable (destruct_variable argument)) arguments;
                guard=None;body=right_side (conclusion applied)} in
  let code = {Match_spec.name=presentation.name;signature=type_of (left_side (conclusion definition));
              clauses=[clause];context=[]} in
  Environment.register_code environment (Code_registry.make signature ~presentation:code
      ~equations:(generalise_list arguments applied) ~kind:(Code_registry.Corecursive copatterns) ~witnesses:[])

let define ~datatype ~unit ~tuple environment presentation = Environment.transaction environment (fun () ->
  let name = Ident.to_string presentation.Corec_spec.name in
  if declares_constant (Environment.signature environment) name then
    Refusal.refuse ("cofun: constant " ^ name ^ " is already declared");
  let prepared = prepare (Environment.syntax environment) presentation in
  let function_ = make_variable (Ident.to_string presentation.Corec_spec.name,presentation.signature) in
  let resumes = List.exists (fun row ->
    match (Internal_error.nth prepared.codata.observations row.observation).result with
    | Value _ -> false | Nested _ -> true | Recursive _ -> not (term_member function_ (free_variables row.body))) prepared.rows in
  let equations = if resumes then define_resuming ~datatype ~unit ~tuple environment prepared else
    let helpers = compile_steps ~unit ~tuple environment prepared in
    let definition = construct ~unit ~tuple environment prepared helpers in
    reconstruct ~tuple prepared helpers definition in
  retain_code environment presentation equations;
  equations)

let specification environment presentation =
  let prepared = prepare ~proof:true (Environment.syntax environment) presentation in
  let function_ = make_variable (Ident.to_string presentation.Corec_spec.name,presentation.signature) in
  let arity = List.length prepared.input_types in
  let properties = List.mapi (fun i (observation : Codata_registry.observation) ->
    let observer = instantiate prepared.substitution observation.constant in
    let _,result = destruct_function_type (type_of observer) in
    let helper_type = List.fold_right (fun domain range -> make_function_type (domain,range))
        (presentation.signature :: prepared.input_types) result in
    let name = Generated_name.internal ("obligation_" ^ string_of_int i) presentation.name in
    let clauses = List.filter_map (fun row ->
      if row.observation <> i then None else
        Some {Match_spec.arguments=Match_spec.Variable (destruct_variable function_) :: row.patterns;
              guard=row.guard;body=row.body}) prepared.rows in
    let spec = {Match_spec.name;signature=helper_type;context=[];clauses} in
    Match_validate.validate (Environment.syntax environment) spec;
    let compiled = Match_tree.compile_match (Environment.syntax environment) ~prefix:1 spec in
    Array.to_list compiled.leaves |> List.map (fun (leaf : Pattern_match.leaf) ->
      let inputs = Internal_error.tail leaf.arguments in
      let arguments = List.filteri (fun index _ -> index < arity) inputs in
      let indices = List.filteri (fun index _ -> index >= arity) inputs in
      let left = make_applications (observer,make_applications (function_,arguments) :: indices) in
      let property = List.fold_right (fun premise body -> make_implication (premise,body)) leaf.guards (make_equation (left,leaf.body)) in
      make_iterated_forall (List.filter (fun variable -> not (term_equal variable function_)) leaf.variables,property)))
      prepared.codata.observations |> List.concat |> make_conjunctions in
  let result = {Specification_spec.name=presentation.name;context=[];predicate=make_abstraction (function_,properties)} in
  ignore (Specification_spec.goal (Environment.classes environment) result);
  result

let computation_rules syntax presentation equations =
  let function_ = make_constant syntax.Syntax_context.signature (Ident.to_string presentation.Corec_spec.name,[]) in
  let is_function term = is_constant term && fst (destruct_constant term) = fst (destruct_constant function_) in
  let rec contains = function
    | term when is_function term -> true
    | Application (f,x,_) -> contains f || contains x
    | Abstraction (_,body,_) -> contains body
    | Kernel.Variable _ | Constant _ -> false in
  let observers = Codata_registry.entries syntax.codata |> List.concat_map (fun (_, (codata : Codata_registry.t)) ->
    List.map (fun (observer : Codata_registry.observation) -> fst (destruct_constant observer.constant),observer) codata.observations) in
  let operators = Notation.mixfixes syntax.notation |> List.filter_map (fun notation ->
    Mixfix.case_constructors notation) in
  let direct result_type term =
    let head,inputs = strip_applications term in
    is_function head && type_equal (type_of term) result_type && not (List.exists contains inputs) in
  let rec guarded observation result_type term =
    if not (contains term) then true
    else if type_equal (type_of term) result_type then direct result_type term
    else match layer_form ~operators syntax observation term with
    | Bound (_,body) -> guarded observation result_type body
    | Case (_,branches,scrutinee) ->
        not (contains scrutinee) &&
        List.for_all (fun branch -> guarded observation result_type (snd (strip_abstractions branch))) branches
    | Mapped (_,mapper,source) ->
        let domain,_ = destruct_function_type (type_of mapper) in
        let entry = variant (free_variables term) (make_variable ("entry",domain)) in
        not (contains source) && guarded observation result_type
          (right_side (conclusion (beta_normalise_conversion (make_application (mapper,entry)))))
    | Constructed (_,head,arguments) ->
        List.length arguments = constructor_arity syntax head && List.for_all (guarded observation result_type) arguments
    | Other -> false in
  List.iter (fun theorem ->
    let theorem = specialise_all theorem in
    let rec premises theorem =
      if is_implication (conclusion theorem) then (
        let premise,_ = destruct_implication (conclusion theorem) in
        if contains premise then Refusal.refuse "cofun: a computation guard inspects the function being defined";
        premises (undischarge theorem)) else theorem in
    let equation = premises theorem |> conclusion in
    let observer,arguments = strip_applications (left_side equation) in
    (* Anything else is an unobserved value. *)
    let[@warning "-4"] result_type,observation = match observer,arguments with
     | Constant _,value :: indices when List.mem_assoc (fst (destruct_constant observer)) observers ->
         let head,inputs = strip_applications value in
         if not (is_function head) || List.exists contains (inputs @ indices) then
           Refusal.refuse "cofun: a computation rule must remove an observation of the new function";
         type_of value,List.assoc (fst (destruct_constant observer)) observers
     | _ -> Refusal.refuse "cofun: an unobserved value cannot be a computation rule" in
    let right = right_side equation in
    let safe = match observation.result with
      | Nested _ -> guarded observation result_type right
      | Value _ -> not (contains right)
      | Recursive _ -> not (contains right) || direct result_type right in
    if not safe then Refusal.refuse "cofun: a computation rule nests or inspects a recursive continuation") equations;
  equations
