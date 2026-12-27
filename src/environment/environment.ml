(** A local declaration builder. No operation installs ambient state: each
    builder owns its signature, notation and automation registrations. *)
type selection = { select : Kernel.term; update : Kernel.term; select_laws : Kernel.thm list; update_laws : Kernel.thm list }

[@@@warning "+4"]

type citation = Citable | Uncitable
(** Whether a proof may name a simplification procedure, as it names a fact. *)

type unusable_rules = Refuse_unusable | Ignore_unusable
(** What registration does with a simplifier or reasoner rule that automation
    cannot use: report it and change nothing, or leave it out. Written
    declarations refuse; certified morphisms of them may specialise a rule to
    one with no search pattern and leave it out. *)

type procedure =
  | Distinctness of Ident.t
  | Field_selection of { datatype : Ident.t; fields : selection list; eta : Kernel.thm option; field : int; overwrite : bool }
  | Structure_selection of { construct : Kernel.term; fields : selection list; field : int; overwrite : bool }
  | Enumeration_equality of { constructors : Kernel.term list; equations : Kernel.thm }

type operation =
  | Code of Code_registry.entry
  | Reflection of Reflection_registry.entry
  | Target_mapping of Target_mapping_package.t
  | Container_interface of Container_interface_registry.entry
  | Derivation of Derivation_registry.registration
  | Derived of Derivation_registry.result
  | Mixfixes of { activate : bool; mixfixes : Mixfix.t list }
  | Datatype of Ident.t * Datatype_registry.t
  | Fields of Ident.t * Datatype_registry.fields
  | Subterm of Ident.t * Datatype_registry.subterm
  | Codata of Ident.t * Codata_registry.t
  | View of Codata_view.t
  | Class of Class_registry.t
  | Instance of Class_registry.instance
  | Dictionaries of Ident.t * Ident.t list
  | Simps of Kernel.thm list
  | Opened_simps of Kernel.term list * Kernel.thm list
  | Procedure of { citation : citation; name : string; key : string option; operand : string option;
                   procedure : procedure option; conversion : Simp.simpset -> Conversion.conversion }
  | Congruences of Kernel.thm list
  | Rules of { kind : Attribute.t; theorems : Kernel.thm list }
  | Rule_set of Ident.t
  | Registered of { unusable : unusable_rules; attributes : Attribute.t list; theorems : Kernel.thm list }
  | Pattern of Pattern_alias.entry
  | Type_defaults of Ident.t * Type_default.default list
  | Type_alias of Type_alias.entry
  | Retained of { name : Ident.t; dictionaries : Ident.t list; code : Code_registry.entry option; simp : Kernel.thm option }

type checked
type unchecked

type reconstruction = ..

type 'validity state = {
  syntax : Syntax_context.t;
  simplifier : Simp.simpset;
  reasoner : Rules.ruleset;
  calculation : Calculation_rules.t;
  algebra : Kernel.thm list;
  recursion : Kernel.thm list;
  rule_sets : (Ident.t * Kernel.thm list) list;
  specs : Wp_rules.t;  (** Contracts used under separating frames. *)
  wp : Wp_rules.t;  (** Backward program-assertion rules. *)
  separation : Sep_rules.t;
  container_interfaces : Container_interface_registry.state;
  target_mappings : Target_mapping_registry.t;
  code : Code_registry.t;
  reflections : Reflection_registry.t;
  established : Algebra_laws.cache;
  reconstructions : reconstruction list;
  log : operation list;
}

type snapshot = checked state

type t = { mutable state : snapshot; owner : Domain.id; supporting : Container_interface_registry.entry list Lazy.t }

module type S = sig val environment : t end

let initial = { syntax = Logical_syntax.initial; simplifier = Simp.basic_ss; reasoner = Rules.empty_rs; calculation = Calculation_rules.empty;
                algebra = []; recursion = []; rule_sets = []; specs = Wp_rules.empty; wp = Wp_rules.empty; separation = Sep_rules.empty; container_interfaces = Container_interface_registry.empty;
                target_mappings = Target_mapping_registry.empty; code = Code_registry.empty;
                reflections = Reflection_registry.empty;
                established = Algebra_laws.cache (); reconstructions = []; log = [] }

let validated state =
  List.iter (Target_mapping_package.validate state.syntax.signature) (Target_mapping_registry.entries state.target_mappings);
  List.iter (Container_interface_registry.validate state.syntax.signature)
    (Container_interface_registry.entries state.container_interfaces);
  Derivation_registry.validate state.syntax.signature state.syntax.derivations;
  List.iter (Reflection_registry.validate state.syntax.signature) (Reflection_registry.entries state.reflections);
  {state with log = state.log}

let refine ?aliases ?classes ?simplifier ?reasoner ?established state =
  let syntax = Option.fold ~none:state.syntax ~some:(fun aliases -> {state.syntax with aliases}) aliases in
  let syntax = Option.fold ~none:syntax ~some:(fun classes -> {syntax with classes}) classes in
  {state with syntax; simplifier = Option.value simplifier ~default:state.simplifier;
              reasoner = Option.value reasoner ~default:state.reasoner;
              established = Option.value established ~default:state.established}

let relocate_syntax ~notation ~patterns ~type_aliases state =
  {state with syntax = {state.syntax with notation; patterns; type_aliases}}

let with_registries ?target_mappings ?reflections ?container_interfaces state =
  {state with target_mappings = Option.value target_mappings ~default:state.target_mappings;
              reflections = Option.value reflections ~default:state.reflections;
              container_interfaces = Option.value container_interfaces ~default:state.container_interfaces}

let with_signature signature state = {state with syntax = {state.syntax with signature}}

let create ?(supporting = lazy []) state = { state; owner = Domain.self (); supporting }

let check_owner environment =
  if Domain.self () <> environment.owner then invalid_arg "environment: operation outside the owning domain"

let snapshot environment = environment.state

let syntax environment = environment.state.syntax

let signature environment = (syntax environment).signature

(* {2 Operations}

   Each registration is an operation, performed on the builder's state and
   recorded in its log, so that the state is the one it extends with its
   log replayed.  Kernel declarations are the signature's own, not logged. *)

let perform_code environment entry =
  Code_registry.validate (signature environment) entry;
  environment.state <- {environment.state with code = Code_registry.register environment.state.code entry}

let perform_code_instance environment instance =
  environment.state <- {environment.state with code = Code_registry.register_instance environment.state.code instance}

let perform_reflection environment entry =
  Reflection_registry.validate (signature environment) entry;
  let reflections = Reflection_registry.register environment.state.reflections entry in
  if reflections != environment.state.reflections then
    environment.state <- {environment.state with reflections}

let perform_target_mapping environment entry =
  Target_mapping_package.validate (signature environment) entry;
  environment.state <- {environment.state with
    target_mappings = Target_mapping_registry.register environment.state.target_mappings entry}

let perform_container_interface environment entry =
  Container_interface_registry.validate (signature environment) entry;
  let container_interfaces = Container_interface_registry.register environment.state.container_interfaces entry in
  environment.state <- {environment.state with container_interfaces}

let update_derivations environment update =
  let syntax = environment.state.syntax in
  environment.state <- {environment.state with syntax = {syntax with derivations = update syntax.derivations}}

let perform_mixfixes environment ~activate mixfixes =
  let syntax = syntax environment in
  let notation = if activate then Notation.activate_mixfixes syntax.notation mixfixes
    else Notation.add_mixfixes syntax.notation mixfixes in
  environment.state <- { environment.state with syntax = { syntax with notation } }

let update_syntax environment update =
  environment.state <- { environment.state with syntax = update (syntax environment) }

let update_classes environment update =
  update_syntax environment (fun syntax -> { syntax with classes = update syntax.classes })

let perform_class environment class_ =
  update_classes environment (fun state -> Class_registry.register state class_);
  let simplifier = Simp.add_dictionary_type environment.state.simplifier class_.Class_registry.ty in
  environment.state <- { environment.state with simplifier }

(** The reasoner matches through the dictionaries the simplifier records,
    so that a generic rule meets an instance in both alike. *)
let with_simplifier state simplifier =
  { state with simplifier; reasoner = Rules.with_dictionaries state.reasoner (Simp.dictionaries simplifier) }

let perform_dictionaries environment name classes =
  update_classes environment (fun state -> Class_registry.register_dictionaries state name classes);
  let operation = Kernel.constant_symbol (signature environment) (Ident.to_string name) in
  (* A superclass coercion is registered after its class, which names it. *)
  let coercion = List.exists (fun (_, (class_ : Class_registry.t)) ->
      List.exists (fun (_, constant) -> Ident.to_string constant = Ident.to_string name) class_.superclasses)
      (Class_registry.classes (syntax environment).classes) in
  let simplifier = Simp.add_operations environment.state.simplifier [ operation ] in
  let simplifier = if not coercion then simplifier
    else Simp.add_coercions simplifier [ Kernel.make_constant (signature environment) (Ident.to_string name, []) ] in
  environment.state <- with_simplifier environment.state simplifier

let refuses = function Refuse_unusable -> true | Ignore_unusable -> false

let perform_simps unusable environment theorems =
  environment.state <- with_simplifier environment.state (Simp.addsimps ~strict:(refuses unusable) environment.state.simplifier theorems)

let perform_rules unusable environment kind theorems =
  let strict = refuses unusable in
  let update rules = match (kind : Attribute.t) with
    | Intro -> Rules.add_intros ~strict rules theorems
    | Elim -> Rules.add_elims ~strict rules theorems
    | Dest -> Rules.add_dests ~strict rules theorems
    | Split -> Rules.add_splits ~strict rules theorems
    | Simp | Cong | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec | Set _ ->
        invalid_arg "Environment: not a reasoner rule kind" in
  environment.state <- { environment.state with reasoner = update environment.state.reasoner }

let calculations environment update =
  environment.state <- {environment.state with calculation = update environment.state.calculation}

(* Laws are told apart by what they state, never by structural equality,
   which would walk their symbols' certificates. *)
module Laws = Stdlib.Set.Make (struct type t = Kernel.thm let compare = Syntax.compare_thm end)

(* A law registered twice, as by two imports that share an ancestor, is kept
   once, in the order of first registration. *)
let add_laws laws theorems =
  let known = ref (Laws.of_list laws) in
  match List.filter (fun theorem ->
      not (Laws.mem theorem !known) && (known := Laws.add theorem !known; true)) theorems with
  | [] -> laws
  | added -> laws @ added

let algebra_laws environment theorems =
  let algebra = add_laws environment.state.algebra theorems in
  if algebra != environment.state.algebra then
    environment.state <- {environment.state with algebra; established = Algebra_laws.cache ()}

let rule_set state name = List.assoc_opt name state.rule_sets

let perform_rule_set environment name =
  if Option.is_some (rule_set environment.state name) then
    Refusal.refuse ("rule set " ^ Ident.to_string name ^ " is already declared");
  environment.state <- {environment.state with rule_sets = environment.state.rule_sets @ [name, []]}

let set_members environment name theorems =
  match rule_set environment.state name with
  | None -> Refusal.refuse ("unknown rule set " ^ Ident.to_string name)
  | Some members ->
      let joined = add_laws members theorems in
      if joined != members then
        environment.state <- {environment.state with rule_sets = List.map (fun (set, members) ->
            set, if Ident.equal set name then joined else members) environment.state.rule_sets}

(* The head constant of a term, by name, if it has one. *)
let head_name term =
  let head = fst (Syntax.strip_applications term) in
  if Syntax.is_constant head then Some (fst (Syntax.destruct_constant head)) else None

(* A law registered [recursion] is a naturality law of an operation at a
   registered container's map, or a membership law between registered
   containers' memberships, whose conclusion may be a disjunction, as a
   member of [xs ++ ys] is a member of [xs] or of [ys]; anything else is
   refused when registered, so a recursive definition never meets a law it
   cannot read. *)
let register_recursion_laws environment theorems =
  let entries = Container_interface_registry.entries environment.state.container_interfaces in
  let names terms = List.filter_map head_name terms in
  let maps = names (List.map (fun (entry : Container_interface_registry.entry) -> entry.mapping) entries)
  and members = names (List.map (fun (entry : Container_interface_registry.entry) -> entry.member) entries) in
  let membership term = match head_name term with
    | Some name -> List.mem name members && List.length (snd (Syntax.strip_applications term)) = 2
    | None -> false in
  let naturality body =
    Syntax.is_equation body &&
    let left, right = Syntax.destruct_equation body in
    (* The operation is the same constant on both sides, at the instances
       of the image's and the source's element types. *)
    let before = snd (Syntax.strip_applications left) and after = snd (Syntax.strip_applications right) in
    Option.is_some (head_name left) && head_name left = head_name right && List.length before = List.length after &&
    let differing = List.filter (fun (a, b) -> not (Kernel.alpha_equal a b)) (List.combine before after) in
    (* The image [map f v] against [v], and the variable [G] against [E]. *)
    let reads (image, value) (variable, composite) =
      match Syntax.strip_applications image with
      | map, [ function_; stored ] ->
          Kernel.is_variable function_ && Kernel.is_variable stored && Kernel.alpha_equal stored value
          && (match head_name map with Some name -> List.mem name maps | None -> false)
          && Kernel.is_variable variable && Kernel.is_free_in variable composite && Kernel.is_free_in function_ composite
      | _ -> false in
    match differing with
    | [ first; second ] -> reads first second || reads second first
    | _ -> false in
  let member_law body =
    match Syntax.as_implication body with
    | Some (premise, conclusion) ->
        membership premise
        && List.for_all (fun alternative -> List.for_all membership (Syntax.strip_conjunctions alternative))
          (Syntax.strip_disjunctions conclusion)
    | None -> false in
  List.iter (fun theorem ->
      let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
      if not (naturality body || member_law body) then
        Refusal.refuse "recursion: expected the naturality of an operation in a registered container's map, \
                  op ⋯ G ⋯ (map f v) ⋯ = op ⋯ E ⋯ v ⋯ with E mentioning G and f, or a membership law, \
                  member y w ⇒ member a v, or a disjunction of such conclusions, between registered containers") theorems;
  let recursion = add_laws environment.state.recursion theorems in
  if recursion != environment.state.recursion then environment.state <- {environment.state with recursion}

(* Code equations present their head constant executably, replacing the
   presentation its declaration gives, for computation and code generation
   alike ({!Code_registry.register}). *)
let code_equations environment theorems =
  let refuse () = Refusal.refuse "code: expected unconditional equations headed by one constant" in
  (* The equations as a definition's presentation reads them: each one
     quantified on its own, the constant they compute standing as the
     function being defined. *)
  let rec equations quantified proposition =
    if Syntax.is_forall proposition then
      let variable, body = Syntax.destruct_forall proposition in equations (variable :: quantified) body
    else if Syntax.is_conjunction proposition then
      let left, right = Syntax.destruct_conjunction proposition in
      equations quantified left @ equations quantified right
    else if Syntax.is_equation proposition then
      [List.fold_left (fun body variable -> Syntax.make_forall (variable, body)) proposition quantified]
    else refuse () in
  List.iter (fun theorem ->
      let equations = equations [] (Kernel.conclusion theorem) in
      let head = match equations with
        | first :: _ -> fst (Syntax.strip_applications (Syntax.left_side (snd (Syntax.strip_forall first))))
        | [] -> refuse () in
      let name = match head with
        | Kernel.Constant (symbol, _) -> symbol.name
        | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ -> refuse () in
      (* A class-constrained constant's code equations either take its
         dictionaries as variables, presenting it at every instance, or
         apply it to one closed instance, presenting it only there. *)
      let dictionaries = List.length (Class_registry.dictionaries (syntax environment).classes name) in
      let prefix equation =
        let _, arguments = Syntax.strip_applications (Syntax.left_side (snd (Syntax.strip_forall equation))) in
        List.filteri (fun index _ -> index < dictionaries) arguments in
      let prefixes = List.map prefix equations in
      let instance = match prefixes with
        | first :: _ when List.length first = dictionaries
                          && List.exists (fun prefix -> not (List.for_all Kernel.is_variable prefix)) prefixes ->
            if List.for_all (fun prefix -> List.is_empty (List.concat_map Kernel.free_variables prefix)
                                           && List.equal Kernel.term_equal prefix first) prefixes
            then Some (Syntax.make_applications (head, first))
            else Refusal.refuse (Printf.sprintf "code: the dictionaries of the code equations for %s must be \
                                                 variables, or one closed instance for them all" name)
        | _ -> None in
      let call = Option.value ~default:head instance in
      let defined = Kernel.make_variable (name, Kernel.type_of call) in
      let rec replace term =
        if Kernel.term_equal term call then defined else match term with
        | Kernel.Constant _ | Variable _ -> term
        | Application (f, x, _) -> Kernel.make_application (replace f, replace x)
        | Abstraction (variable, body, _) -> Kernel.make_abstraction (Kernel.var_term variable, replace body) in
      (* A presentation is read by matching, so each left side must be
         the constant, or the constant at its instance, applied to
         variables and constructor patterns. *)
      let presentation =
        try
          let presentation = Match_spec.of_definition
              (Definition_spec.of_equations (Syntax.make_conjunctions (List.map replace equations))) in
          Match_validate.validate (syntax environment) presentation;
          presentation
        with Refusal.Refused {origin; reason} ->
          Refusal.refuse_as origin (Printf.sprintf "code: the left side of each code equation for %s must apply it to variables \
                                    and constructor patterns, as the equations of a fun do (%s)" name reason) in
      match instance with
      | Some call -> perform_code_instance environment (Code_registry.make_instance (signature environment) ~call ~equations:theorem)
      | None ->
          perform_code environment
            (Code_registry.make ~origin:Code_equations (signature environment) ~presentation ~equations:theorem
               ~kind:Plain ~witnesses:[]))
    theorems

let perform_registered unusable environment attributes theorems =
  let program_rules kind rules = match unusable with
    | Refuse_unusable -> Wp_rules.add ~kind environment.state.syntax rules theorems
    | Ignore_unusable -> Wp_rules.replay rules theorems in
  List.iter (function
      | Attribute.Simp -> perform_simps unusable environment theorems
      | Cong -> environment.state <- { environment.state with simplifier = Simp.addcongs environment.state.simplifier theorems }
      | (Intro | Elim | Dest | Split) as kind -> perform_rules unusable environment kind theorems
      | Trans -> calculations environment (fun rules -> Calculation_rules.add_trans rules theorems)
      | Sym -> calculations environment (fun rules -> Calculation_rules.add_sym rules theorems)
      | Algebra -> algebra_laws environment theorems
      | Code -> code_equations environment theorems
      | Recursion -> register_recursion_laws environment theorems
      | Set name -> set_members environment name theorems
      | Spec -> environment.state <- {environment.state with specs = program_rules "spec" environment.state.specs}
      | Wp -> environment.state <- {environment.state with wp = program_rules "wp" environment.state.wp}
      | Sep -> environment.state <- {environment.state with
                                     separation = Sep_rules.add environment.state.syntax environment.state.separation theorems})
    attributes

let perform_pattern environment entry =
  let syntax=environment.state.syntax in
  let name=Ident.to_string entry.Pattern_alias.name in
  if Pattern_alias.mem name syntax.patterns then Refusal.refuse ("pattern " ^ name ^ " is already declared");
  if Syntax_context.is_constructor syntax name then Refusal.refuse "a pattern alias cannot replace a constructor";
  let ty=Match_spec.type_of entry.Pattern_alias.pattern in
  let result=Kernel.make_variable("_·alias_result",ty) in
  Match_validate.validate syntax ~fixed:[result]
    {Match_spec.name=entry.name;signature=Syntax.make_function_type(ty,ty);
     clauses=[{arguments=[entry.pattern];guard=None;body=result}];context=[]};
  let patterns=Pattern_alias.add syntax.signature entry syntax.patterns in
  environment.state <- {environment.state with syntax={syntax with patterns}}

let perform_type_alias environment entry =
  let syntax = syntax environment in
  let name = Ident.to_string entry.Type_alias.name in
  if Type_alias.mem name syntax.type_aliases then Refusal.refuse ("type alias " ^ name ^ " is already declared");
  let type_aliases = Type_alias.add syntax.signature entry syntax.type_aliases in
  environment.state <- {environment.state with syntax = {syntax with type_aliases}}

(* What a locale definition keeps of its scope's registrations, outside it:
   the dictionaries it takes, its executable presentation and its rewrite. *)
let retained state ~name ~dictionaries ~code ~simp =
  let classes = if dictionaries = [] then state.syntax.classes
    else Class_registry.register_dictionaries state.syntax.classes name dictionaries in
  let code = match code with None -> state.code | Some entry -> Code_registry.register state.code entry in
  let simplifier = match simp with None -> state.simplifier | Some theorem -> Simp.addsimps state.simplifier [theorem] in
  {state with syntax = {state.syntax with classes}; code; simplifier}

let perform resolve environment = function
  | Code entry -> perform_code environment entry
  | Reflection entry -> perform_reflection environment entry
  | Target_mapping entry -> perform_target_mapping environment entry
  | Container_interface entry -> perform_container_interface environment entry
  | Derivation registration ->
      Derivation_registry.validate_registration (signature environment) registration;
      update_derivations environment (fun derivations -> Derivation_registry.register derivations registration)
  | Derived result ->
      Derivation_registry.validate_result (signature environment) result;
      update_derivations environment (fun derivations -> Derivation_registry.record derivations result)
  | Mixfixes {activate; mixfixes} -> perform_mixfixes environment ~activate mixfixes
  | Datatype (name, datatype) ->
      update_syntax environment (fun syntax -> {syntax with datatypes = Datatype_registry.register syntax.datatypes name datatype});
      (* The hypothesis of an induction through a container is read as
         its members' hypotheses. *)
      let readings = List.concat_map (fun (constructor : Datatype_registry.constructor) ->
          List.filter_map (function
              | Datatype_registry.Nested nesting -> Some nesting.Datatype_registry.every_member
              | Datatype_registry.Field _ | Datatype_registry.Rec -> None) constructor.arguments)
          datatype.Datatype_registry.constructors in
      if readings <> [] then
        environment.state <- with_simplifier environment.state (Simp.add_readings environment.state.simplifier readings)
  | Fields (name, fields) ->
      update_syntax environment (fun syntax ->
          {syntax with datatypes = Datatype_registry.register_fields syntax.datatypes name fields})
  | Subterm (name, subterm) ->
      update_syntax environment (fun syntax ->
          {syntax with datatypes = Datatype_registry.record_subterm syntax.datatypes name subterm})
  | Codata (name, codata) ->
      update_syntax environment (fun syntax -> {syntax with codata = Codata_registry.register syntax.codata name codata})
  | View view -> update_syntax environment (fun syntax -> {syntax with views = Codata_view.register syntax.views view})
  | Class class_ -> perform_class environment class_
  | Instance instance -> update_classes environment (fun state -> Class_registry.register_instance state instance)
  | Dictionaries (name, classes) -> perform_dictionaries environment name classes
  | Simps theorems -> perform_simps Ignore_unusable environment theorems
  | Opened_simps (variables, theorems) ->
      environment.state <- with_simplifier environment.state
          (Simp.addsimps_opened environment.state.simplifier variables theorems)
  | Procedure {citation; name; key; operand; procedure; conversion} ->
      (* A replay computes a described procedure again from its description. *)
      let conversion = match resolve, procedure with
        | Some resolve, Some procedure -> resolve environment procedure
        | _ -> conversion in
      environment.state <- with_simplifier environment.state
          (Simp.add_proc ~rule:true ~cited:(citation = Citable) ?operand environment.state.simplifier name key conversion)
  | Congruences theorems ->
      environment.state <- { environment.state with simplifier = Simp.addcongs environment.state.simplifier theorems }
  | Rules {kind; theorems} -> perform_rules Ignore_unusable environment kind theorems
  | Rule_set name -> perform_rule_set environment name
  | Registered {unusable; attributes; theorems} -> perform_registered unusable environment attributes theorems
  | Pattern entry -> perform_pattern environment entry
  | Type_defaults (name, defaults) ->
      update_syntax environment (fun syntax ->
          {syntax with type_defaults = Type_default.add syntax.signature (Ident.to_string name) defaults syntax.type_defaults})
  | Type_alias entry -> perform_type_alias environment entry
  | Retained {name; dictionaries; code; simp} ->
      environment.state <- retained environment.state ~name ~dictionaries ~code ~simp

(* The builder's state when [f] began, restored should [f] fail. *)
let transaction environment f =
  check_owner environment;
  let previous = environment.state in
  match f () with
  | result -> result
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      environment.state <- previous;
      Printexc.raise_with_backtrace error backtrace

(* An operation registers in several tables in turn, any of which may
   refuse it: it is performed whole and recorded, or leaves no trace, so
   the state is always the one its log replays to. *)
let perform_recorded resolve environment operation =
  perform resolve environment operation;
  environment.state <- {environment.state with log = operation :: environment.state.log}

let apply environment operation = transaction environment (fun () -> perform_recorded None environment operation)

let log state = List.rev state.log

let replay ~resolve environment operations =
  transaction environment (fun () -> List.iter (perform_recorded (Some resolve) environment) operations)

let retain state ~signature ~name ~dictionaries ~code ~simp =
  let state = retained state ~name ~dictionaries ~code ~simp in
  let operation = Retained {name; dictionaries; code; simp} in
  {state with syntax = {state.syntax with signature}; log = operation :: state.log}

let register_code environment entry = apply environment (Code entry)

let reflections environment = environment.state.reflections

let register_reflection environment entry = apply environment (Reflection entry)

let register_target_mapping environment entry = apply environment (Target_mapping entry)

let container_interfaces environment = environment.state.container_interfaces

(* The supporting interfaces join the registry for the call alone, each
   rechecked against this signature, and only where the registry has none
   for their type and parameter; the registry is then restored, as nothing
   the call does registers one. *)
let with_supporting_interfaces environment f =
  check_owner environment;
  let registry = environment.state.container_interfaces in
  let extended = List.fold_left (fun extended (entry : Container_interface_registry.entry) ->
      match Container_interface_registry.find extended ~value_type:entry.value_type ~parameter:entry.parameter with
      | Some _ -> extended
      | None ->
          Container_interface_registry.validate environment.state.syntax.signature entry;
          Container_interface_registry.register extended entry) registry (Lazy.force environment.supporting) in
  if extended == registry then f () else begin
    environment.state <- {environment.state with container_interfaces = extended};
    Fun.protect f ~finally:(fun () ->
        environment.state <- {environment.state with container_interfaces = registry})
  end

let reconstructed environment find = List.find_map find environment.state.reconstructions

let record_reconstruction environment reconstruction =
  check_owner environment;
  environment.state <- {environment.state with reconstructions = reconstruction :: environment.state.reconstructions}

let recursion_laws environment = environment.state.recursion

let separation_rules environment = environment.state.separation

let register_container_interface environment entry = apply environment (Container_interface entry)

let derivations environment = environment.state.syntax.derivations

let register_derivation environment registration = apply environment (Derivation registration)

let record_derivation environment result = apply environment (Derived result)

(* No type alias is named as a declared type. Only the types this
   declaration adds can newly clash, so only they are looked up, rather
   than every alias in scope at every declaration. *)
let declare environment declaration =
  check_owner environment;
  let before = signature environment in
  let signature, result = declaration before in
  let types, _ = Kernel.Signature.declared_since ~origin:before signature in
  List.iter (fun name ->
      if Type_alias.mem name (syntax environment).type_aliases then Refusal.refuse ("type alias " ^ name ^ " is already declared"))
    types;
  environment.state <- { environment.state with syntax = { (syntax environment) with signature } };
  result

let add_mixfixes ?(activate = false) environment mixfixes =
  if mixfixes <> [] then apply environment (Mixfixes {activate; mixfixes})

let datatypes environment = (syntax environment).datatypes

let register_datatype environment name datatype = apply environment (Datatype (name, datatype))

let register_fields environment name fields = apply environment (Fields (name, fields))

let record_subterm environment name subterm = apply environment (Subterm (name, subterm))

let classes environment = (syntax environment).classes

let register_codata environment name codata = apply environment (Codata (name, codata))

let register_view environment view = apply environment (View view)

let register_class environment class_ = apply environment (Class class_)

let register_instance environment instance = apply environment (Instance instance)

let register_dictionaries environment name classes = apply environment (Dictionaries (name, classes))

let add_simps environment theorems = apply environment (Simps theorems)

let add_opened_simps environment variables theorems = apply environment (Opened_simps (variables, theorems))

let add_proc ?(citation = Uncitable) ?operand ?procedure environment name key conversion =
  apply environment (Procedure {citation; name; key; operand; procedure; conversion})

let add_congs environment theorems = apply environment (Congruences theorems)

let declare_rule_set environment name = apply environment (Rule_set name)

let add_rules environment kind theorems = apply environment (Rules {kind; theorems})

let register ?(unusable = Refuse_unusable) environment attributes theorems =
  apply environment (Registered {unusable; attributes; theorems})

let register_pattern environment entry = apply environment (Pattern entry)

let register_type_defaults environment name defaults = apply environment (Type_defaults (name, defaults))

let register_type_alias environment entry = apply environment (Type_alias entry)

(* Each set's members in the order of first registration, the snapshots
   taken in order, as [algebra] laws are joined. *)
let join_rule_sets snapshots =
  let names = List.fold_left (fun names (name, _) -> if List.exists (Ident.equal name) names then names else name :: names)
      [] (List.concat snapshots) |> List.rev in
  List.map (fun name ->
      name, List.fold_left (fun members sets -> match List.assoc_opt name sets with
          | Some added -> add_laws members added
          | None -> members) [] snapshots) names

(* Each registry joins every snapshot at once: joined one import at a time,
   each would sort or search what it had accumulated so far again. What
   {!difference} keeps whole is joined from [whole] alone, each snapshot
   physically repeated there once. Should that join refuse a conflict, every
   snapshot is joined whole instead, to refuse it exactly as that join does;
   a refusal of the first join that the second does not repeat was no
   conflict, but a defect. *)
(* Signatures in decreasing order of their declarations: a join copies the
   smaller side into the larger, so the largest import's tables are kept and
   each other's are tested for inclusion in them first. The join is the same
   in any order. *)
let by_declarations signatures =
  List.stable_sort (fun left right ->
      Int.compare (Kernel.Signature.declarations right) (Kernel.Signature.declarations left)) signatures

let merge ?whole = function
  | [] -> invalid_arg "Environment.merge: no snapshot to join"
  | first :: rest as snapshots ->
      let every part = List.map part snapshots in
      let joined whole =
        let whole = List.rev (List.fold_left (fun distinct snapshot ->
            if List.memq snapshot distinct then distinct else snapshot :: distinct) [] whole) in
        let entire part = List.map part whole in
        {
          syntax = {
            signature = (match by_declarations (entire (fun snapshot -> snapshot.syntax.signature)) with
                | signature :: others -> List.fold_left Kernel.Signature.merge signature others
                | [] -> invalid_arg "Environment.merge: no whole snapshot to join");
            notation = Notation.merge (every (fun snapshot -> snapshot.syntax.notation));
            datatypes = Datatype_registry.merge (entire (fun snapshot -> snapshot.syntax.datatypes));
            codata = Codata_registry.merge (entire (fun snapshot -> snapshot.syntax.codata));
            views = Codata_view.merge (entire (fun snapshot -> snapshot.syntax.views));
            classes = Class_registry.merge ~whole:(entire (fun snapshot -> snapshot.syntax.classes))
                (every (fun snapshot -> snapshot.syntax.classes));
            aliases = Term_alias.merge (every (fun snapshot -> snapshot.syntax.aliases));
            type_aliases = Type_alias.merge (entire (fun snapshot -> snapshot.syntax.type_aliases));
            patterns = Pattern_alias.merge (every (fun snapshot -> snapshot.syntax.patterns));
            type_defaults = Type_default.merge (entire (fun snapshot -> snapshot.syntax.type_defaults));
            derivations = Derivation_registry.merge (every (fun snapshot -> snapshot.syntax.derivations));
          };
          simplifier = Simp.merge (every (fun snapshot -> snapshot.simplifier));
          reasoner = Rules.merge (every (fun snapshot -> snapshot.reasoner));
          calculation = Calculation_rules.merge (every (fun snapshot -> snapshot.calculation));
          algebra = add_laws first.algebra (List.concat_map (fun snapshot -> snapshot.algebra) rest);
          recursion = add_laws first.recursion (List.concat_map (fun snapshot -> snapshot.recursion) rest);
          rule_sets = join_rule_sets (every (fun snapshot -> snapshot.rule_sets));
          specs = Wp_rules.merge (every (fun snapshot -> snapshot.specs));
          wp = Wp_rules.merge (every (fun snapshot -> snapshot.wp));
          separation = Sep_rules.merge (every (fun snapshot -> snapshot.separation));
          container_interfaces = Container_interface_registry.merge (every (fun snapshot -> snapshot.container_interfaces));
          target_mappings = Target_mapping_registry.merge (every (fun snapshot -> snapshot.target_mappings));
          code = Code_registry.merge (entire (fun snapshot -> snapshot.code));
          reflections = Reflection_registry.merge (every (fun snapshot -> snapshot.reflections));
          established = Algebra_laws.cache ();
          reconstructions = [];
          log = [];
        } in
      let join whole = try joined whole with Context_merge.Conflict reason -> Refusal.refuse reason in
      let merged = match whole with
        | None -> join snapshots
        | Some whole ->
            match join whole with
            | merged -> merged
            | exception Refusal.Refused {reason; _} ->
                ignore (join snapshots);
                Internal_error.violated
                  ("Environment.merge: joining the whole snapshots refused what joining every snapshot accepts: " ^ reason) in
      (* An alias one import declares where another declares a type is a
         conflict between them, refused as the joins refuse theirs. *)
      List.iter (fun (_, entry) ->
          Type_alias.validate merged.syntax.signature entry)
        (Type_alias.bindings merged.syntax.type_aliases);
      List.iter (Container_interface_registry.validate merged.syntax.signature)
        (Container_interface_registry.entries merged.container_interfaces);
      Derivation_registry.validate merged.syntax.signature merged.syntax.derivations;
      List.iter (Reflection_registry.validate merged.syntax.signature) (Reflection_registry.entries merged.reflections);
      List.iter (Target_mapping_package.validate merged.syntax.signature) (Target_mapping_registry.entries merged.target_mappings);
      with_simplifier merged merged.simplifier

let forget_caches state =
  Algebra_laws.forget state.established;
  Simp.forget_indexes state.simplifier

(* What a theory registers itself is what its state has beyond the state its
   imports were joined into. The signature is the kernel's, with everything
   ever loaded, the datatype registry describes its type constructors, and
   the classes describe the types of their dictionaries: these stay whole, as
   the theorems an importer receives mention them. So do the defaults of
   constants' type variables, which belong to the constants, and the type
   aliases, whose canonical names name types as the signature's do; which
   spellings of them a scope reaches is its namespace's concern. *)
let whole_difference left right =
  let idents entries = List.map (fun (name, _) -> Ident.to_string name) entries in
  let keys entries = List.map fst entries in
  let names = List.equal String.equal in
  let operations dictionaries = List.map (fun (symbol : _ Kernel.symbol) -> symbol.name)
      (Dictionary_matching.operations dictionaries) in
  let checks = [
    "declarations", (fun () -> Kernel.Signature.same_declarations left.syntax.signature right.syntax.signature);
    "datatypes", (fun () -> names (idents (Datatype_registry.datatypes left.syntax.datatypes))
                    (idents (Datatype_registry.datatypes right.syntax.datatypes)));
    "codata", (fun () -> names (idents (Codata_registry.entries left.syntax.codata))
                 (idents (Codata_registry.entries right.syntax.codata)));
    "views", (fun () -> names (idents (Codata_view.entries left.syntax.views)) (idents (Codata_view.entries right.syntax.views)));
    "classes", (fun () -> Class_registry.same_whole left.syntax.classes right.syntax.classes);
    "type aliases", (fun () -> names (keys (Type_alias.bindings left.syntax.type_aliases))
                       (keys (Type_alias.bindings right.syntax.type_aliases)));
    "type defaults", (fun () -> names (Type_default.constants left.syntax.type_defaults)
                        (Type_default.constants right.syntax.type_defaults));
    "executable entries", (fun () -> List.compare_lengths (Code_registry.entries left.code) (Code_registry.entries right.code) = 0);
    "simplifier dictionaries", (fun () -> Simp.same_whole left.simplifier right.simplifier);
    "reasoner dictionaries", (fun () -> names (operations (Rules.dictionaries left.reasoner))
                                (operations (Rules.dictionaries right.reasoner)));
  ] in
  Option.map fst (List.find_opt (fun (_, alike) -> not (alike ())) checks)

let same_registrations left right =
  let same_thms = List.equal (fun a b -> Syntax.compare_thm a b = 0) in
  Notation.same_declarations left.syntax.notation right.syntax.notation
  && Class_registry.same_instances left.syntax.classes right.syntax.classes
  && List.equal (fun (name, a) (name', b) -> String.equal name name' && Kernel.alpha_equal a b)
    (Term_alias.bindings left.syntax.aliases) (Term_alias.bindings right.syntax.aliases)
  && List.equal (fun (name, a) (name', b) -> String.equal name name' && Pattern_alias.equal a b)
    (Pattern_alias.bindings left.syntax.patterns) (Pattern_alias.bindings right.syntax.patterns)
  && Derivation_registry.same_names left.syntax.derivations right.syntax.derivations
  && Simp.same_registrations left.simplifier right.simplifier
  && Rules.same_registrations left.reasoner right.reasoner
  && Calculation_rules.same left.calculation right.calculation
  && same_thms left.algebra right.algebra && same_thms left.recursion right.recursion
  && List.equal (fun (name, members) (name', members') -> Ident.equal name name' && same_thms members members')
    left.rule_sets right.rule_sets
  && Wp_rules.same left.specs right.specs && Wp_rules.same left.wp right.wp
  && List.equal (fun (a : Sep_rules.rule) (b : Sep_rules.rule) -> Syntax.compare_thm a.theorem b.theorem = 0)
    (Sep_rules.rules left.separation) (Sep_rules.rules right.separation)
  && Container_interface_registry.same_entries left.container_interfaces right.container_interfaces
  && Target_mapping_registry.same_names left.target_mappings right.target_mappings
  && Reflection_registry.same_names left.reflections right.reflections

let difference left right =
  let simplifier = Simp.difference left.simplifier right.simplifier in
  (* The reasoner matches through the simplifier's dictionaries
     ({!with_simplifier}); where both sides' do, so does the difference's,
     one record that a join of differences then joins once. *)
  let reasoner = Rules.difference left.reasoner right.reasoner in
  let shared state = Rules.dictionaries state.reasoner == Simp.dictionaries state.simplifier in
  let reasoner = if shared left && shared right then Rules.with_dictionaries reasoner (Simp.dictionaries simplifier)
    else reasoner in
  { syntax = {
      signature = left.syntax.signature;
      datatypes = left.syntax.datatypes;
      codata = left.syntax.codata;
      views = left.syntax.views;
      notation = Notation.difference left.syntax.notation right.syntax.notation;
      classes = Class_registry.difference left.syntax.classes right.syntax.classes;
      aliases = Term_alias.difference left.syntax.aliases right.syntax.aliases;
      type_aliases = left.syntax.type_aliases;
      patterns = Pattern_alias.difference left.syntax.patterns right.syntax.patterns;
      type_defaults = left.syntax.type_defaults;
      derivations = Derivation_registry.difference left.syntax.derivations right.syntax.derivations;
    };
    simplifier;
    reasoner;
    calculation = Calculation_rules.difference left.calculation right.calculation;
    algebra = if left.algebra == right.algebra then [] else
        (let known = Laws.of_list right.algebra in
         List.filter (fun law -> not (Laws.mem law known)) left.algebra);
    recursion = if left.recursion == right.recursion then [] else
        (let known = Laws.of_list right.recursion in
         List.filter (fun law -> not (Laws.mem law known)) left.recursion);
    (* A set the right has keeps only the members it lacks; one it lacks is
       declared on the left, and kept even with no members. *)
    rule_sets = if left.rule_sets == right.rule_sets then [] else List.filter_map (fun (name, members) ->
        match List.assoc_opt name right.rule_sets with
        | None -> Some (name, members)
        | Some known ->
            let known = Laws.of_list known in
            match List.filter (fun law -> not (Laws.mem law known)) members with
            | [] -> None
            | added -> Some (name, added)) left.rule_sets;
    specs = Wp_rules.difference left.specs right.specs;
    wp = Wp_rules.difference left.wp right.wp;
    separation = Sep_rules.difference left.separation right.separation;
    container_interfaces = Container_interface_registry.difference left.container_interfaces right.container_interfaces;
    target_mappings = Target_mapping_registry.difference left.target_mappings right.target_mappings;
    code = left.code;
    reflections = Reflection_registry.difference left.reflections right.reflections;
    established = Algebra_laws.cache ();
    reconstructions = [];
    log = [];
  }
