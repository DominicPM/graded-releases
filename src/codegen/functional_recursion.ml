[@@@warning "+4"]

open Graded
open Kernel
open Syntax

type helper = {code : Functional_ir.t; equations : thm list}
module Helper_terms = Map.Make (struct type t = term let compare = term_compare end)
type helper_choice = Selected_helper of helper | Ambiguous_helper
type helper_index = {code : Functional_ir.helper_index; selected : helper_choice Helper_terms.t}
let empty_helper_index = {code = Functional_ir.empty_helper_index; selected = Helper_terms.empty}
let index_helpers ~control helpers =
  Search_control.observe control @@ fun () ->
  let selected = List.fold_left (fun selected (helper : helper) ->
      Search_control.step control;
      let choice = if Helper_terms.mem helper.code.source selected then Ambiguous_helper else Selected_helper helper in
      Helper_terms.add helper.code.source choice selected) Helper_terms.empty helpers in
  let code = Functional_ir.index_helpers ~control (List.map (fun (helper : helper) -> helper.code) helpers) in
  {code; selected}

type t = { source : term; equations : thm list; body : term;
           totality : thm; correctness : thm; correspondence : thm; functional_induction : thm option;
           group : term list; helpers : helper list }
let source receipt = receipt.source
let group receipt = receipt.group
let equations receipt = receipt.equations
let body receipt = receipt.body
let totality receipt = receipt.totality
let correctness receipt = receipt.correctness
let functional_induction receipt = receipt.functional_induction
exception Refused of Problem.t
let refuse code message = raise (Refused (Problem.make code message))
(* The one recursion model package the retained declaring context, or else
   the checked theory, makes visible. Its constant names locate declarations
   that the package's own check ties to their shapes and laws. *)
let visible ~kind ~project ~name ~admit control world ?context theory =
  let models theory = List.filter_map project
      (Target_mapping_registry.entries (Theory.environment theory).target_mappings) in
  let candidates = match Option.map models context with
    | Some (_ :: _ as found) -> found
    | _ -> models theory in
  match candidates with
  | [] -> refuse Problem.RecursionModel ("no checked " ^ kind ^ " model package is imported")
  | _ :: _ :: _ -> refuse Problem.RecursionModel
      ("several " ^ kind ^ " model packages are visible: " ^ String.concat ", "
         (List.map (fun entry -> Ident.to_string (name entry)) candidates))
  | [entry] ->
      (try admit ~control ~bound:world (Theory.signature theory) entry
       with Refusal.Refused {reason = message; _} -> refuse Problem.RecursionModel message);
      entry
let model = visible ~kind:"recursion" ~project:Native_recursion_package.project
    ~name:(fun (entry : Native_recursion_package.entry) -> entry.name)
    ~admit:(fun ~control ~bound signature entry -> Native_recursion_package.admit ~control ~bound signature entry)
(* A recursion through a function-space field runs by the branching model, a
   package of its own kind, found as the finite model is. *)
let branching_model = visible ~kind:"branching recursion" ~project:Native_recursion_package.project_branching
    ~name:(fun (entry : Native_recursion_package.branching) -> entry.name)
    ~admit:(fun ~control ~bound signature entry -> Native_recursion_package.admit_branching ~control ~bound signature entry)

(* The statements proving a step that maps the function over a nested list,
   with the list's datatype, the parameters fixed throughout and the result
   variable. *)
type through = { mapped : term; results : term; list : Datatype.t; fixed_variables : term list; result : term }

type prepared = { body : term; exact : term; total : term; quantified : term list; value : term;
                  existence : term; datatype : Datatype.t; splits : thm list;
                  facts : thm list; distinctness : Constructor_distinctness.t list; step : term; defining : term list; general : term; fixed_count : int;
                  strengthened : (term * term list) option; functional_induction : thm option;
                  through : through option; helpers : helper list }

let apart = Extraction_proof.apart

(* An instance's injectivity and distinctness among a proof's facts: the
   rules it states, or the basis of its declaration's distinctness derived
   from an index, whose premises are admitted and whose procedure decides
   an equation of two constructions at any instance where the proof meets
   one, deriving no other rule. *)
let constructor_facts registry evidence add bases (datatype : Datatype.t) =
  let declared = Option.value ~default:datatype (Datatype_registry.declared_at registry datatype.ty) in
  (match Datatype_registry.distinctness declared with
   | Derived basis ->
       List.iter evidence (Constructor_distinctness.premises basis);
       if not (List.exists (fun (known : Constructor_distinctness.t) -> term_equal known.index basis.index) !bases)
       then bases := basis :: !bases
   | Stated _ -> List.iter add (Datatype.distinct datatype));
  List.iter add datatype.injective
let apply = Extraction_proof.apply_constant

(* Selected evidence is closed, of this signature and within the world. *)
let admit_evidence control world signature theorem =
  Search_control.step control;
  if not (Signature.admits signature theorem) then
    refuse Problem.RecursionSignature "selected recursion evidence belongs to another signature";
  if not (List.is_empty (hypotheses theorem) && List.is_empty (Kernel.context theorem)) then
    refuse Problem.RecursionOpen "selected recursion evidence has hypotheses or variable context";
  if not (World.leq (grade theorem) world) then
    refuse Problem.Grade "selected recursion evidence exceeds the requested world"

(* The actual selection of one recursive function: its equations and source.
   Its result may be of any type, a function included: the evidence equates
   whole results. *)
let admit_selection control world signature ~equations (code : Functional_ir.t) =
  List.iter (admit_evidence control world signature) (code.correspondence :: equations);
  if List.is_empty equations then refuse Problem.RecursionEquations "recursion admission needs the actual selected equations";
  if not (Signature.admits_term signature code.source && World.leq (term_support code.source) world) then
    refuse Problem.RecursionSignature "recursive source is unavailable in the requested signature or world"

(* Whether a nested argument is a function space into the datatype itself,
   a family of children indexed by its domain. *)
let family (nesting : Datatype_registry.nesting) =
  match as_function_type nesting.body with
  | Some (_, range) -> type_equal range nesting.hole
  | None -> false

(* [⊢ ∀values family. (∀r. values r = family r) ⇔ values = family] at a
   function type: a family of results that agrees with the function at
   every child is the family of the function's values. *)
let pointwise ty =
  let domain, _ = destruct_function_type ty in
  let values = make_variable ("values", ty) and family = make_variable ("family", ty)
  and member = make_variable ("r", domain) in
  let all = make_forall (member, make_equation (make_application (values, member), make_application (family, member)))
  and equal = make_equation (values, family) in
  let forward = Logic.discharge all (transitivity (Conversion.sym (Schemas.eta values))
      (transitivity (abstraction_congruence member (Logic.specialise member (Conversion.assumption all))) (Schemas.eta family)))
  and backward = Logic.discharge equal (Logic.generalise member
      (application_congruence (Conversion.assumption equal) (Conversion.reflexive member))) in
  Logic.generalise_list [values; family] (Logic.implication_antisymmetry_rule forward backward)

let rec strip (expression : Functional_ir.expression) arguments =
  (* Only an application has a head to strip. *)
  match[@warning "-4"] expression.node with Apply (f, x) -> strip f (x :: arguments) | _ -> expression, arguments

(* The application of the same head to all but the last [count] of the
   arguments an application passes. *)
let rec prefix (expression : Functional_ir.expression) count =
  if count = 0 then expression
  else match[@warning "-4"] expression.node with
    | Apply (f, _) -> prefix f (count - 1)
    | _ -> invalid_arg "prefix: fewer arguments than the count"

(* The source scrutinee and constructors of a match: a match of a codata
   view analyses the observed value by its view constructors. *)
(* Only an observed view has its own constructors. *)
let[@warning "-4"] analysed (matching : Functional_ir.matching) = match matching.view, matching.scrutinee.node with
  | Some constructors, Observe call -> call.observed, constructors
  | _ -> matching.scrutinee, List.map (fun (branch : Functional_ir.branch) -> branch.constructor) matching.branches

(* A case analysis of [scrutinee] through the eliminator its datatype
   registers, with the branches in the datatype's constructor order; the
   eliminator's checked equations are added as facts. A codata value
   analysed by its view constructors goes through the view's case
   combinator instead, with its computation, distinctness and injectivity
   laws as facts and its exhaustion as a split rule passed to [split]. *)
(* A constant's executable entry, registered in the context theory or else
   in the program's theory. *)
let registered ?context theory symbol =
  match Option.bind context (fun theory -> Code_registry.find (Theory.environment theory).code symbol) with
  | Some entry -> Some entry
  | None -> Code_registry.find (Theory.environment theory).code symbol

let materialize signature ~syntax ?context ~add ~split theory scrutinee branches result =
  let first = match branches with (constructor, _, _) :: _ -> constructor
    | [] -> refuse Problem.RecursionCase "a selected recursion match has no branches" in
  (* A context theory need not import the datatype a selected match
     analyses, such as the list of pending calls; the program's theory does. *)
  let constructor = Ident.of_string (fst (destruct_constant first)) in
  let ordered names = List.map (fun name ->
      match List.find_opt (fun (constructor, _, _) -> fst (destruct_constant constructor) = name) branches with
      | Some branch -> branch
      | None -> refuse Problem.RecursionCase "a selected recursion match does not cover every constructor") names in
  let view = match Codata_view.of_constructor syntax.Syntax_context.views constructor with
    | Some _ as found -> found
    | None -> Codata_view.of_constructor (Theory.syntax theory).views constructor in
  match view with
  | Some view ->
      let branches = ordered (Codata_view.constructor_names view) in
      let instance = type_match view.ty (type_of scrutinee) [] in
      List.iter add (view.case_simps @ view.distinct @ view.injective);
      split (instantiate_type_variables instance view.exhaust);
      let arguments = List.map (fun (_, fields, body) -> make_abstractions (fields, body)) branches in
      apply signature (fst (destruct_constant view.case)) (arguments @ [scrutinee]) result
  | None ->
  let datatype = match Datatype_registry.datatype_of_constructor_opt syntax.Syntax_context.datatypes constructor with
    | Some datatype -> datatype
    | None -> Datatype_registry.datatype_of_constructor (Theory.syntax theory).datatypes constructor in
  let name = fst (destruct_constant datatype.eliminator.combinator) in
  let branches = ordered (List.map (fun (declared : Datatype_registry.constructor) ->
      Ident.to_string declared.name) datatype.constructors) in
  let arguments = List.map (fun (_, fields, body) -> make_abstractions (fields, body)) branches in
  let term = apply signature name (arguments @ [scrutinee]) result in
  let operator, _ = strip_applications term in
  let identity = Syntax.symbol_of_constant operator in
  let entry = match registered ?context theory identity with Some entry -> entry
    | None -> refuse Problem.RecursionCase "the selected case combinator has no checked executable equations" in
  Code_registry.validate signature entry; add entry.equations;
  term

(* The identifiers of the locals free in an expression. *)
let rec free_locals (expression : Functional_ir.expression) =
  let without bound found = List.filter (fun id -> not (List.mem id bound)) found in
  let ids = List.map (fun (binding : Functional_ir.binding) -> binding.id) in
  (* A local is free; anything else is searched. *)
  match[@warning "-4"] expression.node with
  | Local binding -> [binding.id]
  | Lambda (binding, body) -> without [binding.id] (free_locals body)
  | Let definition -> free_locals definition.bound @ without [definition.binding.id] (free_locals definition.within)
  | Match matching -> free_locals matching.scrutinee @ List.concat_map (fun (branch : Functional_ir.branch) ->
      without (ids branch.fields) (free_locals branch.body)) matching.branches
  | Construct fields -> List.concat_map (fun (field : Functional_ir.codata_field) ->
      without (ids field.arguments) (free_locals field.result)) fields
  | _ -> List.concat_map free_locals (Functional_ir.children expression)

(* The calls in the body of a source lambda, which run once before the step
   continues, as if bound outside it, when none depends on a local bound
   within the lambda: their value is the same at every application. *)
let invariant control (lambda : Functional_ir.expression) call =
  Search_control.step control;
  let outside = free_locals lambda in
  List.for_all (fun id -> List.mem id outside) (free_locals call)

(* A local definition [let x = v in b], or the redex [(λx. b) v], as the
   bound local [x], the value [v], the body [b] and the definition's
   combinator, if it has one. *)
let local_binding (expression : Functional_ir.expression) =
  (* Only a let or a redex binds. *)
  match[@warning "-4"] expression.node with
  | Let definition -> Some (definition.binding, definition.bound, definition.within, Some definition.combinator)
  | Apply ({node = Lambda (binding, within); _}, bound) -> Some (binding, bound, within, None)
  | _ -> None

(* The checked definition [⊢ c = λa f. f a] of the combinator of a local
   definition, the source term [term], which a step keeps around the
   account of its body. *)
let local_definition ~world ~add signature term =
  match Local_definition.recognise ~world signature term with
  | Some local -> add local.definition
  | None -> refuse Problem.RecursionModel "a local definition of the step is not a checked local definition"

(* Whether [target] is [expression] itself or one of its subexpressions. *)
let rec within target (expression : Functional_ir.expression) =
  target == expression || List.exists (within target) (Functional_ir.children expression)

(* [term] with every occurrence of [source] replaced by [value], where no
   abstraction binds a variable of either; [None] if there is none. *)
let replace_occurrences source value term =
  let blocked = free_variables source @ free_variables value and found = ref false in
  let rec replace term =
    if term_equal term source then begin found := true; value end
    else match term with
      | Application (f, x, _) -> make_application (replace f, replace x)
      | Abstraction (variable, body, _) when not (List.exists (term_equal (var_term variable)) blocked) ->
          make_abstraction (var_term variable, replace body)
      | Abstraction _ | Variable _ | Constant _ -> term in
  let replaced = replace term in
  if !found then Some replaced else None

(* The source term of an expression without calls, except that each
   replaced expression stands for its given value. *)
let rec pure control materialize replacements (expression : Functional_ir.expression) =
  Search_control.step control;
  let pure = pure control materialize in
  match List.find_opt (fun (target, _) -> expression == target) replacements with
  | Some (_, value) -> value
  | None -> match expression.node with
    (* A selected operation is its source term applied to its operands; the
       program's operation selection is validated separately. *)
    | Operation (operation, operands) -> make_applications (Functional_operation.source operation,
        List.map (pure replacements) operands)
    (* A restriction stands for its source element. A call within its
       carrier value occurs in the element as that call's source term, which
       the call's value replaces there. *)
    | Restrict restriction ->
        List.fold_left (fun element (target, value) ->
            if not (within target restriction.value) then element else
              match replace_occurrences (pure [] target) value element with
              | Some element -> element
              | None -> refuse Problem.RecursionSubtype
                  "a call within a restriction into a subtype does not occur in the element it stands for")
          restriction.element replacements
    | Represent (subtype, element) -> make_application (subtype.rep, pure replacements element)
    | Measure measurement -> Functional_ir.measured (pure replacements) measurement
    | Present presentation -> presentation.presented
    | Construct _ -> refuse Problem.RecursionCodata
        "a corecursive construction is accounted for by its guarded calls, not as a finite call computation"
    | Observe call -> make_applications (call.observation.constant,
        List.map (pure replacements) (call.observed :: call.indices))
    | Local binding -> binding.variable
    | Global constant -> constant
    | Erased value -> value
    | Apply (f, x) -> make_application (pure replacements f, pure replacements x)
    | Lambda (binding, body) -> make_abstraction (binding.variable, pure replacements body)
    | Let definition -> make_applications (definition.combinator, [pure replacements definition.bound;
        make_abstraction (definition.binding.variable, pure replacements definition.within)])
    | Match matching ->
        let scrutinee, constructors = analysed matching in
        let scrutinee = pure replacements scrutinee in
        let branches = List.map2 (fun constructor (branch : Functional_ir.branch) ->
            constructor, List.map (fun (field : Functional_ir.binding) -> field.variable) branch.fields,
            pure replacements branch.body) constructors matching.branches in
        materialize scrutinee branches expression.ty

(* One pass over the IR collects the variables to avoid, the arguments of
   every saturated call of a constant [callee] accepts, and the fields bound
   by every match on a variable, which select a structural input. *)
let survey control ~callee ?body (code : Functional_ir.t) =
  let avoid = ref (List.map (fun (binding : Functional_ir.binding) -> binding.variable) code.parameters) in
  let calls = ref [] and matched = ref [] in
  let pending = ref [Option.value ~default:code.body body, false] in
  while not (List.is_empty !pending) do
    Search_control.step control;
    match !pending with
    | [] -> ()
    | (expression, spine) :: rest ->
        pending := rest;
        if not spine then begin
          let head, arguments = strip expression [] in
          (* Only a global head can be a recursive call. *)
          match[@warning "-4"] head.node with
          | Global constant when callee constant -> calls := (constant, arguments) :: !calls
          | _ -> ()
        end;
        (match expression.Functional_ir.node with
         | Local binding -> avoid := binding.variable :: !avoid
         | Global _ -> ()
         | Erased value -> avoid := List.rev_append (free_variables value) !avoid
         | Apply (f, x) -> pending := (f, true) :: (x, false) :: !pending
         | Operation (_, operands) -> pending := List.map (fun operand -> operand, false) operands @ !pending
         | Observe call -> pending := List.map (fun operand -> operand, false) (call.observed :: call.indices) @ !pending
         | Represent (_, element) -> pending := (element, false) :: !pending
         | Measure measurement -> pending := (measurement.dictionary, false) :: !pending
         | Present presentation -> pending := (presentation.computed, false) :: !pending
         | Construct fields ->
             List.iter (fun (field : Functional_ir.codata_field) ->
                 avoid := List.rev_append (List.map (fun (index : Functional_ir.binding) -> index.variable) field.arguments) !avoid;
                 pending := (field.result, false) :: !pending) fields
         | Restrict restriction ->
             avoid := List.rev_append (free_variables restriction.element) !avoid;
             pending := (restriction.value, false) :: !pending
         | Lambda (binding, body) -> avoid := binding.variable :: !avoid; pending := (body, false) :: !pending
         | Let definition ->
             avoid := definition.binding.variable :: !avoid;
             pending := (definition.bound, false) :: (definition.within, false) :: !pending
         | Match matching ->
             (* Only a local scrutinee records what it matches. *)
             (match[@warning "-4"] matching.scrutinee.node with
              | Local binding -> matched := (binding.variable, matching.branches) :: !matched
              | _ -> ());
             List.iter (fun (branch : Functional_ir.branch) ->
                 avoid := List.rev_append (List.map (fun (field : Functional_ir.binding) -> field.variable) branch.fields) !avoid;
                 pending := (branch.body, false) :: !pending) matching.branches;
             pending := (matching.scrutinee, false) :: !pending)
  done;
  !avoid, !calls, !matched

let prepare_as ~curried control world ?context ?syntax ~contexts ~helpers ~equations theory (code : Functional_ir.t) =
  let signature = Theory.signature theory in
  let evidence = admit_evidence control world signature in
  admit_selection control world signature ~equations code;
  let analysis, used =
    if Helper_terms.is_empty helpers.selected then code.body, []
    else match Functional_ir.expand_callbacks ~control ~callee:code.source
        ~helpers:helpers.code code with
      | Ok result -> result
      | Error problems -> raise (Refused (Internal_error.head problems)) in
  let helpers = List.map (fun (used : Functional_ir.t) ->
      match Helper_terms.find_opt used.source helpers.selected with
      | Some (Selected_helper helper) when helper.code == used ->
          admit_selection control world signature ~equations:helper.equations helper.code;
          helper
      | Some (Selected_helper _ | Ambiguous_helper) | None -> refuse Problem.RecursionExpansionSelection
          "a callback analysis does not retain its exact selected helper") used in
  let environment = Environment.create (Theory.environment theory) in
  let datatype_at = Datatype.at_type (Environment.datatypes environment) in
  let datatype_of (parameter : Functional_ir.binding) = datatype_at parameter.ty in
  let avoid, self_calls, matched = survey control ~callee:(term_equal code.source) ~body:analysis code in
  let avoid = ref avoid and self_calls = List.map snd self_calls in
  let fields_of keep (datatype : Datatype.t) variable = List.concat_map (fun (scrutinee, branches) ->
      if not (term_equal scrutinee variable) then [] else
        List.concat_map (fun (branch : Functional_ir.branch) ->
            match List.find_opt (fun (constructor : Datatype.constructor) ->
                term_equal constructor.constant branch.constructor) datatype.constructors with
            | Some constructor when List.length constructor.arguments = List.length branch.fields ->
                List.filter_map (fun (kind, (field : Functional_ir.binding)) ->
                    if keep kind then Some field else None)
                  (List.combine constructor.arguments branch.fields)
            | _ -> []) branches) matched in
  let recursive_fields = fields_of (function Datatype.Rec -> true | Field _ | Nested _ -> false) in
  (* The function-space fields, each a family of children indexed by its
     domain, as [k] of a [Node i k] whose children are [k r]. *)
  let family_fields = fields_of (function Datatype.Nested nesting -> family nesting | Rec | Field _ -> false) in
  (* The field [k] a structural argument [k r] applies, if it is one. *)
  (* Only a field applied to a local is a family member. *)
  let[@warning "-4"] family_member (argument : Functional_ir.expression) = match argument.node with
    | Apply ({node = Local field; _}, {node = Local _; _}) -> Some field
    | _ -> None in
  (* Whether a local is one of the given fields: the same binding, not merely
     one of the same name and type, as a lambda's [u] is not the field [u] of
     a branch elsewhere in the body. *)
  let among fields (local : Functional_ir.binding) =
    List.exists (fun (field : Functional_ir.binding) -> field.id = local.id) fields in
  let arity = List.length code.parameters in
  (* The operation a nested call maps over a container: the function at its
     unchanged leading parameters, [f fixed], taking the input next and then
     any trailing parameters, or its eta-expansion [λt u₁ … uₖ. f fixed t u₁
     … uₖ], taking the input [t] at the position after the fixed parameters,
     followed by the trailing parameters [u₁ … uₖ]. The position of the
     input, if the shape fits. *)
  let operation_position (operation : Functional_ir.expression) =
    (* Only a lambda binds a parameter. *)
    let[@warning "-4"] rec binders (expression : Functional_ir.expression) found = match expression.node with
      | Lambda (binding, body) -> binders body (binding :: found)
      | _ -> List.rev found, expression in
    let bound, applied = binders operation [] in
    let head, arguments = strip applied [] in
    (* Only the parameter's own binding passes it unchanged; a shadowing
       binder of the same name holds another value. *)
    let[@warning "-4"] passes index (argument : Functional_ir.expression) = match argument.node with
      | Local binding -> binding.id = (Internal_error.nth code.parameters index).id
      | _ -> false in
    let fixed_count = if List.is_empty bound then List.length arguments else arity - List.length bound in
    let fixed = List.filteri (fun index _ -> index < fixed_count) arguments
    and supplied = List.filteri (fun index _ -> index >= fixed_count) arguments in
    (* Only a self call with enough arguments counts. *)
    match[@warning "-4"] head.node with
    | Global self when term_equal self code.source && fixed_count >= 0 && fixed_count < arity
                       && List.length arguments = fixed_count + List.length bound
                       && List.for_all Fun.id (List.mapi passes fixed)
                       && List.for_all2 (fun (binding : Functional_ir.binding) (argument : Functional_ir.expression) ->
                           match argument.node with Local local -> local.id = binding.id | _ -> false) bound supplied ->
        Some fixed_count
    | _ -> None in
  (* The input position of a call mapped with trailing parameters, whose
     result at each element is the function of those parameters. *)
  let curried_position =
    let found = ref None and pending = ref [analysis] in
    while not (List.is_empty !pending) do
      Search_control.step control;
      let expression = Internal_error.head !pending in
      pending := Internal_error.tail !pending;
      (* Only a global applied to an operation and a value is a map. *)
      (match[@warning "-4"] strip expression [] with
       | {node = Global _; _}, [operation; _] ->
           (match operation_position operation with
            | Some index when index < arity - 1 && Option.is_none !found -> found := Some index
            | _ -> ())
       | _ -> ());
      pending := Functional_ir.children expression @ !pending
    done;
    !found in
  (* Select a datatype parameter whose self calls target its fields or the
     fields of those fields; the branch-sensitive check below verifies the
     actual path. Otherwise use the first candidate for a decrease diagnosis. *)
  let candidates = List.filter_map (fun (index, parameter) ->
      Option.map (fun datatype -> index, parameter, datatype) (datatype_of parameter))
      (List.mapi (fun index parameter -> index, parameter) code.parameters) in
  let decreasing (index, (parameter : Functional_ir.binding), datatype) =
    let immediate = recursive_fields datatype parameter.variable in
    let fields = immediate @ List.concat_map (fun (field : Functional_ir.binding) ->
        recursive_fields datatype field.variable) immediate in
    let families = family_fields datatype parameter.variable in
    (* A partial call passing exactly the parameters before the candidate
       is the operation a nested call maps over the candidate's children.
       A curried step may also be called at the candidate without the
       parameters after it, as [f n] is passed to a function that applies
       it. *)
    List.for_all (fun arguments -> List.length arguments = index ||
        (List.length arguments = arity || curried && List.length arguments > index) &&
        let argument = Internal_error.nth arguments index in
        (* Only a local or family member can be a field. *)
        match[@warning "-4"] argument.Functional_ir.node, family_member argument with
        | Local binding, _ -> among fields binding
        | _, Some field -> among families field
        | _ -> false) self_calls in
  let forced = Option.bind curried_position (fun index ->
      List.find_opt (fun (candidate, _, _) -> candidate = index) candidates) in
  (* Whether an argument is the parameter itself: its own binding, or the
     constructor a case on it matched, applied to exactly that branch's
     fields, each passed itself in the same sense, as [g # gs] of a clause
     [f (b # c # bs) (g # gs)] is, and [g # h # gs] of a clause
     [f (b # c # bs) (g # h # gs)], whose second field is rebuilt from the
     case on it. The fields are bound in that branch alone, so a call
     passing them is within it, where the parameter is that construction.
     A constructor without fields, such as [False], says nothing of the
     branch a call is in. *)
  let rec passes_parameter (parameter : Functional_ir.binding) (argument : Functional_ir.expression) =
    let head, fields = strip argument [] in
    (* Only a local or a constructor applied to locals is the parameter. *)
    match[@warning "-4"] argument.node, head.node with
    | Local binding, _ -> binding.id = parameter.id
    | _, Global constructor ->
        List.exists (fun (scrutinee, branches) ->
            term_equal scrutinee parameter.variable
            && List.exists (fun (branch : Functional_ir.branch) ->
                term_equal branch.constructor constructor
                && not (List.is_empty fields)
                && List.compare_lengths branch.fields fields = 0
                && List.for_all2 passes_parameter branch.fields fields)
              branches) matched
    | _ -> false in
  (* Without a structural decrease, the recursion is well-founded on a
     parameter that some self call changes: one passed through unchanged,
     such as a fixed base, cannot be the input that descends. *)
  let changing (index, (parameter : Functional_ir.binding), _) = List.exists (fun arguments ->
      List.length arguments = arity && not (passes_parameter parameter (Internal_error.nth arguments index))) self_calls in
  (* Of the changing parameters, prefer one the body matches on: the step is
     defined at its constructors, and the functional induction's cases are
     its cases. Euclid's [gcd a b] matches on [b], which descends, while [a]
     changes too. *)
  let matched_on (_, (parameter : Functional_ir.binding), _) =
    List.exists (fun (scrutinee, _) -> term_equal scrutinee parameter.variable) matched in
  (* A curried step returns the function of the parameters after its input,
     so a case on one of them is within that function, and a self call
     reading the fields of one of its branches cannot run before it: the
     step has no account of such a call. Of several decreasing parameters,
     prefer one that no such case follows. A step on the count [n] of
     [f j n x], whose clauses match [j] and [n] and whose self call
     [f j' n'] is mapped inside a lambda over parts of [x], cases on [j] as
     on an accumulator; a step on [j] would case on [n] within the function
     it returns. *)
  let rec calls_within (expression : Functional_ir.expression) =
    Search_control.step control;
    (* Only a global can be the function; anything else is searched. *)
    match[@warning "-4"] (fst (strip expression [])).node with
    | Global constant when term_equal constant code.source -> [expression]
    | _ -> List.concat_map calls_within (Functional_ir.children expression) in
  let cased_for_calls (parameter : Functional_ir.binding) = List.exists (fun (scrutinee, branches) ->
      term_equal scrutinee parameter.variable
      && List.exists (fun (branch : Functional_ir.branch) ->
          let fields = List.map (fun (field : Functional_ir.binding) -> field.id) branch.fields in
          List.exists (fun call -> List.exists (fun id -> List.mem id fields) (free_locals call)) (calls_within branch.body))
        branches) matched in
  let cases_within (index, _, _) = not curried || List.for_all (fun (later, parameter) ->
      later <= index || not (cased_for_calls parameter)) (List.mapi (fun later parameter -> later, parameter) code.parameters) in
  let descending = match List.find_opt (fun candidate -> decreasing candidate && cases_within candidate) candidates with
    | Some _ as found -> found
    | None -> List.find_opt decreasing candidates in
  let position, input, datatype =
    match forced, descending,
          List.find_opt (fun candidate -> changing candidate && matched_on candidate) candidates,
          List.find_opt changing candidates, candidates with
    | Some chosen, _, _, _, _ | None, Some chosen, _, _, _ | None, None, Some chosen, _, _
    | None, None, None, Some chosen, _ | None, None, None, None, chosen :: _ -> chosen
    | None, None, None, None, [] -> refuse Problem.RecursionInput "no explicit parameter has a checked datatype induction principle" in
  (* A function mapped over a nested argument with parameters after its
     input, or called inside a lambda at arguments after the input that the
     lambda binds, is accounted for curried: its value at the leading
     parameters and the input is the function of the trailing parameters
     after it, which the step returns. *)
  let trailing = if Option.is_some forced || curried then List.filteri (fun index _ -> index > position) code.parameters else [] in
  let trailing_variables = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) trailing in
  let result_ty = List.fold_right (fun (parameter : Functional_ir.binding) ty -> make_function_type (parameter.ty, ty))
      trailing code.body.ty in
  let returned term = make_abstractions (trailing_variables, term) in
  (* The other parameters either pass through every self call unchanged, so
     the body closes over them, or change at some call: such accumulators are
     paired with the structural input as the state each step receives. *)
  let others = List.filteri (fun index _ -> index < position || (index > position && List.is_empty trailing)) code.parameters in
  let unchanged index (parameter : Functional_ir.binding) = List.for_all (fun arguments ->
      List.length arguments <> arity || passes_parameter parameter (Internal_error.nth arguments index)) self_calls in
  let accumulating = List.filteri (fun index parameter ->
      index <> position && List.memq parameter others && not (unchanged index parameter)) code.parameters in
  let syntax = Option.value ~default:(Theory.syntax (Option.value ~default:theory context)) syntax in
  let syntax = {syntax with Syntax_context.signature = signature} in
  let facts = ref [] in
  let add theorem = evidence theorem; facts := theorem :: !facts in
  List.iter (fun (helper : helper) -> List.iter add (Extraction_proof.complete_equations ~control syntax helper.equations)) helpers;
  (* Calls on the children [k r] of a function-space field [k] form a
     family indexed by the field's domain, which runs by the branching
     model; every other recursion runs by the finite model. *)
  let families = family_fields datatype input.variable in
  let index = List.find_map (fun arguments ->
      match family_member (Internal_error.nth arguments position) with
      | Some field when among families field -> Some (fst (destruct_function_type field.ty))
      | _ -> None) (List.filter (fun arguments -> List.length arguments = arity) self_calls) in
  let branching = Option.map (fun index -> index, branching_model control world ?context theory) index in
  let finite = lazy (model control world ?context theory) in
  let law role = add (Native_recursion_package.find (Lazy.force finite) role).theorem in
  (match branching with
   | Some (_, branching) ->
       if not (List.is_empty accumulating) then
         refuse Problem.RecursionBranching "a recursion through a function-space field passes no changing argument";
       List.iter (fun role -> add (Native_recursion_package.find_branching branching role).theorem) [Settle; Branch]
   | None -> law Return; law Recur);
  (* A family of results equal to the function's values at every child of a
     field is the family of those values: [⊢ ∀fixed values k. (∀r. values r
     = f fixed (k r)) ⇔ values = (λr. f fixed (k r))]. Its left side
     mentions the function, so it rewrites no other equation. *)
  Option.iter (fun index ->
      let family = make_function_type (index, result_ty) in
      let field = apart !avoid "family" (make_function_type (index, input.ty)) in
      let member = apart (field :: !avoid) "member" index in
      let values = apart (field :: member :: !avoid) "values" family in
      let children = make_abstraction (member, make_applications (code.source,
          List.mapi (fun at (parameter : Functional_ir.binding) ->
              if at = position then make_application (field, member) else parameter.variable) code.parameters)) in
      let fixed = List.filter_map (fun (parameter : Functional_ir.binding) ->
          if term_equal parameter.variable input.variable then None else Some parameter.variable) code.parameters in
      add (Logic.generalise_list (fixed @ [values; field])
             (Conversion.beta_rule (Logic.specialise_list [values; children] (pointwise family))))) index;
  (* A step receives the structural input alone, or the right-nested tuple of
     the input and its accumulators, built from the theory's own products. *)
  let (module Tuple : Tuple.S) = Theory.tuple theory in
  let tuple values = Tuple.tuple values in
  let state_of input accumulators =
    if not (List.is_empty accumulators) then begin
      add Tuple.Product.fst_pair; add Tuple.Product.snd_pair
    end;
    tuple (input :: accumulators) in
  let state = state_of input.variable (List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) accumulating) in
  let state_ty = type_of state in
  if Option.is_some branching && not (List.is_empty trailing) then
    refuse Problem.RecursionBranching "a recursion through a function-space field takes no trailing parameters";
  let computation = try (match branching with
      | Some (index, branching) -> make_type signature (branching.computation, [state_ty; result_ty; index])
      | None -> make_type signature ((Lazy.force finite).computation, [state_ty; result_ty]))
    with Refusal.Refused _ -> refuse Problem.RecursionModel "the checked recursion computation type is unavailable" in
  let relation = match branching with
    | Some (_, branching) -> branching.relation
    | None -> (Lazy.force finite).relation in
  let make name arguments result = apply signature name arguments result in
  let visit () = Search_control.step control in
  (* The exhaustion of each codata view a step analyses, as a split rule. *)
  let view_splits = ref [] in
  let split theorem = if not (List.exists (fun known -> compare_thm known theorem = 0) !view_splits) then begin
      evidence theorem; view_splits := theorem :: !view_splits
    end in
  let materialize = materialize signature ~syntax ?context ~add ~split theory in
  let fresh name ty =
    let variable = apart !avoid name ty in
    avoid := variable :: !avoid;
    variable in
  (* The self calls that the model's bind has already run in the step being
     compiled, each with the variable bound to its actual result: within
     the bind's continuation such a call is that value and makes no call. *)
  let sequenced_calls = ref [] in
  let pure replacements expression = pure control materialize (replacements @ !sequenced_calls) expression in
  (* A call of the function on every element of a nested argument, through
     its container's public map: [map (f fixed) children], with the input
     the last parameter and every other parameter passed unchanged. *)
  let nestings = List.concat_map (fun (constructor : Datatype.constructor) ->
      List.filter_map (function Datatype.Nested nesting -> Some nesting | Rec | Field _ -> None) constructor.arguments)
      datatype.constructors in
  let through = ref [] in
  let operation = ref None in
  let mapped (expression : Functional_ir.expression) =
    (* Only a mapped global call has children. *)
    match[@warning "-4"] strip expression [] with
    | {node = Global constant; _}, [mapped_operation; children]
      when operation_position mapped_operation = Some position
           && List.length trailing = arity - 1 - position ->
        List.find_opt (fun (nesting : Datatype_registry.nesting) ->
            is_constant nesting.map && fst (destruct_constant nesting.map) = fst (destruct_constant constant)) nestings
        |> Option.map (fun nesting -> operation := Some mapped_operation; nesting, children)
    | _ -> None in
  (* The family of calls [λr. f fixed (k r)] on the children of a
     function-space field [k], with every other parameter passed unchanged:
     the field, when a lambda of [r] is exactly such a family. *)
  let through_family = ref [] in
  let descendants (binding : Functional_ir.binding) (body : Functional_ir.expression) =
    (* Only a branching self call is a bounded result. *)
    match[@warning "-4"] branching, strip body [] with
    | Some _, ({node = Global self; _}, arguments) when term_equal self code.source && List.length arguments = arity ->
        let passes index (argument : Functional_ir.expression) = index = position || match argument.node with
          | Local local -> local.id = (Internal_error.nth code.parameters index).id
          | _ -> false in
        (match (Internal_error.nth arguments position).node with
         | Apply ({node = Local field; _} as family, {node = Local member; _})
           when member.id = binding.id && field.id <> binding.id && List.for_all Fun.id (List.mapi passes arguments) ->
             Some family
         | _ -> None)
    | _ -> None in
  (* The arguments a call passes up to the input: all of them, unless the
     step is curried. *)
  let width = arity - List.length trailing in
  let rec calls (expression : Functional_ir.expression) =
    visit ();
    if List.mem_assq expression !sequenced_calls then [] else
    let head, arguments = strip expression [] in
    (* A mapped or self call is handled apart; anything else is searched. *)
    match[@warning "-4"] mapped expression, head.node with
    | Some (nesting, children), _ ->
        if not (List.is_empty (calls children)) then
          refuse Problem.RecursionDecrease "the elements of a mapped call depend on the result of another call";
        if not (List.mem_assq expression !through) then through := (expression, nesting) :: !through;
        [expression, children, []]
    | None, Global constant when term_equal constant code.source ->
        (* A call without some of the parameters escapes the call
           computation of a step that takes them all: a curried step, which
           returns the function of the parameters after the input, may
           still account for it. *)
        if List.length arguments < width then
          if curried then
            refuse Problem.RecursionCall "every selected recursive call must be fully applied to all explicit parameters"
          else refuse Problem.RecursionEscape
              "a selected self call without all its parameters escapes the finite call computation";
        (* A curried step calls the function at its leading parameters and
           input alone, and applies the result to the trailing arguments, as
           any step applies a function's result to further arguments; their
           own calls are searched as any operand's are. *)
        let leading = List.filteri (fun index _ -> index < width) arguments
        and applied = List.filteri (fun index _ -> index >= width) arguments in
        let argument = Internal_error.nth arguments position in
        let accumulators = List.filteri (fun index _ ->
            List.exists (( == ) (Internal_error.nth code.parameters index)) accumulating) leading in
        List.iter (fun accumulator ->
            if not (List.is_empty (calls accumulator)) then
              refuse Problem.RecursionDecrease
                "an accumulator of a selected self call depends on the result of another self call") accumulators;
        (prefix expression (List.length applied), argument, accumulators) :: calls argument
        @ List.concat_map calls applied
    | _ -> match expression.node with
      | Operation (_, operands) -> List.concat_map calls operands
      | Restrict restriction -> calls restriction.value
      | Represent (_, element) -> calls element
      | Measure measurement -> calls measurement.dictionary
      | Present presentation -> calls presentation.computed
      | Construct _ -> refuse Problem.RecursionCodata
          "a corecursive construction is accounted for by its guarded calls, not as a finite call computation"
      (* An observation is total; its operands are evaluated before it. *)
      | Observe call -> List.concat_map calls (call.observed :: call.indices)
      (* The value is evaluated once, before the body, so either may call.
         A call that takes the local the definition binds would leave its
         scope in a state built outside the definition: only [compile]
         keeps such a call within its definition. *)
      | Let definition ->
          let found = calls definition.within in
          if List.exists (fun (call, _, _) -> List.mem definition.binding.id (free_locals call)) found then
            refuse Problem.RecursionEscape
              "a selected self call takes a local that a definition binds outside the step's account of that definition";
          calls definition.bound @ found
      | Local _ | Global _ | Erased _ -> []
      | Apply (f, x) -> calls f @ calls x
      | Lambda (binding, body) ->
          (match descendants binding body with
           | Some field ->
               if not (List.mem_assq expression !through_family) then
                 through_family := (expression, field) :: !through_family;
               [expression, field, []]
           | None ->
               (* A case within the lambda binds its fields within it too,
                  so a call depending on them escapes the lambda as well:
                  the escape, which a curried step may still account for,
                  is the refusal. *)
               let escape () = refuse Problem.RecursionEscape
                   "a selected self call inside a source lambda escapes the finite call computation" in
               let found = try calls body with Refused {code = Problem.RecursionControl; _} -> escape () in
               if not (List.for_all (fun (call, _, _) -> invariant control expression call) found) then escape ();
               found)
      (* A call in a branch that reads none of the branch's fields has the
         same value whichever branch is taken, so it runs before the case. *)
      | Match matching ->
          let branches = List.concat_map (fun (branch : Functional_ir.branch) ->
              calls branch.body) matching.branches in
          if not (List.for_all (fun (call, _, _) -> invariant control expression call) branches) then
            refuse Problem.RecursionControl
              "recursive calls in an embedded case branch need a branch-specific execution account";
          calls matching.scrutinee @ branches in
  (* Whether an expression mentions the function at all, wherever its calls
     sit: compiling it accounts for them, case by case. *)
  let rec recursive (expression : Functional_ir.expression) =
    visit ();
    not (List.mem_assq expression !sequenced_calls) &&
    (* Only a global can be the recursive call; anything else is searched. *)
    match[@warning "-4"] expression.node with
    | Global constant -> term_equal constant code.source
    | _ -> List.exists recursive (Functional_ir.children expression) in
  (* A saturated self call that the bind has not yet run, and the operands
     through which a dependent call is sought: those of applications and
     operations alone, so that a call found reads no local bound within the
     expression searched. *)
  let pending expression = not (List.mem_assq expression !sequenced_calls) && match[@warning "-4"] strip expression [] with
    | {Functional_ir.node = Global self; _}, arguments -> term_equal self code.source && List.length arguments = arity
    | _ -> false in
  let[@warning "-4"] operands (expression : Functional_ir.expression) = match expression.node with
    | Apply (f, x) -> [f; x]
    | Operation (_, operands) -> operands
    | _ -> [] in
  let rec first_pending expression =
    visit ();
    if List.mem_assq expression !sequenced_calls then None
    else if pending expression then Some expression
    else List.find_map first_pending (operands expression) in
  (* The innermost pending self call written in an accumulator of another
     self call, as [f x (f y s)] writes [f y s]: it must run before the call
     whose accumulator it supplies. *)
  let rec dependency expression =
    visit ();
    if List.mem_assq expression !sequenced_calls then None else
    let accumulators = if not (pending expression) then [] else
        List.filteri (fun index _ -> List.exists (( == ) (Internal_error.nth code.parameters index)) accumulating)
          (snd (strip expression [])) in
    let within accumulator = match dependency accumulator with
      | Some call -> Some call
      | None -> first_pending accumulator in
    match List.find_map within accumulators with
    | Some call -> Some call
    | None -> List.find_map dependency (operands expression) in
  (* A step that cases on anything but the structural input, such as a
     Boolean test, is taken apart in the proof by its datatype's split rule. *)
  let splits = ref [] and nested = ref false and nonstructural = ref false in
  (* The nested arguments of the matched input, and the container a step
     maps the function over, if any. *)
  let containers = ref [] and mapping = ref None in
  let argument_state available source_argument accumulators =
    let argument = pure [] source_argument in
    (match List.find_map (fun (term, depth) -> if term_equal argument term then Some depth else None) available with
     | Some 1 -> ()
     | Some 2 -> nested := true
     | _ when term_equal argument input.variable ->
         refuse Problem.RecursionDecrease "a selected self call repeats its unchanged input"
     | _ when List.is_empty (calls source_argument) -> nonstructural := true
     | _ -> refuse Problem.RecursionDecrease
         "the actual selected self call is not within two recursive fields of the matched input");
    state_of argument (List.map (pure []) accumulators) in
  let local_definition expression = local_definition ~world ~add signature (pure [] expression) in
  let rec compile available (expression : Functional_ir.expression) =
    visit ();
    (* Only a match or a case in context branches. *)
    let[@warning "-4"] matching = match expression.node with Match matching -> Some matching
      | _ -> match Functional_ir.case_in_context ~control expression with
        | None -> None
        | Some _ as matching ->
            (* Keep an invariant batch's existing execution account. Only a
               call that depends on branch-local fields needs a split. *)
            (try ignore (calls expression); None with
             | Refused problem when List.mem problem.Problem.code
                 [Problem.RecursionControl; Problem.RecursionEscape] -> matching) in
    (* The case of [scrutinee], a term without calls, by [constructors]:
       each branch is compiled with the children it exposes when it takes
       apart the input or one of its known descendants. *)
    let cases scrutinee constructors (branches : Functional_ir.branch list) =
      if not (term_equal scrutinee input.variable) then
        (match datatype_at (type_of scrutinee) with
         | Some (split : Datatype.t) when not (List.exists (fun (known : Datatype.t) -> type_equal known.ty split.ty) !splits) ->
             evidence split.cases; splits := split :: !splits
         | _ -> ());
      let branches = List.map2 (fun constructor (branch : Functional_ir.branch) ->
          let fields = List.map (fun (field : Functional_ir.binding) -> field.variable) branch.fields in
          let parent_depth = if term_equal scrutinee input.variable then Some 0
            else List.find_map (fun (term, depth) -> if term_equal term scrutinee then Some depth else None) available in
          let children = match parent_depth with
            | None -> []
            | Some parent_depth ->
                let rebuilt = if parent_depth = 0 then [] else [make_applications (constructor, fields), parent_depth] in
                let recursive = match List.find_opt (fun (declared : Datatype.constructor) ->
                    term_equal declared.constant constructor) datatype.constructors with
                  | Some constructor -> List.filter_map (fun (kind, field) -> match kind with
                      | Datatype.Rec -> Some (field, parent_depth + 1) | Field _ -> None
                      | Nested _ -> if parent_depth = 0 then containers := field :: !containers; None)
                      (List.combine constructor.arguments fields)
                  | None -> [] in
                rebuilt @ recursive in
          constructor, fields, compile (children @ available) branch.body) constructors branches in
      materialize scrutinee branches computation in
    (* Whether an expression is a saturated self call. *)
    let self_call bound = match[@warning "-4"] strip bound [] with
      | {Functional_ir.node = Global self; _}, arguments -> term_equal self code.source && List.length arguments = arity
      | _ -> false in
    (* The model's bind and the state of a self call whose actual result the
       continuation uses. *)
    let sequenced bound =
      if Option.is_some branching then
        refuse Problem.RecursionBranching "a dependent call requires a finite sequential model";
      let model = Lazy.force finite in
      let bind = match model.bind with Some bind -> bind
        | None -> refuse Problem.RecursionSequence
            "the selected recursion model has no actual-result bind capability" in
      let _, arguments = strip bound [] in
      if List.exists recursive arguments then
        refuse Problem.RecursionSequence
          "a bound call's recursive operands must be sequenced before the call";
      let argument = Internal_error.nth arguments position in
      let accumulators = List.filteri (fun index _ ->
          List.exists (( == ) (Internal_error.nth code.parameters index)) accumulating) arguments in
      law Bind;
      bind, argument_state available argument accumulators in
    match matching, local_binding expression with
    | Some matching, _ when List.is_empty (calls matching.scrutinee)
                          && not (List.exists (fun (parameter : Functional_ir.binding) ->
                              List.mem parameter.id (free_locals matching.scrutinee)) trailing) ->
        let scrutinee, constructors = analysed matching in
        cases (pure [] scrutinee) constructors matching.branches
    (* A case on a self call's result binds the call, as a let does, and
       cases on the actual result: a branch may then call again, with that
       result's fields in the state of its calls. *)
    | Some matching, _ when List.is_empty trailing && Option.is_none matching.view && self_call matching.scrutinee ->
        let bind, state = sequenced matching.scrutinee in
        let result = fresh "recursive_result" result_ty in
        make bind [state; make_abstraction (result, cases result
            (List.map (fun (branch : Functional_ir.branch) -> branch.constructor) matching.branches)
            matching.branches)] computation
    (* A directly bound result executes before its body. Unlike an
       independent call batch, the continuation may use that actual result
       in the accumulator state of subsequent structural calls. *)
    (* Only a self call can be bound here. *)
    | _, Some (binding, bound, within, combinator) when List.is_empty trailing && self_call bound ->
        let bind, state = sequenced bound in
        if not (type_equal binding.ty result_ty) then
          refuse Problem.RecursionSequence "a bound recursive result has a different result type";
        Option.iter (fun _ -> local_definition expression) combinator;
        make bind [state; make_abstraction (binding.variable,
            compile available within)] computation
    (* A local definition whose value makes no call is kept around the
       step's account of its body, so that a call passing the bound
       variable stays within the binding rather than escaping it. *)
    | _, Some (binding, bound, within, combinator) when List.is_empty (calls bound) && recursive within
                          && not (List.exists (fun (parameter : Functional_ir.binding) ->
                              List.mem parameter.id (free_locals bound)) trailing) ->
        let continuation = make_abstraction (binding.variable, compile available within) in
        (match combinator with
         | Some combinator ->
             local_definition expression;
             make (fst (destruct_constant combinator)) [pure [] bound; continuation] computation
         | None -> make_application (continuation, pure [] bound))
    (* A self call written in an accumulator of another, as in [f x (f y s)],
       executes first, as a directly bound call does, and its actual result
       is that accumulator in the continuation, which compiles the same
       expression again with the call run. *)
    | _ -> match (if List.is_empty trailing && Option.is_none branching then dependency expression else None) with
      | Some call ->
          let bind, state = sequenced call in
          let value = fresh "recursive_result" result_ty in
          let before = !sequenced_calls in
          sequenced_calls := (call, value) :: before;
          let continuation = Fun.protect ~finally:(fun () -> sequenced_calls := before)
              (fun () -> compile available expression) in
          make bind [state; make_abstraction (value, continuation)] computation
      | None -> match calls expression, branching with
      | [], Some (_, branching) -> make branching.settle [returned (pure [] expression)] computation
      | [], None -> make (Lazy.force finite).return_ [returned (pure [] expression)] computation
      | [call, field, _], Some (index, branching) when List.mem_assq call !through_family ->
          (* The step calls the function on every child [k r] of the field
             and continues with the family of results in place of the
             family of calls. *)
          let field = pure [] field in
          if not (List.exists (term_equal field) !containers) then
            refuse Problem.RecursionDecrease "a family of calls is not on a function-space field of the matched input";
          let values = fresh "recursive_results" (make_function_type (index, result_ty)) in
          make branching.branch [field; make_abstraction (values, pure [call, values] expression)] computation
      | selected, Some _ ->
          if List.exists (fun (call, _, _) -> List.mem_assq call !through_family) selected then
            refuse Problem.RecursionBranching "a family of calls through a function-space field is not the only call of its step"
          else refuse Problem.RecursionBranching
              "a recursion through a function-space field makes no call other than on a family of children"
      | selected, None -> let model = Lazy.force finite in match selected with
      | [call, children, _] when List.mem_assq call !through ->
          (* The step cases on the container, the model's own list: without
             elements the map is empty and the step returns, and otherwise
             it calls the function on each element and continues with the
             ordered results, which are the map's value. *)
          let nesting = List.assq call !through in
          let children = pure [] children in
          if not (List.exists (term_equal children) !containers) then
            refuse Problem.RecursionDecrease "a mapped call is not on a nested argument of the matched input";
          if not (List.is_empty accumulating) then
            refuse Problem.RecursionNested "a call mapped through a nested argument passes no changing argument";
          let list_input = make_type signature (model.list, [state_ty])
          and list_result = make_type signature (model.list, [result_ty]) in
          if not (type_equal (type_of children) list_input) then
            refuse Problem.RecursionNested "a call mapped through a nested argument needs the recursion model's own list";
          (match !mapping with
           | Some (known : Datatype_registry.nesting) when not (term_equal known.map nesting.map) ->
               refuse Problem.RecursionNested "a step maps the function through several containers"
           | _ -> mapping := Some nesting);
          (match datatype_at list_input with
           | Some (split : Datatype.t) when not (List.exists (fun (known : Datatype.t) -> type_equal known.ty split.ty) !splits) ->
               evidence split.cases; splits := split :: !splits
           | _ -> ());
          law Calls; law Results_nil; law Results_cons;
          let nil ty = apply signature model.nil [] ty in
          let cons element ty = apply signature model.cons []
              (make_function_type (element, make_function_type (ty, ty))) in
          let child = fresh "child" state_ty and rest = fresh "children" list_input in
          let value = fresh "recursive_result" result_ty and values = fresh "recursive_results" list_result in
          let results = make_applications (cons result_ty list_result, [value; values]) in
          let continuation = make_abstractions ([value; values], returned (pure [call, results] expression)) in
          materialize children
            [nil list_input, [], make model.return_ [returned (pure [call, nil list_result] expression)] computation;
             cons state_ty list_input, [child; rest], make model.calls [child; rest; continuation] computation] computation
      | selected ->
          if List.exists (fun (call, _, _) -> List.mem_assq call !through) selected then
            refuse Problem.RecursionNested "a call mapped through a nested argument is not the only call of its step";
          let arguments = List.map (fun (_, argument, accumulators) ->
              argument_state available argument accumulators) selected in
          let selected = List.map (fun (call, _, _) -> call) selected in
          let first = fresh "recursive_result" result_ty in
          match selected, arguments with
          | [call], [argument] ->
              let continuation = make_abstraction (first,
                  returned (pure [call, first] expression)) in
              make model.recur [argument; continuation] computation
          | first_call :: others, argument :: inputs ->
              law Calls; law Results_nil; law Results_cons;
              (* The lists of pending calls and their results are the model's own. *)
              let list_input = make_type signature (model.list, [state_ty])
              and list_result = make_type signature (model.list, [result_ty]) in
              let nil ty = apply signature model.nil [] ty in
              let cons value tail = apply signature model.cons [value; tail] (type_of tail) in
              let inputs = List.fold_right cons inputs (nil list_input) in
              let results = fresh "recursive_results" list_result in
              let nil_result = nil list_result in
              let cons_result = apply signature model.cons []
                  (make_function_type (result_ty, make_function_type (list_result, list_result))) in
              (* Only actual results of exactly the requested arity reach the
                 continuation. Every other list shape returns the actual first
                 result, rather than inventing a default inhabitant of beta. *)
              let rec unpack remaining replacements pending =
                visit ();
                let value = fresh "recursive_value" result_ty
                and tail = fresh "recursive_tail" list_result in
                match pending with
                | [] -> materialize remaining
                    [nil_result, [], returned (pure replacements expression);
                     cons_result, [value; tail], first] result_ty
                | call :: pending -> materialize remaining
                    [nil_result, [], first;
                     cons_result, [value; tail],
                       unpack tail ((call, value) :: replacements) pending] result_ty in
              let continuation = make_abstractions ([first; results],
                  unpack results [first_call, first] others) in
              make model.calls [argument; inputs; continuation] computation
          | _ -> Internal_error.violated "a mutual recursion step has the shape of its two calls" in
  let step = compile [] analysis in
  let body = match accumulating with
    | [] -> make_abstraction (input.variable, step)
    | _ ->
        let variable = fresh "state" state_ty in
        let rec components value : Functional_ir.binding list -> _ = function
          | [] -> []
          | [last] -> [value, last]
          | first :: rest ->
              (Tuple.mk_fst value, first) :: components (Tuple.mk_snd value) rest in
        let substitution = List.map (fun (value, (parameter : Functional_ir.binding)) ->
            value, to_variable parameter.variable) (components variable (input :: accumulating)) in
        make_abstraction (variable, substitute substitution step) in
  let result = apart !avoid "result" result_ty in
  let evaluated = make relation [body; make_application (body, state); result] prop_type in
  let parameters = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) code.parameters in
  (* Fix parameters passed unchanged before induction, so each hypothesis
     refers to the same callbacks; changed accumulators remain quantified
     after the structural input and may vary across recursive calls. *)
  let fixed = List.filter (fun (parameter : Functional_ir.binding) ->
      not (List.exists (fun (other : Functional_ir.binding) -> term_equal parameter.variable other.variable) accumulating)) others in
  let quantified = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) (fixed @ [input] @ accumulating) in
  let value = returned (make_applications (code.source, parameters)) in
  let exact = make_iterated_forall (quantified @ [result], make_equation (evaluated, make_equation (result, value))) in
  (* The proof abstracts the body as a step function known only by its value
     at each constructor of the input, so that an induction hypothesis about
     the step at a field's state is used as written, before the body's cases
     on an accumulator are reduced. *)
  let step = fresh "step" (type_of body) in
  let accumulators = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) accumulating in
  let defining = List.map (fun (constructor : Datatype.constructor) ->
      let fields = List.map (fun argument -> fresh "field" (Datatype.argument_type input.ty argument)) constructor.arguments in
      let value = state_of (make_applications (constructor.constant, fields)) accumulators in
      make_iterated_forall (fields @ accumulators,
        make_equation (make_application (step, value), make_application (body, value)))) datatype.constructors in
  let stepped = make relation [step; make_application (step, state); result] prop_type in
  let general = make_iterated_forall (quantified @ [result; step],
      make_implication (make_conjunctions defining, make_equation (stepped, make_equation (result, value)))) in
  (* Functional induction ranges over every explicit parameter, in declared
     order, with the parameters passed unchanged among them. *)
  let functional_induction = if not !nonstructural then None else
      let () = if List.compare_lengths quantified parameters <> 0
                  || not (List.for_all (fun parameter -> List.exists (term_equal parameter) quantified) parameters) then
          refuse Problem.RecursionDecrease
            "nonstructural recursion ranges over every explicit parameter, none of them trailing" in
      (* Nonstructural recursion is by a declared function whose package
         registered its functional induction principle. *)
      let[@warning "-4"] entry = match fst (strip_applications code.source) with
        | Constant (symbol, _) -> registered ?context theory symbol
        | _ -> None in
      (match entry with
       | Some {kind = Well_founded theorem; _} ->
           evidence theorem;
           let catalog = Source_normalisation.create ~control ~world ~contexts theory in
           let rewrite term = match Source_normalisation.dispatch_conversion catalog term with
             | Ok (Some theorem) -> theorem
             | Ok None -> Conversion.reflexive term
             | Error (problem :: _) -> raise (Refused problem)
             | Error [] -> refuse Problem.RecursionProof "functional induction normalization failed without a diagnostic" in
           Some (Conversion.conversion_rule rewrite theorem)
       | Some {kind = Plain | Structural | Corecursive _; _} | None ->
           refuse Problem.RecursionDecrease
             "nonstructural recursion needs a well-founded definition with a checked functional induction principle") in
  let strengthened = if not !nested || !nonstructural then None else begin
      let property = make_iterated_forall (accumulators @ [result; step],
          make_implication (make_conjunctions defining, make_equation (stepped, make_equation (result, value)))) in
      let children = List.filter_map (fun (constructor : Datatype.constructor) ->
          let fields = List.map (fun argument -> fresh "descendant" (Datatype.argument_type input.ty argument)) constructor.arguments in
          let children = List.filter_map (fun (kind, field) -> match kind with
              | Datatype.Rec -> Some field | Field _ | Nested _ -> None) (List.combine constructor.arguments fields) in
          if List.is_empty children then None else
          let claims = List.map (fun child -> substitute [child, to_variable input.variable] property) children in
          Some (make_iterated_forall (fields, make_implication
              (make_equation (input.variable, make_applications (constructor.constant, fields)), make_conjunctions claims)))) datatype.constructors in
      let fixed_variables = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) fixed in
      Some (make_iterated_forall (fixed_variables @ [input.variable],
          make_conjunction (property, make_conjunctions children)), fixed_variables @ [input.variable])
    end in
  (* A step that maps the function over a nested list is proved with the
     step and the other parameters fixed, so that the induction hypothesis
     for the children states the exact results of the very step being run:
     [mapped] is that statement, and [results] its lemma that the actual
     results of a list of children are the map of the function over them.
     The lemma leaves the fixed parameters free, as the proof of [mapped]
     has them, so that it rewrites the results its hypothesis allows. *)
  let through = Option.map (fun (nesting : Datatype_registry.nesting) ->
      let model = Lazy.force finite in
      if !nested then refuse Problem.RecursionNested "a step both maps the function and calls it on a descendant";
      (* A nested container operation must be a constant. *)
      let[@warning "-4"] lookup term = match fst (strip_applications term) with
        | Constant (symbol, _) as constant ->
            (match registered ?context theory symbol with
             | Some entry -> Code_registry.validate signature entry; add entry.equations; constant
             | None -> refuse Problem.RecursionNested "a nested container's public operation has no checked executable equations")
        | _ -> refuse Problem.RecursionNested "a nested container's public operation is not a constant" in
      let hole = to_type_variable nesting.hole and target = to_type_variable nesting.target in

      let every = lookup (Kernel.instantiate [input.ty, hole] nesting.every)
      and map = lookup (Kernel.instantiate [input.ty, hole; result_ty, target] nesting.map) in
      let fixed_variables = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) fixed in
      let exact = make_forall (result, make_equation (stepped, make_equation (result, value))) in
      (* The function the step maps, as the source writes it. *)
      (* Only a lambda operation is pure. *)
      let[@warning "-4"] function_mapped = match !operation with
        | Some ({node = Lambda _; _} as operation) -> pure [] operation
        | Some _ | None -> make_applications (code.source, fixed_variables) in
      let property = make_abstraction (input.variable, exact) in
      let list_input = make_type signature (model.list, [input.ty])
      and list_result = make_type signature (model.list, [result_ty]) in
      let children = fresh "children" list_input and values = fresh "results" list_result in
      (* Anything else is not the expected recursion model. *)
      let[@warning "-4"] call_results = match fst (strip_applications (fst (destruct_equation
          (snd (strip_forall (conclusion (Native_recursion_package.find model Results_nil).theorem)))))) with
        | Constant (symbol, _) -> symbol.name
        | _ -> refuse Problem.RecursionModel "the recursion model's results law does not state its results relation" in
      let results = make_iterated_forall ([step; children], make_implication
          (make_applications (every, [property; children]), make_forall (values,
           make_equation (apply signature call_results [step; children; values] prop_type,
             make_equation (values, make_applications (map, [function_mapped; children])))))) in
      let mapped = make_iterated_forall (fixed_variables @ [step], make_implication (make_conjunctions defining,
          make_forall (input.variable, exact))) in
      let list = match datatype_at list_input with
        | Some list -> list
        | None -> refuse Problem.RecursionNested "the recursion model's list has no checked induction principle" in
      {mapped; results; list; fixed_variables; result}) !mapping in
  let existence = make_exists (result, evaluated) in
  let total = make_iterated_forall (quantified, existence) in
  let bases = ref [] in
  add datatype.cases;
  let constructor_facts = constructor_facts (Environment.datatypes environment) evidence add bases in
  constructor_facts datatype;
  (* Overlapping selected equations as their disjoint instances, so that
     none rewrites a call before its arguments are taken apart as far as
     the first equation that matches needs. *)
  List.iter add (Extraction_proof.complete_equations ~control syntax equations);
  List.iter constructor_facts !splits;
  {body; exact; total; quantified; value; existence; datatype; facts = List.rev !facts; distinctness = List.rev !bases;
   step; defining; general;
   splits = List.map (fun (split : Datatype.t) -> Simp.mk_split split.cases) !splits @ List.map Simp.mk_split !view_splits;
   fixed_count = List.length fixed; strengthened; functional_induction;
   through; helpers}

(* A call inside a source lambda whose arguments after the input depend on
   the lambda's binder, as [allb (λ(x, y). f fuel x y) pairs] calls [f] at
   each pair, is a call of [f fuel], the function of the parameters after
   the input, which the lambda applies. Where the steps' calls escape so, the
   steps are curried: each returns the function of the trailing parameters
   and calls the function at the leading parameters and input alone. *)
let prepare control world ?context ?syntax ~contexts ~helpers ~equations theory code =
  try prepare_as ~curried:false control world ?context ?syntax ~contexts ~helpers ~equations theory code
  with Refused {code = Problem.RecursionEscape; _} as escaped ->
    try prepare_as ~curried:true control world ?context ?syntax ~contexts ~helpers ~equations theory code
    with Refused {code = Problem.RecursionEscape; _} -> raise escaped

let checked control world theory statement tactic =
  Search_control.poll control;
  let goal = Tactics.mk_goal ~bound:(world) statement in
  let state = Proof_state.start (Theory.signature theory) goal |> Proof_state.apply tactic in
  match Proof_state.goals state with
  | [] -> Proof_state.theorem state
  | _ -> refuse Problem.RecursionProof "the actual selected computation did not obtain finite execution evidence"

let controlled_simpset control world ss =
  Simp.configure ss
    {Search_control.default with max_steps = Search_control.maximum_steps control}
  |> fun ss -> Simp.with_control (Simp.with_bound ss world) control

(* Each assumption [∀xs. p ⇔ q] also as its two directions [∀xs. p ⇒ q] and
   [∀xs. q ⇒ p]. An induction hypothesis unfolded alike with the goal states
   the result of a smaller call under an existential, as
   [∀r. (∃v. e v ∧ r = Link x v) ⇔ r = Link x w]: as an equivalence it
   rewrites only that very left side, which a goal unfolded one call
   further holds only inside a larger result, while its first direction
   [∀r. (∃v. e v ∧ r = Link x v) ⇒ r = Link x w] is a rule the reasoner
   applies at any result [Link x v] the goal's own evaluation reaches. *)
let directions : Tactics.tactic = fun goal ->
  let split theorem =
    let _, body = strip_forall (conclusion theorem) in
    if not (is_equation body && type_equal (type_of (fst (destruct_equation body))) prop_type) then []
    else
      let fresh, specialised = Logic.specialise_all_variables (Tactics.goal_frees goal) theorem in
      let forward, backward = Logic.equality_implication_rule specialised in
      [Logic.generalise_list fresh forward; Logic.generalise_list fresh backward] in
  Tactics.every (List.map Tactics.assume_tac (List.concat_map (fun (_, theorem) -> split theorem) goal.asl)) goal

(* A branch no further test takes apart is simplified before any search,
   which would take an equivalence apart first and then split each
   direction's premise and conclusion separately. The search then also
   has each simplified assumption that is an equivalence as its two
   directions. *)
let prove control ss =
  Tactics.then_ (Tactics.try_ (Reasoner.clarsimp ~control ~ss []))
    (Tactics.then_ directions (Reasoner.auto ~control ~ss []))

(* What a case on a value of a type applies, the name of the case
   combinator of the type's datatype or codata view, and the admitted
   theorem of its cases, which a split of such a value uses. *)
let case_analysis control world ?context ?syntax theory =
  let syntax = Option.value ~default:(Theory.syntax (Option.value ~default:theory context)) syntax in
  let known = [syntax; Theory.syntax theory] in
  let admitted (name, cases) = admit_evidence control world (Theory.signature theory) cases; name, cases in
  fun ty -> Option.map admitted (match List.find_map (fun (syntax : Syntax_context.t) ->
      Datatype.at_type syntax.datatypes ty) known with
    | Some datatype -> Some (fst (destruct_constant datatype.eliminator.combinator), datatype.cases)
    | None -> List.find_map (fun (syntax : Syntax_context.t) ->
        List.find_map (fun (_, (view : Codata_view.t)) ->
            match type_match_opt view.ty ty [] with
            | Some instance -> Some (fst (destruct_constant view.case), instantiate_type_variables instance view.exhaust)
            | None -> None) (Codata_view.entries syntax.views)) known)

(* The scrutinee of a test of the step's own computation: the last
   argument of a term of the step's computation type, which no source value
   has, that applies the case combinator of that argument's datatype or
   codata view. *)
let tested_scrutinee ~computation ~analysis term =
  if not (type_equal (type_of term) computation) then None
  (* Only a constant applied to a scrutinee is a case. *)
  else match[@warning "-4"] strip_applications term with
    | Constant _ as head, (_ :: _ as arguments) ->
        let scrutinee = Internal_error.nth arguments (List.length arguments - 1) in
        if Option.map fst (analysis (type_of scrutinee)) = Some (fst (destruct_constant head))
        then Some scrutinee else None
    | _ -> None

(* The leftmost-outermost test of a term satisfying [chosen]. *)
let find_test ~computation ~analysis chosen term =
  let rec visit term =
    match tested_scrutinee ~computation ~analysis term, term with
    | Some scrutinee, _ when chosen scrutinee -> Some scrutinee
    | _, Application (f, x, _) -> (match visit f with Some _ as found -> found | None -> visit x)
    | _, Abstraction (_, body, _) -> visit body
    | _, (Variable _ | Constant _) -> None in
  visit term

(* The variable that a case of the step's own computation takes apart
   next. *)
let pending_test ~computation ~analysis term =
  let frees = free_variables term in
  find_test ~computation ~analysis (fun scrutinee ->
      is_variable scrutinee && List.exists (alpha_equal scrutinee) frees) term

(* The step's first test, the leftmost-outermost of its computation. *)
let first_test ~computation ~analysis term = find_test ~computation ~analysis (fun _ -> true) term

(* [(r = a) ⇔ (r = b)] reduced to [a = b] when the result [r] is a function
   that neither side mentions, and that equation taken pointwise at as many
   fresh arguments as the functions take, with each application reduced. *)
let pointwise (goal : Tactics.goal) =
  let left, right = destruct_equation goal.w in
  let result, actual = destruct_equation left and same, expected = destruct_equation right in
  if not (is_variable result && alpha_equal result same && not (is_free_in result actual)
          && not (is_free_in result expected)) then Refusal.refuse "not a comparison of one result";
  ignore (destruct_function_type (type_of result));
  let compared = ([{goal with w = make_equation (actual, expected)}], fun theorems ->
      application_congruence (Conversion.reflexive (fst (destruct_application left))) (Tactics.one_just theorems)) in
  let rec extensional : Tactics.tactic = fun goal ->
    match as_function_type (type_of (fst (destruct_equation goal.w))) with
    | None -> Tactics.all_tac goal
    | Some _ -> Tactics.then_ Tactics.fun_ext_tac (Tactics.then_ Tactics.gen_tac
             (Tactics.then_ Tactics.beta_tac extensional)) goal in
  Tactics.then_ (fun _ -> compared) extensional goal

(* An induction case of a step taken apart along the step's own tests, one
   obligation for each branch. The evaluation of the step and the source's
   value case on the same tests in the same order, so the simplifier splits
   their equivalence whole on its first test, making at most one split at a
   time, and the cases it leaves are proved apart, each assuming its own
   path condition. Before each split the assumptions are simplified with one
   another, so that an induction hypothesis about a field a split took
   apart is stated at the split's own constructor, as the case uses it. A
   later test then splits only the branch it occurs in.
   Were every test split in one simplification, each split would take the
   whole proposition apart again, copying every case beside its own, and
   the cases of a tree of tests would double at each test. A split is
   taken where the variables it is made of were in scope when the case
   began, or were found by the splits above it, as {!Reasoner.clarsimp}
   takes them. Where none is, a case of the step's own computation, of type
   [computation], on a variable outside the scope is split explicitly by
   the step's own split rule: the field of a field bound by the step's
   nested patterns, such as the tail of a list after its first elements,
   is taken apart only as far as the step's finitely many tests take it. A
   value of an input's type, of [inputs], is the induction's to take
   apart, so that no split exposes a call state at a constructor whose
   step would unfold again. A curried step returns a function whose tests
   lie under its binders, so a branch comparing two such results is
   reduced to the functions' equality, taken pointwise at fresh trailing
   arguments: these join the inputs, each split by its datatype's cases,
   and the scope is frozen again from the inputs and the path the branch
   has taken. A branch with no test left is a leaf, closed by
   simplification or else by [prove]. *)
let branches control ss ~computation ~inputs:input_types ~analysis =
  let strip = Tactics.repeat (fun (goal : Tactics.goal) ->
      if is_conjunction goal.w then Tactics.conj_tac goal
      else if is_forall goal.w then Tactics.gen_tac goal
      else if is_implication goal.w && not (is_negation goal.w) then Tactics.disch_tac goal
      else Refusal.refuse "no logical step") in
  let facts (goal : Tactics.goal) = goal.w :: List.map (fun (_, theorem) -> conclusion theorem) goal.asl in
  let rule ss ty = List.find_opt (fun theorem -> match Simp.split_of_thm theorem with
      | split -> Option.is_some (type_match_opt (Simp.split_type split) ty [])
      | exception Refusal.Refused _ -> false) (Simp.splits ss) in
  let introduced (before : Tactics.goal) (after : Tactics.goal) =
    let known = Tactics.goal_frees before in
    List.filter (fun variable -> not (List.exists (alpha_equal variable) known)) (Tactics.goal_frees after) in
  let tests ty = if List.exists (type_equal ty) input_types then None else analysis ty in
  let rec branch ss inputs scope : Tactics.tactic = fun goal ->
    Search_control.step control;
    let scoped limit = Simp.restrict_splits (Simp.set_split_limit ss limit) scope in
    Tactics.then_ (Tactics.try_ (Simp.asm_full_simp_tac_ss (scoped 0))) (fun simplified ->
        let explicitly variable =
          Option.bind (rule ss (type_of variable)) (fun rule ->
              match Tactics.conv_tac (Simp.split_conversion rule variable) simplified with
              | state -> Some state
              | exception Refusal.Refused _ -> None) in
        let tested () = Option.bind (pending_test ~computation ~analysis:tests simplified.w) explicitly in
        (* A first test on a variable is split here: the simplifier keeps a
           variable outside its scope, and would split the tests in that
           test's branches instead, each hoisted over every other branch. A
           value of an input's type is split so only where no induction
           hypothesis speaks of it, as for a list within an element of the
           input list: no call state then holds it. A structural hypothesis
           is universal; a functional induction hypothesis is the
           conjunction of the universal soundness direction and the reached
           value, so each conjunct is examined. Splitting an accumulator
           that such a hypothesis holds in a call state at a constructor,
           as [f (x # xs) ys] holds [ys], would unfold that call's step
           again in each branch, exposing a test on a fresh tail without
           end. *)
        let hypothesised variable = List.exists (fun (_, theorem) ->
            List.exists (fun statement -> is_forall statement
                                          && List.exists (alpha_equal variable) (free_variables statement))
              (strip_conjunctions (conclusion theorem))) simplified.asl in
        let first = match first_test ~computation ~analysis simplified.w with
          | Some variable when is_variable variable
                               && List.exists (alpha_equal variable) (free_variables simplified.w)
                               && (Option.is_some (tests (type_of variable)) || not (hypothesised variable)) ->
              explicitly variable
          | Some _ | None -> None in
        let split = match first with
          | Some _ -> first
          | None -> match Tactics.changed (Simp.asm_simp_tac_ss (scoped 1)) simplified with
            | state -> Some state
            | exception Refusal.Refused _ -> tested () in
        match split with
        | Some state -> Tactics.then_ (fun _ -> state) (Tactics.then_ strip (fun case ->
            branch ss inputs (Simp.widen_split_scope ss scope ~fresh:(introduced simplified case) (facts case)) case)) simplified
        | None -> match pointwise simplified with
          | exception Refusal.Refused _ -> prove control ss simplified
          | state -> Tactics.then_ (fun _ -> state) (fun case ->
              let arguments = introduced simplified case in
              let ss = List.fold_left (fun ss argument ->
                  match rule ss (type_of argument), analysis (type_of argument) with
                  | None, Some (_, cases) -> Simp.addsplits ss [Simp.mk_split cases]
                  | Some _, _ | None, None -> ss) ss arguments in
              let inputs = inputs @ arguments in
              branch ss inputs (Simp.widen_split_scope ss (Simp.split_scope inputs) ~fresh:[] (facts case)) case) simplified) goal in
  Tactics.then_ strip (fun goal -> let inputs = Tactics.goal_frees goal in branch ss inputs (Simp.split_scope inputs) goal)

let certify ?control ?(world = World.intuitionistic) ?context ?syntax ?(contexts = []) ?(helpers = empty_helper_index) ~equations theory code =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    let prepared = prepare control world ?context ?syntax ~contexts ~helpers ~equations theory code in
    let ss = Simp.addsplits (List.fold_left Datatype.with_distinctness (Simp.addsimps Simp.basic_ss prepared.facts)
                               prepared.distinctness) prepared.splits
      |> controlled_simpset control world in
    (* The step's computation type, and the structural input's type, whose
       values the induction takes apart. *)
    let branches = let analysis = case_analysis control world ?context ?syntax theory
      and computation = snd (destruct_function_type (type_of prepared.body))
      and input = type_of (Internal_error.nth prepared.quantified prepared.fixed_count) in
      fun control ss -> branches control ss ~computation ~inputs:[input] ~analysis in
    let induction statement = checked control world theory statement
        (Tactics.then_ Tactics.beta_tac
           (Tactics.then_ (Tactics.every (List.init prepared.fixed_count (fun _ -> Tactics.gen_tac)))
              (Tactics.then_ (Datatype.induction_tactic prepared.datatype) (branches control ss)))) in
    (* The general statement by induction with the step and its defining
       equations fixed first, so that each hypothesis states the exact result
       at a smaller input outright, a rewrite rule, rather than under the
       defining equations, which every use would have to prove again. The
       defining equations mention neither the input, the accumulators nor
       the result, so the statement is the general one reordered. *)
    let stepwise () =
      let variables, body = strip_forall prepared.general in
      let defining, claim = destruct_implication body in
      let result = Internal_error.nth variables (List.length prepared.quantified) in
      let fixed = List.filteri (fun index _ -> index < prepared.fixed_count) prepared.quantified
      and ranging = List.filteri (fun index _ -> index >= prepared.fixed_count) prepared.quantified in
      let statement = make_iterated_forall (fixed @ [prepared.step],
          make_implication (defining, make_iterated_forall (ranging @ [result], claim))) in
      let theorem = checked control world theory statement
          (Tactics.then_ Tactics.beta_tac
             (Tactics.then_ (Tactics.every (List.init (prepared.fixed_count + 1) (fun _ -> Tactics.gen_tac)))
                (Tactics.disch_then (fun equations ->
                     Tactics.then_ (Datatype.induction_tactic prepared.datatype)
                       (branches control (Simp.addsimps ss (Logic.conjuncts equations))))))) in
      Logic.specialise_list (fixed @ [prepared.step]) theorem
      |> Logic.undischarge
      |> Logic.specialise_list (ranging @ [result])
      |> Logic.discharge defining
      |> Logic.generalise_list variables in
    (* Functional induction ranges over every parameter at once, with the
       step fixed. Its predicate assumes the step's defining equations at the
       parameters, so each hypothesis is discharged by the equations the
       goal assumes, and it states the two directions of the exact result
       separately: every result the step evaluates to is the source's value,
       and the evaluation reaches that value. A self call whose state is
       itself a constructor is unfolded alike in the goal and in its
       hypothesis, and each direction stays usable after that unfolding, as
       an equation between results would not. A rule stated for fixed class
       dictionaries quantifies them before its predicate, which then ranges
       over the remaining parameters: an instance supplies the dictionaries
       it applies the function to, and a generic function its leading
       parameters. The predicate takes the parameters in declared order, and
       the theorem is generalised in the general statement's own order, so
       the parameters passed unchanged need not come first. Only the
       predicate's applications are reduced, so the actual body's own
       redexes stay as the statement has them. The reasoner proves the
       cases whole when it can, as for a merge sort; otherwise they are
       proved one branch of the step at a time, as an induction case is. *)
    let functional theorem =
      let rec within count statement = if count = 0 then statement else within (count - 1) (snd (destruct_forall statement)) in
      let result, quantified_step = destruct_forall (within (List.length prepared.quantified) prepared.general) in
      let step, implication = destruct_forall quantified_step in
      let defining, exact = destruct_implication implication in
      let stepped, _ = destruct_equation exact in
      let evaluation, _ = destruct_application stepped in
      let exactly = make_equation (result, prepared.value) in
      let claim = make_implication (defining, make_conjunction (make_forall (result, make_implication (stepped, exactly)),
          make_application (evaluation, prepared.value))) in
      (* The rule's leading universals before its predicate, whose type is a
         proposition over as many arguments as there remain parameters. *)
      let rec arity ty = match as_function_type ty with
        | Some (_, range) -> let inner = arity range in if inner < 0 then inner else 1 + inner
        | None -> if type_equal ty prop_type then 0 else -1 in
      let supplied = snd (strip_applications code.source) in
      let rec leading count statement =
        let variable, body = destruct_forall statement in
        let taken = count - List.length supplied in
        if taken >= List.length prepared.quantified then
          refuse Problem.RecursionDecrease "the functional induction candidate has no predicate over the parameters"
        else if taken >= 0 && arity (type_of variable) = List.length prepared.quantified - taken then taken
        else leading (count + 1) body in
      let taken = leading 0 (conclusion theorem) in
      let declared = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) code.parameters in
      let fixed = supplied @ List.filteri (fun index _ -> index < taken) declared
      and ranging = List.filteri (fun index _ -> index >= taken) declared in
      let predicate = make_abstractions (ranging, claim) in
      let applied term = match strip_applications term with
        | head, _ :: _ when alpha_equal head predicate -> Conversion.list_beta_conversion term
        | _ -> Refusal.refuse "not an applied induction predicate" in
      let rule = Conversion.conversion_rule (Conversion.try_conversion (Conversion.top_depth_conversion ~control applied))
          (Logic.specialise_matching_list (fixed @ [predicate]) theorem) in
      let cases = checked control world theory (fst (destruct_implication (conclusion rule)))
          (Tactics.then_ Tactics.beta_tac
             (Tactics.orelse (Tactics.then_ (Reasoner.auto ~control ~ss []) Tactics.no_tac) (branches control ss))) in
      let sound, reached = Logic.specialise_list ranging (Logic.modus_ponens rule cases)
        |> Logic.undischarge |> Logic.conjunct_pair in
      let reaching = Logic.discharge exactly (equality_modus_ponens
          (application_congruence (Conversion.reflexive evaluation) (Conversion.sym (assume exactly))) reached) in
      Logic.implication_antisymmetry_rule (Logic.specialise result sound) reaching
      |> Logic.discharge defining
      |> Logic.generalise_list (prepared.quantified @ [result; step]) in
    let general = match prepared.through, prepared.strengthened with
      | Some through, _ ->
          let fixing = Tactics.every (List.init (List.length through.fixed_variables + 1) (fun _ -> Tactics.gen_tac)) in
          let results = checked control world theory through.results
              (Tactics.then_ Tactics.beta_tac (Tactics.then_ Tactics.gen_tac
                 (Tactics.then_ (Datatype.induction_tactic through.list) (Reasoner.auto ~control ~ss [])))) in
          let ss = Simp.addsimps ss [results] in
          (* The defining equations are assumed for the fixed step while the
             induction runs, and discharged after it. *)
          let mapped = checked control world theory through.mapped
              (Tactics.then_ Tactics.beta_tac (Tactics.then_ fixing
                 (Tactics.disch_then (fun defining ->
                      Tactics.then_ (Datatype.induction_tactic prepared.datatype)
                        (branches control (Simp.addsimps ss (Logic.conjuncts defining))))))) in
          let input = Internal_error.nth prepared.quantified (List.length through.fixed_variables) in
          let defining = make_conjunctions prepared.defining in
          Logic.specialise_list (through.fixed_variables @ [prepared.step]) mapped
          |> Logic.undischarge
          |> Logic.specialise_list [input; through.result]
          |> Logic.discharge defining
          |> Logic.generalise_list (prepared.quantified @ [through.result; prepared.step])
      | None, None -> (match prepared.functional_induction with
          | Some theorem -> functional theorem
          | None -> stepwise ())
      | None, Some (statement, variables) ->
          induction statement |> Logic.specialise_list variables |> Logic.left_conjunct |> Logic.generalise_list variables in
    (* The actual body satisfies its own defining equations by reflexivity. *)
    let defined = Logic.list_conj (List.map (fun equation ->
        let variables, statement = strip_forall equation in
        let body = substitute [prepared.body, to_variable prepared.step] statement in
        Logic.generalise_list variables (Conversion.reflexive (fst (destruct_equation body)))) prepared.defining) in
    let result = apart (prepared.step :: prepared.quantified) "result" (type_of prepared.value) in
    let correctness = Logic.generalise_list (prepared.quantified @ [result])
        (Logic.modus_ponens (Logic.specialise_list (prepared.quantified @ [result; prepared.body]) general) defined) in
    if not (alpha_equal (conclusion correctness) prepared.exact) then
      refuse Problem.RecursionProof "the abstracted execution proof does not state the actual selected computation";
    (* Every input evaluates to the source's own value: the exact result
       theorem at that value has a reflexive right side. *)
    let instance = Logic.specialise_list (prepared.quantified @ [prepared.value]) correctness in
    let evaluated = equality_modus_ponens (Conversion.sym instance) (Conversion.reflexive prepared.value) in
    let totality = Logic.generalise_list prepared.quantified
        (Logic.exists prepared.existence prepared.value evaluated) in
    Ok {source = code.Functional_ir.source; equations; body = prepared.body;
        totality; correctness; correspondence = code.correspondence; functional_induction = prepared.functional_induction;
        group = [code.source]; helpers = prepared.helpers}
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.RecursionProof message]

let validate ?control ?(world = World.intuitionistic) ?context ?syntax ?(contexts = []) ?(helpers = empty_helper_index) ~equations theory code receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    let prepared = prepare control world ?context ?syntax ~contexts ~helpers ~equations theory code in
    if not (term_equal code.Functional_ir.source receipt.source && alpha_equal prepared.body receipt.body
            && List.equal term_equal receipt.group [code.source]
            && compare_thm code.correspondence receipt.correspondence = 0
            && List.equal (fun (current : helper) (retained : helper) ->
                term_equal current.code.source retained.code.source
                && compare_thm current.code.correspondence retained.code.correspondence = 0
                && List.equal (fun a b -> compare_thm a b = 0) current.equations retained.equations)
                 prepared.helpers receipt.helpers
            && Option.equal (fun first second -> compare_thm first second = 0) prepared.functional_induction receipt.functional_induction
            && List.equal (fun first last -> compare_thm first last = 0) equations receipt.equations) then
      refuse Problem.RecursionBinding "execution receipt does not bind the actual selected source, equations and reconstructed body";
    let verify statement theorem =
      Search_control.step control;
      if not (Signature.admits (Theory.signature theory) theorem && List.is_empty (Kernel.context theorem)
              && List.is_empty (hypotheses theorem) && World.leq (grade theorem) (world)
              && alpha_equal statement (conclusion theorem)) then
        refuse Problem.RecursionEvidence "selected execution proof is foreign, open, excessive-world or proves a different computation" in
    verify prepared.exact receipt.correctness; verify prepared.total receipt.totality;
    Ok receipt
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.RecursionProof message]

(* {1 Functions that call one another}

   The functions of a call cycle run as one computation of the model. Its
   state holds one list for each function, and so does its result: a call
   of the [i]th function is the state whose [i]th list holds that function's
   own state alone and whose other lists are empty, and its result is the
   [i]th function's value alone in the [i]th list. The lists are the
   model's own, so no value of any other type is invented: a result found
   in another list is passed on unchanged, which evaluation never does.
   Every call, of any function of the cycle, passes a recursive field of the
   input its caller matched, so the joint induction of the inputs'
   datatypes proves every evaluation finite and exact. *)

type member = {code : Functional_ir.t; equations : thm list; context : Theory.t option}

(* What the joint proof concludes of one function: its exact result and
   totality statements, read from its place in its sort's predicate. *)
type claim = {agreement : term; finite : term; inputs : term list; application : term;
              witness : term; sort : int; position : int}

type joint = {joint_body : term; claims : claim list; joint_facts : thm list;
              joint_distinctness : Constructor_distinctness.t list; joint_splits : thm list;
              rule : thm; predicates : term list; joint_step : term; joint_defining : term list;
              joint_result : term}

let prepare_group control world ?syntax theory (members : member list) =
  let signature = Theory.signature theory in
  let evidence = admit_evidence control world signature in
  List.iter (fun member -> admit_selection control world signature ~equations:member.equations member.code) members;
  let members = Array.of_list members in
  let count = Array.length members in
  let context = members.(0).context in
  let environment = Environment.create (Theory.environment theory) in
  let datatype_at = Datatype.at_type (Environment.datatypes environment) in
  let sources = Array.map (fun member -> member.code.source) members in
  let callee constant = Array.find_index (term_equal constant) sources in
  let surveys = Array.map (fun member ->
      survey control ~callee:(fun constant -> Option.is_some (callee constant)) member.code) members in
  let avoid = ref (List.concat_map (fun (avoid, _, _) -> avoid) (Array.to_list surveys)) in
  (* A function's candidate structural inputs are the datatype parameters its
     body matches, in parameter order. *)
  let candidates = Array.mapi (fun index member ->
      let _, _, matched = surveys.(index) in
      let found = List.filter_map (fun (position, (parameter : Functional_ir.binding)) ->
          if not (List.exists (fun (variable, _) -> term_equal variable parameter.variable) matched) then None
          else Option.map (fun datatype -> position, parameter, datatype) (datatype_at parameter.ty))
          (List.mapi (fun position parameter -> position, parameter) member.code.parameters) in
      if found = [] then refuse Problem.RecursionInput
          "a function of a call cycle matches no parameter with a checked datatype induction principle";
      found) members in
  (* The inputs' datatypes must be sorts of one group, proved together by its
     joint induction, or all one datatype. Each function's input is its first
     candidate that agrees with such a choice, taken from the first function's
     candidates in order: a function that also matches a counter or other
     datatype on the way recurses on the one its group shares. *)
  let same_group (datatype : Datatype.t) (other : Datatype.t) = match datatype.group, other.group with
    | Some group, Some other -> alpha_equal (conclusion other.mutual_induct) (conclusion group.mutual_induct)
    | _ -> false in
  let agreeing (first : Datatype.t) =
    let fits (other : Datatype.t) = same_group first other || type_equal other.ty first.ty in
    let chosen = Array.map (List.find_opt (fun (_, _, datatype) -> fits datatype)) candidates in
    if Array.for_all Option.is_some chosen then Some (Array.map (Internal_error.expected "an entry of chosen") chosen) else None in
  let inputs = match List.find_map (fun (_, _, datatype) -> agreeing datatype) candidates.(0) with
    | Some inputs -> inputs
    | None -> refuse Problem.RecursionMutual "functions that call one another recurse on datatypes declared apart" in
  let datatype index = let _, _, datatype = inputs.(index) in datatype in
  let first = datatype 0 in
  let sorts, rule = match first.group with
    | Some group when Array.for_all (fun (_, _, other) -> same_group first other) inputs ->
        group.sorts, group.mutual_induct
    | _ -> [first.ty], first.induct in
  evidence rule;
  let sort_of ty = List.find_index (type_equal ty) sorts in
  let sort index = Internal_error.expected "sort_of" (sort_of (datatype index).ty) in
  (* Every other parameter is part of the state each step receives. *)
  let accumulating = Array.mapi (fun index member ->
      let position, _, _ = inputs.(index) in
      List.filteri (fun other _ -> other <> position) member.code.parameters) members in
  let facts = ref [] in
  let add theorem = evidence theorem; facts := theorem :: !facts in
  let model = model control world ?context theory in
  let law role = add (Native_recursion_package.find model role).theorem in
  law Return; law Recur;
  let (module Tuple : Tuple.S) = Theory.tuple theory in
  add Tuple.Product.fst_pair; add Tuple.Product.snd_pair;
  let state_of input accumulators = Tuple.tuple (input :: accumulators) in
  let variables index = List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) accumulating.(index) in
  let input index = let _, (parameter : Functional_ir.binding), _ = inputs.(index) in parameter in
  let states = Array.init count (fun index -> type_of (state_of (input index).variable (variables index))) in
  let results = Array.map (fun member -> member.code.body.ty) members in
  let list ty = try make_type signature (model.list, [ty])
    with Refusal.Refused _ -> refuse Problem.RecursionModel "the checked recursion list type is unavailable" in
  let nil ty = apply signature model.nil [] (list ty) in
  let cons_at ty = apply signature model.cons [] (make_function_type (ty, make_function_type (list ty, list ty))) in
  let cons value tail = apply signature model.cons [value; tail] (type_of tail) in
  let state_ty = Tuple.tuple_type (List.map list (Array.to_list states)) in
  let result_ty = Tuple.tuple_type (List.map list (Array.to_list results)) in
  let inject types index value = Tuple.tuple (List.mapi (fun other ty ->
      if other = index then cons value (nil ty) else nil ty) (Array.to_list types)) in
  let inject_state = inject states and inject_result = inject results in
  let computation = try make_type signature (model.computation, [state_ty; result_ty])
    with Refusal.Refused _ -> refuse Problem.RecursionModel "the checked recursion computation type is unavailable" in
  let make name arguments result = apply signature name arguments result in
  let syntax = Option.value ~default:(Theory.syntax (Option.value ~default:theory context)) syntax in
  let syntax = {syntax with Syntax_context.signature = signature} in
  let visit () = Search_control.step control in
  (* The exhaustion of each codata view a step analyses, as a split rule. *)
  let view_splits = ref [] in
  let split theorem = if not (List.exists (fun known -> compare_thm known theorem = 0) !view_splits) then begin
      evidence theorem; view_splits := theorem :: !view_splits
    end in
  let materialize = materialize signature ~syntax ?context ~add ~split theory in
  let fresh name ty =
    let variable = apart !avoid name ty in
    avoid := variable :: !avoid;
    variable in
  let pure = pure control materialize in
  (* The [index]th function's value in a joint result, which [continue]
     receives; a result holding none is passed on unchanged. *)
  let decode index value continue =
    let element = fresh "recursive_value" results.(index) and tail = fresh "recursive_tail" (list results.(index)) in
    materialize (Tuple.project count index value)
      [nil results.(index), [], value; cons_at results.(index), [element; tail], continue element] result_ty in
  (* The calls of every function of the cycle, as [prepare] finds self calls. *)
  let rec calls (expression : Functional_ir.expression) =
    visit ();
    let head, arguments = strip expression [] in
    match (match[@warning "-4"] head.node with Global constant -> callee constant | _ -> None) with
    | Some target ->
        if List.length arguments <> List.length members.(target).code.parameters then
          refuse Problem.RecursionCall "every selected recursive call must be fully applied to all explicit parameters";
        let position, _, _ = inputs.(target) in
        let argument = Internal_error.nth arguments position in
        let accumulators = List.filteri (fun index _ -> index <> position) arguments in
        List.iter (fun accumulator ->
            if not (List.is_empty (calls accumulator)) then
              refuse Problem.RecursionDecrease
                "an argument of a selected call depends on the result of another call") accumulators;
        (target, expression, argument, accumulators) :: calls argument
    | None -> match expression.node with
      | Operation (_, operands) -> List.concat_map calls operands
      | Restrict restriction -> calls restriction.value
      | Represent (_, element) -> calls element
      | Measure measurement -> calls measurement.dictionary
      | Present presentation -> calls presentation.computed
      | Construct _ -> refuse Problem.RecursionCodata
          "a corecursive construction is accounted for by its guarded calls, not as a finite call computation"
      | Observe call -> List.concat_map calls (call.observed :: call.indices)
      (* A call that takes the local a definition binds would leave its
         scope in a state built outside the definition: only [compile]
         keeps such a call within its definition. *)
      | Let definition ->
          let found = calls definition.within in
          if List.exists (fun (_, call, _, _) -> List.mem definition.binding.id (free_locals call)) found then
            refuse Problem.RecursionEscape
              "a selected call takes a local that a definition binds outside the step's account of that definition";
          calls definition.bound @ found
      | Local _ | Global _ | Erased _ -> []
      | Apply (f, x) -> calls f @ calls x
      | Lambda (_, body) ->
          let found = calls body in
          if not (List.for_all (fun (_, call, _, _) -> invariant control expression call) found) then
            refuse Problem.RecursionEscape
              "a selected call inside a source lambda escapes the finite call computation";
          found
      | Match matching ->
          if List.exists (fun (branch : Functional_ir.branch) -> not (List.is_empty (calls branch.body))) matching.branches then
            refuse Problem.RecursionControl
              "recursive calls in an embedded case branch need a branch-specific execution account";
          calls matching.scrutinee in
  (* Whether an expression mentions a function of the cycle at all, wherever
     its calls sit: compiling it accounts for them. *)
  let rec recursive (expression : Functional_ir.expression) =
    visit ();
    (* Only a global can be a call; anything else is searched. *)
    match[@warning "-4"] expression.node with
    | Global constant -> Option.is_some (callee constant)
    | _ -> List.exists recursive (Functional_ir.children expression) in
  let splits = ref [] in
  (* The recursive fields of a constructor of the [index]th input, with
     their sorts: its own recursive arguments and its fields of a sibling
     sort. *)
  let recursive_fields index constructor fields =
    match List.find_opt (fun (declared : Datatype.constructor) -> term_equal declared.constant constructor)
            (datatype index).constructors with
    | None -> []
    | Some declared -> List.filter_map (fun (kind, field) -> match kind with
        | Datatype.Rec -> Some (field, sort index)
        | Field ty -> Option.map (fun sort -> field, sort) (sort_of ty)
        | Nested _ -> refuse Problem.RecursionNested "recursion through a nested datatype is not exported")
        (List.combine declared.arguments fields) in
  let rec compile index available (expression : Functional_ir.expression) =
    visit ();
    (* Only a match or a case in context branches. *)
    let[@warning "-4"] matching = match expression.node with Match matching -> Some matching
      | _ -> match Functional_ir.case_in_context ~control expression with
        | None -> None
        | Some _ as matching ->
            (try ignore (calls expression); None with
             | Refused problem when List.mem problem.Problem.code
                 [Problem.RecursionControl; Problem.RecursionEscape] -> matching) in
    match matching, expression.node with
    | Some matching, _ when List.is_empty (calls matching.scrutinee) ->
        let scrutinee, constructors = analysed matching in
        let scrutinee = pure [] scrutinee in
        let own = term_equal scrutinee (input index).variable in
        if not own then
          (match datatype_at (type_of scrutinee) with
           | Some (split : Datatype.t) when not (List.exists (fun (known : Datatype.t) -> type_equal known.ty split.ty) !splits) ->
               evidence split.cases; splits := split :: !splits
           | _ -> ());
        let branches = List.map2 (fun constructor (branch : Functional_ir.branch) ->
            let fields = List.map (fun (field : Functional_ir.binding) -> field.variable) branch.fields in
            let children = if own then recursive_fields index constructor fields else [] in
            constructor, fields, compile index (children @ available) branch.body) constructors matching.branches in
        materialize scrutinee branches computation
    | _ -> match local_binding expression with
    (* A local definition whose value makes no call is kept around the
       step's account of its body, so that a call taking the bound local
       stays within the definition rather than escaping it. *)
    | Some (binding, bound, within, combinator) when not (recursive bound) && recursive within ->
        let continuation = make_abstraction (binding.variable, compile index available within) in
        (match combinator with
         | Some combinator ->
             local_definition ~world ~add signature (pure [] expression);
             make (fst (destruct_constant combinator)) [pure [] bound; continuation] computation
         | None -> make_application (continuation, pure [] bound))
    | Some _ | None -> match calls expression with
      | [] -> make model.return_ [inject_result index (pure [] expression)] computation
      | selected ->
          let arguments = List.map (fun (target, _, argument, accumulators) ->
              let argument = pure [] argument in
              (match List.find_map (fun (term, sort) -> if term_equal argument term then Some sort else None) available with
               | Some found when found = sort target -> ()
               | _ -> refuse Problem.RecursionDecrease
                   "a selected call within a call cycle is not on a recursive field of the matched input");
              inject_state target (state_of argument (List.map (pure []) accumulators))) selected in
          let finish replacements = inject_result index (pure replacements expression) in
          match selected, arguments with
          | [target, call, _, _], [argument] ->
              let first = fresh "recursive_result" result_ty in
              let continuation = make_abstraction (first,
                  decode target first (fun value -> finish [call, value])) in
              make model.recur [argument; continuation] computation
          | (target, first_call, _, _) :: others, argument :: inputs ->
              law Calls; law Results_nil; law Results_cons;
              let list_result = list result_ty in
              let inputs = List.fold_right cons inputs (nil state_ty) in
              let first = fresh "recursive_result" result_ty and results = fresh "recursive_results" list_result in
              let nil_result = nil result_ty and cons_result = cons_at result_ty in
              (* Only actual results of exactly the requested arity, each in
                 its function's list, reach the source expression; every
                 other shape returns the actual first result. *)
              let rec unpack remaining replacements pending =
                visit ();
                let value = fresh "recursive_value" result_ty and tail = fresh "recursive_tail" list_result in
                match pending with
                | [] -> materialize remaining
                    [nil_result, [], finish replacements; cons_result, [value; tail], first] result_ty
                | (target, call, _, _) :: pending -> materialize remaining
                    [nil_result, [], first;
                     cons_result, [value; tail],
                       decode target value (fun element -> unpack tail ((call, element) :: replacements) pending)] result_ty in
              let continuation = make_abstractions ([first; results],
                  decode target first (fun element -> unpack results [first_call, element] others)) in
              make model.calls [argument; inputs; continuation] computation
          | _ -> Internal_error.violated "a mutual recursion step has the shape of its two calls" in
  (* The joint step runs the function whose list holds a state. *)
  let state = fresh "state" state_ty in
  let rec dispatch index =
    if index = count then make model.return_ [Tuple.tuple (List.map nil (Array.to_list results))] computation
    else
      let step = compile index [] members.(index).code.body in
      let own = fresh "call" states.(index) and rest = fresh "pending" (list states.(index)) in
      let parameters = input index :: accumulating.(index) in
      let components = if List.length parameters = 1 then [own]
        else Tuple.projections (List.length parameters) own in
      let step = substitute (List.map2 (fun value (parameter : Functional_ir.binding) ->
          value, to_variable parameter.variable) components parameters) step in
      materialize (Tuple.project count index state)
        [nil states.(index), [], dispatch (index + 1); cons_at states.(index), [own; rest], step] computation in
  let body = make_abstraction (state, dispatch 0) in
  (* The proof abstracts the body as a step known only by its value at each
     constructor of each function's input, as [prepare] does. *)
  let step = fresh "step" (type_of body) in
  let defining = List.concat (List.init count (fun index ->
      List.map (fun (constructor : Datatype.constructor) ->
          let fields = List.map (fun argument -> fresh "field" (Datatype.argument_type (datatype index).ty argument))
              constructor.arguments in
          let value = inject_state index (state_of (make_applications (constructor.constant, fields)) (variables index)) in
          make_iterated_forall (fields @ variables index,
            make_equation (make_application (step, value), make_application (body, value))))
        (datatype index).constructors)) in
  let result = fresh "result" result_ty in
  let application index = inject_result index (make_applications (sources.(index),
      List.map (fun (parameter : Functional_ir.binding) -> parameter.variable) members.(index).code.parameters)) in
  let evaluated stepping index =
    let state = inject_state index (state_of (input index).variable (variables index)) in
    make model.relation [stepping; make_application (stepping, state); result] prop_type in
  let property index = make_iterated_forall (variables index @ [result; step],
      make_implication (make_conjunctions defining,
        make_equation (evaluated step index, make_equation (result, application index)))) in
  (* One predicate for each sort: the conjunction of the properties of the
     functions taking it, or truth for a sort no function of the cycle takes. *)
  let positions = Array.make (List.length sorts) [] in
  Array.iteri (fun index _ -> positions.(sort index) <- positions.(sort index) @ [index]) members;
  let predicates = List.mapi (fun sort ty ->
      let variable = fresh "input" ty in
      let properties = List.map (fun index ->
          substitute [variable, to_variable (input index).variable] (property index)) positions.(sort) in
      make_abstraction (variable, if List.is_empty properties then truth_term else make_conjunctions properties))
      sorts in
  let claims = List.init count (fun index ->
      let inputs = (input index).variable :: variables index in
      let witness = make_exists (result, evaluated body index) in
      {agreement = make_iterated_forall (inputs @ [result],
           make_equation (evaluated body index, make_equation (result, application index)));
       finite = make_iterated_forall (inputs, witness); inputs; application = application index; witness;
       sort = sort index; position = Internal_error.expected "List.find_index" (List.find_index (( = ) index) positions.(sort index))}) in
  Array.iter (fun member -> List.iter add (Extraction_proof.complete_equations ~control syntax member.equations)) members;
  let bases = ref [] in
  let constructor_facts = constructor_facts (Environment.datatypes environment) evidence add bases in
  Array.iteri (fun index _ ->
      let datatype = datatype index in
      add datatype.cases;
      constructor_facts datatype) members;
  List.iter constructor_facts !splits;
  {joint_body = body; claims; joint_facts = List.rev !facts; joint_distinctness = List.rev !bases;
   joint_step = step; joint_defining = defining;
   joint_splits = List.map (fun (split : Datatype.t) -> Simp.mk_split split.cases) !splits @ List.map Simp.mk_split !view_splits;
   rule; predicates;
   joint_result = result}

let certify_group ?control ?(world = World.intuitionistic) ?syntax theory members =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    let joint = prepare_group control world ?syntax theory members in
    let ss = Simp.addsplits (List.fold_left Datatype.with_distinctness (Simp.addsimps Simp.basic_ss joint.joint_facts)
                               joint.joint_distinctness) joint.joint_splits
      |> controlled_simpset control world in
    (* The joint induction at the predicates: its steps follow from the
       model's laws, and it concludes each sort's predicate. *)
    (* Only the predicates are applied: the body's own redexes stay, so the
       conclusions state the body's evaluation as written. *)
    let predicate term =
      if is_application term && List.exists (term_equal (fst (destruct_application term))) joint.predicates
      then Conversion.beta_conversion term else Refusal.refuse "not an applied predicate" in
    let instance = Conversion.conversion_rule
        (Conversion.depth_conversion ~control (Conversion.try_conversion predicate))
        (Logic.specialise_list joint.predicates joint.rule) in
    let steps, _ = destruct_implication (conclusion instance) in
    let computation = snd (destruct_function_type (type_of joint.joint_body)) in
    let steps = checked control world theory steps (Tactics.then_ Tactics.beta_tac
        (branches control ss ~computation ~analysis:(case_analysis control world ?syntax theory)
           ~inputs:(List.map (fun claim -> type_of (Internal_error.head claim.inputs)) joint.claims))) in
    let concluded = Logic.conj_parts (List.length joint.predicates) (Logic.modus_ponens instance steps) in
    (* The actual body satisfies its own defining equations by reflexivity. *)
    let defined = Logic.list_conj (List.map (fun equation ->
        let variables, statement = strip_forall equation in
        let body = substitute [joint.joint_body, to_variable joint.joint_step] statement in
        Logic.generalise_list variables (Conversion.reflexive (fst (destruct_equation body)))) joint.joint_defining) in
    let receipts = List.map2 (fun (member : member) claim ->
        let shared = List.length (List.filter (fun other -> other.sort = claim.sort) joint.claims) in
        let property = Logic.specialise (Internal_error.head claim.inputs) (Internal_error.nth concluded claim.sort)
          |> Logic.conj_parts shared |> Fun.flip Internal_error.nth claim.position in
        let correctness = Logic.generalise_list (claim.inputs @ [joint.joint_result])
            (Logic.modus_ponens (Logic.specialise_list (Internal_error.tail claim.inputs @ [joint.joint_result; joint.joint_body]) property)
               defined) in
        if not (alpha_equal (conclusion correctness) claim.agreement) then
          refuse Problem.RecursionProof "the joint execution proof does not state the actual selected computation";
        (* Every input evaluates to the source's own value. *)
        let instance = Logic.specialise_list (claim.inputs @ [claim.application]) correctness in
        let evaluated = equality_modus_ponens (Conversion.sym instance) (Conversion.reflexive claim.application) in
        let totality = Logic.generalise_list claim.inputs (Logic.exists claim.witness claim.application evaluated) in
        {source = member.code.source; equations = member.equations; body = joint.joint_body; totality; correctness;
         correspondence = member.code.correspondence; functional_induction = None;
         group = List.map (fun (member : member) -> member.code.source) members; helpers = []})
        members joint.claims in
    Ok receipts
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.RecursionProof message]

let validate_group ?control ?(world = World.intuitionistic) ?syntax theory members receipts =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    let joint = prepare_group control world ?syntax theory members in
    let sources = List.map (fun (member : member) -> member.code.source) members in
    if List.compare_lengths members receipts <> 0 then
      refuse Problem.RecursionBinding "a call cycle's receipts do not bind each of its functions";
    List.iter2 (fun ((member : member), claim) receipt ->
        if not (term_equal member.code.source receipt.source && alpha_equal joint.joint_body receipt.body
                && List.equal term_equal receipt.group sources && Option.is_none receipt.functional_induction
                && compare_thm member.code.correspondence receipt.correspondence = 0
                && List.equal (fun first last -> compare_thm first last = 0) member.equations receipt.equations) then
          refuse Problem.RecursionBinding
            "execution receipt does not bind the actual selected cycle, equations and reconstructed body";
        let verify statement theorem =
          Search_control.step control;
          if not (Signature.admits (Theory.signature theory) theorem && List.is_empty (Kernel.context theorem)
                  && List.is_empty (hypotheses theorem) && World.leq (grade theorem) world
                  && alpha_equal statement (conclusion theorem)) then
            refuse Problem.RecursionEvidence
              "selected execution proof is foreign, open, excessive-world or proves a different computation" in
        verify claim.agreement receipt.correctness; verify claim.finite receipt.totality)
      (List.combine members joint.claims) receipts;
    Ok ()
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.RecursionProof message]

(* {1 Partial functions} *)

type partial = {
  function_constant : term; fixpoint : term; step : term; converges : term; graph : term;
  definition : thm; step_definition : thm; convergence : thm; unfold : thm;
}

let partial ?control ?(world = World.intuitionistic) theory function_constant =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    (* A partial function must be a constant. *)
    let[@warning "-4"] name = match function_constant with
      | Constant (symbol, _) -> symbol.name
      | _ -> refuse Problem.RecursionPartial "a partial function is a declared constant" in
    let fact suffix =
      match Theory.find_fact theory (Ident.of_string (name ^ "." ^ suffix)) with
      | Some {theorems = [theorem]; _} -> admit_evidence control world (Theory.signature theory) theorem; theorem
      | _ -> refuse Problem.RecursionPartial (name ^ " is not a partial function: it has no single fact " ^ name ^ "." ^ suffix) in
    let shape condition what = if not condition then refuse Problem.RecursionPartial (name ^ "." ^ what) in
    (* Only a constant head can be the function. *)
    let[@warning "-4"] same_head term = match fst (strip_applications term) with
      | Constant (symbol, _) -> symbol.name = name
      | _ -> false in
    let definition = fact "def" and step_definition = fact "step.def"
    and convergence = fact "converges" and unfold = fact "unfold" in
    (* [∀xs. f xs = fixpoint step (xs)]: the fixpoint and the step. *)
    let left, right = destruct_equation (snd (strip_forall (conclusion definition))) in
    shape (same_head left) "def does not define the function";
    (* Anything else is not the expected fixpoint. *)
    let[@warning "-4"] fixpoint, step = match strip_applications right with
      | (Constant _ as fixpoint), step :: _ :: _ ->
          let step_head, _ = strip_applications step in
          (match step_head with Constant _ -> () | _ -> shape false "def does not take a fixpoint of a declared step");
          fixpoint, step_head
      | _ -> refuse Problem.RecursionPartial (name ^ ".def does not take a fixpoint of a declared step") in
    (* [∀D i. step D i = body[D]]. *)
    let step_left, _ = destruct_equation (snd (strip_forall (conclusion step_definition))) in
    shape (term_equal (fst (strip_applications step_left)) step) "step.def does not define the step";
    (* [∀xs r. f xs ⇓ r ⇔ graph xs r] and [∀xs r. f xs ⇓ r ⇔ body ⇓ r]. *)
    (* Anything else is not the expected relation. *)
    let[@warning "-4"] relation statement what = match strip_applications statement with
      | (Constant _ as relation), [value; _] when same_head value -> relation
      | _ -> refuse Problem.RecursionPartial (name ^ "." ^ what ^ " does not state the convergence of the function") in
    let converged, graph_side = destruct_equation (snd (strip_forall (conclusion convergence))) in
    let converges = relation converged "converges" in
    (* Anything else is not the expected graph. *)
    let[@warning "-4"] graph = match fst (strip_applications graph_side) with
      | Constant _ as graph -> graph
      | _ -> refuse Problem.RecursionPartial (name ^ ".converges does not relate convergence to a graph") in
    let unfolded, body_side = destruct_equation (snd (strip_forall (conclusion unfold))) in
    shape (term_equal (relation unfolded "unfold") converges && term_equal (fst (strip_applications body_side)) converges)
      "unfold does not unfold the convergence of the function";
    Ok {function_constant; fixpoint; step; converges; graph; definition; step_definition; convergence; unfold}
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make Problem.RecursionPartial message]

(* {1 Guarded corecursion}

   A construction's calls of itself return at once, with a layer computed
   only when observed. A call is guarded when its result is only stored:
   as a whole recursive field, or among the arguments of datatype
   constructors in a nested field, possibly under a case or local
   definition that does not itself call, or as the body of a function
   that a field stores, which calls only when it is applied. Its result is
   then never observed while the layer that holds it is being computed, so
   forcing a layer forces no layer of the same construction. *)

type guarded = {guarded_source : term; guarded_correspondence : thm}

let guarded_source receipt = receipt.guarded_source

let guard ?control (code : Functional_ir.t) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> try
    let constructors = List.concat_map (fun (datatype : Functional_ir.datatype) ->
        List.map (fun (constructor : Functional_ir.constructor) -> constructor.constant) datatype.constructors)
        code.datatypes in
    let rec calls (expression : Functional_ir.expression) =
      Search_control.step control;
      (match[@warning "-4"] expression.node with Global constant -> term_equal constant code.source | _ -> false)
      || List.exists calls (Functional_ir.children expression) in
    (* The map of a nested observation's container, as the corecursor's
       computation law under that observation applies it: [o (unfold step
       s) = m (unfold step) (…)], or [λi. m (unfold step) (…)]. It stores what the function it applies
       returns, observing none of it. *)
    let maps = List.concat_map (fun (instance : Functional_ir.codata) ->
        List.filter_map (fun law ->
            match as_equation (snd (strip_forall (conclusion law))) with
            | None -> None
            (* An indexed observation's law may state its layer as a function of the indices. *)
            (* Only an observation and a mapped call are this shape. *)
            | Some (left, right) -> match[@warning "-4"] strip_applications left, strip_applications (snd (strip_abstractions right)) with
              | (Constant (observation, _), _), (Constant (map, _), _ :: _ :: _)
                when List.exists (fun (candidate : Source_codata.observation) -> candidate.kind = Nested
                    && (match candidate.constant with Constant (other, _) -> symbol_equal observation other | _ -> false))
                    instance.observations -> Some map
              | _ -> None) instance.evidence) code.codata in
    (* Only a global can be the recursive call. *)
    let[@warning "-4"] rec partial (expression : Functional_ir.expression) = match strip expression [] with
      | {node = Global constant; _}, arguments when term_equal constant code.source -> not (List.exists calls arguments)
      (* [λx. f a₁ … aₙ x], as a copattern's map writes the partial call. *)
      | {node = Lambda (_, body); _}, [] -> partial body
      | _ -> not (calls expression) in
    (* [holder] admits a call as the whole value, as a recursive field
       holds one; datatype constructors hold calls among their arguments,
       and a container's map holds what a partial call returns. A stored
       function holds what its body returns: computing the layer makes the
       function and calls nothing, and applying it later is an
       observation of a layer already computed. *)
    let rec stored holder (expression : Functional_ir.expression) =
      Search_control.step control;
      not (calls expression) ||
      (* Only a let or an abstraction can store the holder. *)
      match[@warning "-4"] expression.node with
      | Let definition -> not (calls definition.bound) && stored holder definition.within
      | Lambda (_, body) -> stored true body
      | Match matching -> not (calls matching.scrutinee) &&
          List.for_all (fun (branch : Functional_ir.branch) -> stored holder branch.body) matching.branches
      | _ -> match strip expression [] with
        | {node = Global constant; _}, arguments when term_equal constant code.source ->
            holder && not (List.exists calls arguments)
        | {node = Global constant; _}, arguments when List.exists (term_equal constant) constructors ->
            List.for_all (stored true) arguments
        | {node = Global (Constant (identity, _)); _}, applied :: rest
          when List.exists (symbol_equal identity) maps ->
            partial applied && not (List.exists calls rest)
        | _ -> false in
    (* Only a construction can be guarded. *)
    match[@warning "-4"] code.body.node with
    | Construct fields ->
        List.iter (fun (field : Functional_ir.codata_field) ->
            let admitted = match field.selector.kind with
              | Value -> not (calls field.result)
              | Recursive -> stored true field.result
              | Nested -> stored false field.result in
            if not admitted then
              refuse Problem.RecursionGuard
                ("the observation " ^ field.selector.name
                 ^ " of a corecursive construction uses a call of the construction other than by storing its result"))
          fields;
        Ok {guarded_source = code.source; guarded_correspondence = code.correspondence}
    | _ -> refuse Problem.RecursionGuard "only a construction of codata fields has a guardedness account"
  with Refused problem -> Error [problem]

let validate_guarded ?control (code : Functional_ir.t) receipt =
  if not (term_equal code.source receipt.guarded_source
          && compare_thm code.correspondence receipt.guarded_correspondence = 0) then
    Error [Problem.make Problem.RecursionBinding "guardedness receipt does not bind the actual construction"]
  else Result.map ignore (guard ?control code)
