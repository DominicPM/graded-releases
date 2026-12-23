[@@@warning "+4"]

open Graded
open Kernel
open Syntax

let datatype_of_eliminator datatypes = function
  | Constant (symbol, _) ->
      List.find_map (fun (_, datatype) ->
          match Datatype.eliminator datatype with
          | Constant (other, _) when symbol_equal symbol other -> Some datatype
          | Constant _ | Variable _ | Application _ | Abstraction _ -> None) datatypes
  | Variable _ | Application _ | Abstraction _ -> None

type binding = {id : int; name : string; variable : term; ty : simple_type}
type subtype_declaration = {ty : simple_type; carrier : simple_type; rep : term; injective : thm; range : thm}
type subtype = {ty : simple_type; carrier : simple_type; rep : term; injective : thm; range : thm;
                declaration : subtype_declaration}
type expression = {ty : simple_type; node : node}
and node = Local of binding | Global of term | Apply of expression * expression
  | Lambda of binding * expression | Match of matching
  | Operation of Functional_operation.t * expression list
  | Represent of subtype * expression | Restrict of restriction
  | Let of local_definition | Observe of observation_call | Measure of measurement | Present of presentation
  | Construct of codata_field list
  | Erased of term
and measurement = {measure : Mapping.measure; natural : term; parameter : term; dictionary : expression}
and presentation = {presented : term; conversion : thm; computed : expression}
and codata_field = {selector : Source_codata.observation; arguments : binding list; result : expression}
and observation_call = {observation : Source_codata.observation; observed : expression; indices : expression list}
and local_definition = {combinator : term; binding : binding; bound : expression; within : expression;
                        pattern : bool}
and restriction = {subtype : subtype; value : expression; element : term; characterisation : thm; membership : thm}
and matching = {scrutinee : expression; test : bool; branches : branch list; eliminator : term option;
                view : term list option; operands : expression list}
and branch = {constructor : term; fields : binding list; body : expression; applied : int}
type constructor = {constant : term; fields : simple_type list}
type declaration = {ty : simple_type; constructors : constructor list; evidence : thm list;
                    distinctness : Constructor_distinctness.t option}
type datatype = {ty : simple_type; constructors : constructor list; evidence : thm list; declaration : declaration}
type codata_declaration = {ty : simple_type; observations : Source_codata.observation list; evidence : thm list}
type codata = {ty : simple_type; observations : Source_codata.observation list; evidence : thm list;
               declaration : codata_declaration}
type t = {source : term; parameters : binding list; body : expression; globals : term list;
          datatypes : datatype list; codata : codata list; subtypes : subtype list; correspondence : thm; nodes : int;
          operations : Functional_operation.selection}
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
type position = Spine | Scalar | Nested
module Positions = Set.Make (struct
  type t = simple_type * position
  let compare (left, position) (right, other) =
    let order = type_compare left right in if order = 0 then Stdlib.compare position other else order
end)
module Symbols = Map.Make (struct type t = type_constructor symbol let compare = symbol_compare end)
exception Refused of Problem.t
exception Mapping_refused of Problem.t list
let refuse code message = raise (Refused (Problem.make code message))

let irrelevance theory =
  let known = ref Types.empty in
  let rec irrelevant ty =
    type_equal ty prop_type
    || match ty with
      | Type_application (symbol, [_; result], _) when symbol_equal symbol function_symbol -> irrelevant result
      | Type_variable _ -> false
      | Type_application _ ->
          match Types.find_opt ty !known with
          | Some found -> found
          | None ->
              (* A comprehension is its carrier at run time, so one over
                 predicates, such as [set α], is erased with them. *)
              let found = match Source_subtype.declared theory ty with
                | Some (generic : Subtype.t) ->
                    irrelevant (substitute_types (Syntax.type_match generic.ty ty [])
                                  (snd (destruct_function_type (type_of generic.rep))))
                | None -> false in
              known := Types.add ty found !known; found in
  irrelevant

(* A measure's value at the source term of its dictionary. *)
let measured source measurement =
  substitute [source measurement.dictionary, to_variable measurement.parameter] measurement.natural

(* The source [λb₁ … bⱼ. k] of a body over the binders [b₁ … bₙ] that
   applies [k] to the last [applied] of them, [k bⱼ₊₁ … bₙ]; with none
   applied, the abstraction of the body over them all. *)
let abstracted applied binders body =
  let rec unapply count body binders =
    if count = 0 then body else match[@warning "-4"] body, binders with
      | Application (handler, operand, _), binder :: earlier when term_equal operand binder ->
          unapply (count - 1) handler earlier
      | _ -> refuse Problem.IrBinding "an applied body does not apply its handler to its last binders" in
  let reversed = List.rev binders in
  let handler = unapply applied body reversed in
  make_abstractions (List.rev (List.filteri (fun index _ -> index >= applied) reversed), handler)

let rec term control expression =
  Search_control.step control;
  match expression.node with
  | Local binding -> binding.variable
  | Global constant -> constant
  | Operation (operation, operands) -> make_applications (Functional_operation.source operation,
      List.map (term control) operands)
  | Apply (f, x) -> make_application (term control f, term control x)
  | Lambda (binding, body) -> make_abstraction (binding.variable, term control body)
  | Represent (subtype, element) -> make_application (subtype.rep, term control element)
  | Restrict restriction -> restriction.element
  | Measure measurement -> measured (term control) measurement
  | Present presentation -> presentation.presented
  | Erased value -> value
  | Observe call -> make_applications (call.observation.constant,
      List.map (term control) (call.observed :: call.indices))
  | Let definition -> make_applications (definition.combinator, [term control definition.bound;
      abstracted (if definition.pattern then 1 else 0) [definition.binding.variable] (term control definition.within)])
  | Match {scrutinee; branches; eliminator = Some eliminator; operands; _} ->
      let operands = List.map (term control) operands in
      if not (List.for_all is_variable operands) then
        refuse Problem.IrBinding "a case is applied to an operand that is not a variable";
      make_applications (eliminator, List.map (fun (branch : branch) ->
          abstracted branch.applied (List.map (fun binding -> binding.variable) branch.fields @ operands)
            (term control branch.body))
          branches @ term control scrutinee :: operands)
  | Match _ -> refuse Problem.IrCase "a recovered case has a logical relation, not an implicit source case combinator"
  | Construct _ -> refuse Problem.IrCodata "a constructed codata value has observation equations, not a source term"

let children expression = match expression.node with
  | Local _ | Global _ | Erased _ -> []
  | Apply (f, x) -> [f; x]
  | Lambda (_, body) -> [body]
  | Operation (_, operands) -> operands
  | Represent (_, element) -> [element]
  | Restrict restriction -> [restriction.value]
  | Measure measurement -> [measurement.dictionary]
  | Present presentation -> [presentation.computed]
  | Let definition -> [definition.bound; definition.within]
  | Observe call -> call.observed :: call.indices
  | Construct fields -> List.map (fun field -> field.result) fields
  | Match matching -> matching.scrutinee :: List.map (fun (branch : branch) -> branch.body) matching.branches

let global expression = match expression.node with
  | Global constant -> Some constant
  | Local _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
  | Present _ | Construct _ | Erased _ -> None

let local expression = match expression.node with
  | Local binding -> Some binding
  | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
  | Present _ | Construct _ | Erased _ -> None

let applications expression =
  let rec spine arguments expression = match expression.node with
    | Apply (f, x) -> spine (x :: arguments) f
    | Local _ | Global _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
    | Present _ | Construct _ | Erased _ -> expression, arguments in
  spine [] expression

let lambdas ?limit expression =
  let rec leading count bindings expression = match expression.node with
    | Lambda (binding, body) when count <> Some 0 ->
        leading (Option.map (fun count -> count - 1) count) (binding :: bindings) body
    | Lambda _ | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
    | Present _ | Construct _ | Erased _ -> List.rev bindings, expression in
  leading limit [] expression

let opened count expression =
  let rec leading count bindings expression =
    if count = 0 then Some (List.rev bindings, expression) else match expression.node with
      | Lambda (binding, body) -> leading (count - 1) (binding :: bindings) body
      | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
      | Present _ | Construct _ | Erased _ -> None in
  leading count [] expression

type helper_choice = Selected_helper of t | Ambiguous_helper
type helper_index = helper_choice Terms.t
let empty_helper_index = Terms.empty

let index_helpers ~control helpers =
  Search_control.observe control @@ fun () ->
  List.fold_left (fun index (helper : t) ->
      Search_control.step control;
      let choice = if Terms.mem helper.source index then Ambiguous_helper else Selected_helper helper in
      Terms.add helper.source choice index) empty_helper_index helpers

(* This only proposes an analysis expression. Its eventual execution theorem
   must still bind the original selected source, including the helpers. *)
let expand_callbacks ~control ~callee ~helpers (code : t) =
  Search_control.observe control @@ fun () ->
  let maximum_nodes = 100000 and maximum_depth = 128 in
  let nodes = ref 0 and next = ref 0 and variables = ref Terms.empty in
  let visit depth =
    Search_control.step control;
    incr nodes;
    if depth > maximum_depth || !nodes > maximum_nodes then
      refuse Problem.RecursionExpansionLimit "selected callback expansion exceeds its syntax allowance" in
  let remember (binding : binding) =
    visit 0;
    next := max !next binding.id;
    variables := Terms.add binding.variable () !variables in
  let callbacks = ref false in
  let rec inspect depth under_lambda (expression : expression) =
    visit depth;
    (* Only a binder is remembered. *)
    (match[@warning "-4"] expression.node with
     | Local binding | Lambda (binding, _) -> remember binding
     | Global constant when under_lambda && term_equal constant callee -> callbacks := true
     | Let definition -> remember definition.binding
     | Match matching -> List.iter (fun (branch : branch) -> List.iter remember branch.fields) matching.branches
     | Construct fields -> List.iter (fun (field : codata_field) -> List.iter remember field.arguments) fields
     | _ -> ());
    let under_lambda = under_lambda || match[@warning "-4"] expression.node with Lambda _ -> true | _ -> false in
    List.iter (inspect (depth + 1) under_lambda) (children expression) in
  let fresh (binding : binding) =
    let rec choose () =
      visit 0;
      if !next = max_int then refuse Problem.RecursionExpansionLimit "callback binding identifiers are exhausted";
      incr next;
      let name = "callback_" ^ string_of_int !next in
      let variable = make_variable (name, binding.ty) in
      if Terms.mem variable !variables then choose () else begin
        variables := Terms.add variable () !variables;
        {binding with id = !next; name; variable}
      end in
    choose () in
  (* A replacement maps a binding's identity to its variable and the value
     taking its place. *)
  let rec clone depth replacements (expression : expression) =
    visit depth;
    let clone = clone (depth + 1) in
    let bind replacements binding =
      let renamed = fresh binding in
      renamed, (binding.id, (binding.variable, {ty = renamed.ty; node = Local renamed})) :: replacements in
    let bind_all replacements bindings =
      let bindings, replacements = List.fold_left (fun (bindings, replacements) binding ->
          let binding, replacements = bind replacements binding in binding :: bindings, replacements)
          ([], replacements) bindings in
      List.rev bindings, replacements in
    match expression.node with
    | Local binding ->
        (match List.assoc_opt binding.id replacements with
         | None -> expression
         | Some (_, value) -> clone [] value)
    | Lambda (binding, body) ->
        let binding, replacements = bind replacements binding in
        {expression with node = Lambda (binding, clone replacements body)}
    | Let definition ->
        let bound = clone replacements definition.bound in
        let binding, replacements = bind replacements definition.binding in
        {expression with node = Let {definition with binding; bound; within = clone replacements definition.within}}
    | Match matching ->
        let branches = List.map (fun (branch : branch) ->
            let fields, replacements = bind_all replacements branch.fields in
            {branch with fields; body = clone replacements branch.body}) matching.branches in
        {expression with node = Match {matching with scrutinee = clone replacements matching.scrutinee; branches;
            operands = List.map (clone replacements) matching.operands}}
    | Apply (f, x) -> {expression with node = Apply (clone replacements f, clone replacements x)}
    | Operation (operation, operands) -> {expression with node = Operation (operation, List.map (clone replacements) operands)}
    | Represent (subtype, value) -> {expression with node = Represent (subtype, clone replacements value)}
    | Restrict restriction ->
        (* The source element and its evidence, whose hypotheses are the
           guards in scope, speak of the replaced bindings too. *)
        let evidence = [restriction.characterisation; restriction.membership] in
        let free = free_variables_of_list (restriction.element
            :: List.concat_map (fun theorem -> conclusion theorem :: hypotheses theorem @ context theorem) evidence) in
        let substitution = List.filter_map (fun (_, (variable, value)) ->
            if List.exists (term_equal variable) free then Some (term control value, to_variable variable) else None)
            replacements in
        let rename = instantiate_variables substitution in
        {expression with node = Restrict {restriction with value = clone replacements restriction.value;
            element = substitute substitution restriction.element;
            characterisation = rename restriction.characterisation; membership = rename restriction.membership}}
    | Observe call -> {expression with node = Observe {call with observed = clone replacements call.observed;
        indices = List.map (clone replacements) call.indices}}
    (* A measure's value and parameter, and a presented dictionary, are
       closed but for the dictionary they are given. *)
    | Measure measurement -> {expression with node = Measure {measurement with dictionary = clone replacements measurement.dictionary}}
    | Present presentation -> {expression with node = Present {presentation with computed = clone replacements presentation.computed}}
    | Construct fields -> {expression with node = Construct (List.map (fun (field : codata_field) ->
        let arguments, replacements = bind_all replacements field.arguments in
        {field with arguments; result = clone replacements field.result}) fields)}
    | Global _ | Erased _ -> expression in
  (* Only an application has a head to strip. *)
  let[@warning "-4"] rec strip expression arguments = match expression.node with
    | Apply (f, x) -> strip f (x :: arguments)
    | _ -> expression, arguments in
  let rec mentions depth expression =
    visit depth;
    (* Only a global can be the callee; anything else is searched. *)
    match[@warning "-4"] expression.node with
    | Global constant -> term_equal constant callee
    | _ -> List.exists (mentions (depth + 1)) (children expression) in
  let used = ref Terms.empty and consulted = ref Terms.empty and selections = ref 0 in
  let available source =
    match Terms.find_opt source helpers with
    | None -> None
    | Some Ambiguous_helper ->
        refuse Problem.RecursionExpansionSelection "a callback helper has several selected implementations"
    | Some (Selected_helper helper) ->
        if not (Terms.mem source !consulted) then begin
          if !selections = 1024 then
            refuse Problem.RecursionExpansionLimit "too many selected callback helpers";
          incr selections;
          consulted := Terms.add source () !consulted
        end;
        Some helper in
  let acyclic = ref Terms.empty in
  let check_acyclic (helper : t) =
    if not (Terms.mem helper.source !acyclic) then begin
      let seen = ref Terms.empty in
      let rec walk depth source =
        visit depth;
        if term_equal source helper.source || term_equal source callee then
          refuse Problem.RecursionExpansionCycle "a callback helper participates in a recursive call cycle";
        if not (Terms.mem source !seen) then begin
          seen := Terms.add source () !seen;
          match available source with
          | None -> ()
          | Some next ->
              List.iter (walk (depth + 1)) next.globals
        end in
      List.iter (walk 0) helper.globals;
      acyclic := Terms.add helper.source () !acyclic
    end in
  (* A function value: a lambda, or a selected helper applied to fewer
     operands than it takes, each one a value, as a tuple pattern's
     [uncurry (λa b. t)] is. Its application to the rest evaluates nothing
     before the helper's own body. *)
  let rec value (expression : expression) = match[@warning "-4"] expression.node with
    | Local _ | Global _ | Lambda _ -> true
    | Apply _ ->
        let head, operands = strip expression [] in
        (match[@warning "-4"] head.node with
         | Global constant ->
             (match Terms.find_opt constant helpers with
              | Some (Selected_helper helper) ->
                  List.length operands < List.length helper.parameters && List.for_all value operands
              | Some Ambiguous_helper | None -> false)
         | _ -> false)
    | _ -> false in
  let callback depth (operand : expression) = match[@warning "-4"] operand.node with
    | Lambda _ -> mentions depth operand
    | Apply _ -> value operand && mentions depth operand
    | _ -> false in
  (* A selected nonrecursive helper applied to all its operands, one of them
     a function value calling the callee. *)
  let saturated depth expression =
    let head, operands = strip expression [] in
    (* Only a function value can consume the operand. *)
    if not (List.exists (callback (depth + 1)) operands) then None
    (* Only a global head can be a helper. *)
    else match[@warning "-4"] head.node with
      | Global constant ->
          (match available constant with
           | Some helper when List.length operands = List.length helper.parameters
                              && not (List.exists (term_equal helper.source) helper.globals) ->
               Some (helper, operands)
           | Some _ | None -> None)
      | _ -> None in
  let rec expand depth expression =
    visit depth;
    match saturated depth expression with
    | Some (helper, operands) ->
        check_acyclic helper;
        if not (Terms.mem helper.source !used) then begin
          List.iter remember helper.parameters;
          inspect 0 false helper.body
        end;
        used := Terms.add helper.source helper !used;
        let replacements, bindings = List.fold_left2 (fun (replacements, bindings) (parameter : binding) (operand : expression) ->
            if not (type_equal parameter.ty operand.ty) then
              refuse Problem.RecursionExpansionType "a selected callback helper has a different operand type";
            (* A value is substituted; anything else is bound. *)
            if value operand then ((parameter.id, (parameter.variable, operand)) :: replacements, bindings)
            else
              let binding = fresh parameter in
              (parameter.id, (parameter.variable, {ty = binding.ty; node = Local binding})) :: replacements,
              (binding, operand) :: bindings) ([], []) helper.parameters operands in
        let body = expand (depth + 1) (clone (depth + 1) replacements helper.body) in
        List.fold_left (fun (body : expression) ((binding : binding), operand) ->
            let operand = expand (depth + 1) operand in
            {ty = body.ty; node = Apply ({ty = make_function_type (binding.ty, body.ty);
                node = Lambda (binding, body)}, operand)}) body bindings
    | _ ->
        let descend = expand (depth + 1) in
        match expression.node with
        | Apply (original, x) ->
            let f = descend original in
            (* Only a lambda mentioning itself is rewritten. *)
            (match[@warning "-4"] f.node with
             | Lambda (binding, body) when mentions (depth + 1) f ->
                 (* Substitution is safe only for an already-created lambda
                    or a value. A computed input remains a once-only binding. *)
                 if value x then descend (clone (depth + 1) [binding.id, (binding.variable, x)] body)
                 else {expression with node = Apply (f, descend x)}
             | _ ->
                 (* A substitution may leave a helper applied to the rest of
                    its operands, as a nested tuple pattern's handler leaves
                    [uncurry (λb c. t) q] once it has taken its first field:
                    that application is expanded in turn. *)
                 let applied = {expression with node = Apply (f, x)} in
                 if f != original && Option.is_some (saturated depth applied) then descend applied
                 else {expression with node = Apply (f, descend x)})
        | Lambda (binding, body) -> {expression with node = Lambda (binding, descend body)}
        | Let definition -> {expression with node = Let {definition with
            bound = descend definition.bound; within = descend definition.within}}
        | Match matching -> {expression with node = Match {matching with scrutinee = descend matching.scrutinee;
            branches = List.map (fun (branch : branch) -> {branch with body = descend branch.body}) matching.branches}}
        | Operation (operation, operands) -> {expression with node = Operation (operation, List.map descend operands)}
        | Represent (subtype, value) -> {expression with node = Represent (subtype, descend value)}
        | Restrict restriction -> {expression with node = Restrict {restriction with value = descend restriction.value}}
        | Observe call -> {expression with node = Observe {call with observed = descend call.observed;
            indices = List.map descend call.indices}}
        | Measure measurement -> {expression with node = Measure {measurement with dictionary = descend measurement.dictionary}}
        | Present presentation -> {expression with node = Present {presentation with computed = descend presentation.computed}}
        | Construct fields -> {expression with node = Construct (List.map (fun (field : codata_field) ->
            {field with result = descend field.result}) fields)}
        | Local _ | Global _ | Erased _ -> expression in
  try
    List.iter remember code.parameters;
    inspect 0 false code.body;
    let body = if !callbacks then expand 0 code.body else code.body in
    Ok (body, List.map snd (Terms.bindings !used))
  with Refused problem -> Error [problem]

(* The equation each branch of a match guards its body with: its scrutinee
   is its constructor applied to its fields, or for a match of a codata
   view, the observed value is the branch's view constructor. *)
let branch_guards source matching =
  (* Only an observed view has its own constructors. *)
  let[@warning "-4"] value, constructors = match matching.view, matching.scrutinee.node with
    | Some constructors, Observe call -> source call.observed, constructors
    | _ -> source matching.scrutinee, List.map (fun (branch : branch) -> branch.constructor) matching.branches in
  List.map2 (fun (branch : branch) constructor ->
      make_equation (value, make_applications (constructor, List.map (fun binding -> binding.variable) branch.fields)))
    matching.branches constructors

let pure_term ?control expression =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  try Ok (term control expression) with Refused problem -> Error [problem]

let case_in_context ~control expression =
  let rec find rebuild expression =
    Search_control.step control;
    match expression.node with
    | Match matching -> Some {matching with eliminator = None;
        branches = List.map (fun (branch : branch) -> {branch with body = rebuild branch.body}) matching.branches}
    | Apply (f, x) ->
        (match find (fun replacement -> rebuild {expression with node = Apply (replacement, x)}) f with
         | Some _ as found -> found
         | None -> find (fun replacement -> rebuild {expression with node = Apply (f, replacement)}) x)
    | Operation (operation, operands) ->
        let rec seek previous = function
          | [] -> None
          | operand :: rest ->
              (match find (fun replacement -> rebuild {expression with node = Operation (operation,
                  List.rev_append previous (replacement :: rest))}) operand with
               | Some _ as found -> found
               | None -> seek (operand :: previous) rest) in
        seek [] operands
    | Local _ | Global _ | Lambda _ | Let _ | Construct _ | Observe _ | Measure _ | Present _
    | Represent _ | Restrict _ | Erased _ -> None in
  (* A match is the case already; anything else is searched. *)
  match[@warning "-4"] expression.node with Match _ -> None | _ -> find Fun.id expression

let relation control expression =
  let rec variables found = function
    | [] -> found
    | expression :: pending ->
        Search_control.step control;
        match expression.node with
        | Local binding -> variables (binding.variable :: found) pending
        | Global _ -> variables found pending
        | Erased value -> variables (List.rev_append (free_variables value) found) pending
        | Apply (f, x) -> variables found (f :: x :: pending)
        | Operation (_, operands) -> variables found (operands @ pending)
        | Observe call -> variables found (call.observed :: call.indices @ pending)
        | Represent (_, element) -> variables found (element :: pending)
        | Measure measurement -> variables found (measurement.dictionary :: pending)
        | Present presentation -> variables found (presentation.computed :: pending)
        | Restrict restriction ->
            variables (List.rev_append (free_variables restriction.element) found) (restriction.value :: pending)
        | Lambda (binding, body) -> variables (binding.variable :: found) (body :: pending)
        | Let definition ->
            variables (definition.binding.variable :: found) (definition.bound :: definition.within :: pending)
        | Construct fields ->
            let found = List.fold_left (fun found field ->
                List.rev_append (List.map (fun binding -> binding.variable) field.arguments) found) found fields in
            variables found (List.rev_append (List.map (fun field -> field.result) fields) pending)
        | Match matching ->
            let found = List.fold_left (fun found (branch : branch) ->
                List.rev_append (List.map (fun binding -> binding.variable) branch.fields) found) found matching.branches in
            variables found (matching.scrutinee :: List.rev_append (List.map (fun (branch : branch) -> branch.body) matching.branches) pending) in
  let result = Extraction_proof.apart (variables [] [expression]) "result" expression.ty in
  let rec evaluate expression =
    Search_control.step control;
    (* Only a recovered match has its own proof obligation: a case that
       keeps its eliminator is that source term. *)
    match[@warning "-4"] expression.node with
    | Match ({eliminator = None; _} as matching) ->
        make_abstraction (result, make_disjunctions (List.map2 (fun (branch : branch) guard ->
            let fields = List.map (fun binding -> binding.variable) branch.fields in
            make_iterated_exists (fields, make_conjunction (guard, make_application (evaluate branch.body, result))))
            matching.branches (branch_guards (term control) matching)))
    | Construct fields ->
        make_abstraction (result, make_conjunctions (List.map (fun field ->
            let indices = List.map (fun binding -> binding.variable) field.arguments in
            make_iterated_forall (indices, make_equation (
                make_applications (field.selector.constant, result :: indices), term control field.result))) fields))
    | _ -> make_abstraction (result, make_equation (result, term control expression)) in
  evaluate expression

(* Every restriction against the branch guards in scope at it, as lowering
   checked it; a later signature, world or catalogue can refuse it. *)
let validate_subtypes ?control ?(world = World.intuitionistic) theory lowered =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rec check guards expression =
    Search_control.step control;
    match expression.node with
    | Local _ | Global _ | Erased _ -> ()
    | Apply (f, x) -> check guards f; check guards x
    | Lambda (_, body) -> check guards body
    | Operation (_, operands) -> List.iter (check guards) operands
    | Observe call -> List.iter (check guards) (call.observed :: call.indices)
    | Measure measurement -> check guards measurement.dictionary
    | Present presentation -> check guards presentation.computed
    | Construct fields -> List.iter (fun field -> check guards field.result) fields
    | Let definition ->
        check guards definition.bound;
        let guard = make_equation (definition.binding.variable, term control definition.bound) in
        check (guard :: guards) definition.within
    | Represent (subtype, element) ->
        if not (Option.fold ~none:false ~some:(fun (found : Subtype.t) -> term_equal found.rep subtype.rep)
                  (Source_subtype.find theory subtype.ty)) then
          refuse Problem.FunctionalSubtypeEvidence "a representation no longer reads its comprehension";
        check guards element
    | Restrict restriction ->
        (match Source_subtype.validate ~world theory ~guards ~element:restriction.element
                 ~value:(term control restriction.value)
                 ~characterisation:restriction.characterisation ~membership:restriction.membership with
         | Ok () -> () | Error problems -> raise (Mapping_refused problems));
        check guards restriction.value
    | Match matching ->
        check guards matching.scrutinee;
        List.iter2 (fun (branch : branch) guard -> check (guard :: guards) branch.body)
          matching.branches (branch_guards (term control) matching) in
  try check [] lowered.body; Ok () with Refused problem -> Error [problem] | Mapping_refused problems -> Error problems

let subtype (lowered : t) ty = List.find_opt (fun (subtype : subtype) -> type_equal subtype.ty ty) lowered.subtypes
let carriers ?(mappings = Mapping.empty) ?theory lowered =
  let table = List.fold_left (fun found (code : t) -> List.fold_left (fun found (subtype : subtype) ->
      Types.add subtype.ty subtype.carrier found) found code.subtypes) Types.empty lowered in
  fun ty -> match Types.find_opt ty table with
    | Some _ as found -> found
    | None -> match Mapping.measured_dictionary mappings ty with
      | Some _ -> Some nat_type
      | None ->
          (* A comprehension at a type no IR lists, such as a schematic
             datatype field, unless a selected representation claims it. *)
          if Option.is_some (Mapping.representation_entry mappings ty) then None else
          Option.bind theory (fun theory -> Option.map (fun (subtype : Subtype.t) ->
              snd (destruct_function_type (type_of subtype.rep))) (Source_subtype.find theory ty))
let rec present_carriers carrier ty = match carrier ty with
  | Some host -> present_carriers carrier host
  | None -> match ty with
    | Type_variable _ -> ty
    | Type_application (symbol, arguments, _) -> apply_type symbol (List.map (present_carriers carrier) arguments)

let evaluation_relation ?control lowered =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () -> relation control lowered.body

(* A function is reified from its recovered source cases, or from the
   observation equations of a corecursive construction. *)
type input = Recovered of Functional_lower.t | Corecursive of Source_corecursion.t

let reify ?control ?(world = World.intuitionistic) ?dispatch ?(mappings = Mapping.empty) ?(operations = Functional_operation.empty ()) ?implementations ?(contexts = []) ?(interpreted = []) ?natural theory input =
  let control = Search_control.resolve control in
  let source, source_parameters, names, correspondence, facts = match input with
    | Recovered recovered -> recovered.source, recovered.parameters, recovered.names, recovered.correspondence,
        recovered.equations @ recovered.datatype_evidence
        @ List.concat_map Constructor_distinctness.premises recovered.distinctness
        @ recovered.case_evidence
    | Corecursive construction -> construction.constant, construction.parameters, [], construction.equations, [] in
  let signature = Theory.signature theory and bound = world and irrelevant = irrelevance theory in
  Search_control.observe control @@ fun () -> try
    let interpreted = List.fold_left (fun set term ->
        Search_control.step control;
        if not (is_constant (fst (strip_applications term)) &&
            Signature.admits_term signature term && free_variables term = [] &&
            World.leq (term_support term) bound) then
          refuse Problem.IrInterpreted "interpreted globals require closed admitted constant applications";
        Terms.add term () set) Terms.empty interpreted in
    let evidence theorem =
      Search_control.step control;
      if not (Signature.admits signature theorem) then refuse Problem.IrSignature "functional IR evidence belongs to another signature";
      if not (List.is_empty (hypotheses theorem) && List.is_empty (context theorem)) then
        refuse Problem.IrOpen "functional IR evidence has hypotheses or variable context";
      if not (World.leq (grade theorem) bound) then refuse Problem.Grade "functional IR evidence exceeds the selected world or has unresolved identities" in
    List.iter evidence (correspondence :: facts);
    if not (Signature.admits_term signature source) then refuse Problem.IrSignature "functional IR source belongs to another signature";
    (match Functional_operation.validate ~control ~world ?implementations ~contexts theory ~mappings operations with
     | Ok () -> () | Error problems -> raise (Mapping_refused problems));
    let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
    let mapping_context = Mapping_entry.context ~control ~world ~original_selection theory in
    let natural = match natural with Some found -> found | None -> Mapping_natural.find mapping_context mappings in
    let natural_presentation = match natural with
      | Ok presentation -> presentation | Error problems -> raise (Mapping_refused problems) in
    let has_views = List.exists (fun entry -> Search_control.step control; Option.is_some (Mapping_unsigned.project entry)) (Mapping.entries mappings) in
    let protected_terms = Mapping.protected_terms mappings in
    let views = ref Types.empty in
    let view ty =
      Search_control.step control;
      if not has_views then None else match Types.find_opt ty !views with
      | Some found -> found
      | None ->
          let found = match Mapping_unsigned.resolve mapping_context mappings ty with
            | Ok found -> found | Error problems -> raise (Mapping_refused problems) in
          views := Types.add ty found !views; found in
    let rec contains_view ty =
      Search_control.step control;
      has_views && (Option.is_some (view ty) || match ty with
      | Type_variable _ -> false
      | Type_application (_, arguments, _) -> List.exists contains_view arguments) in
    let declared_datatypes = Datatype.datatypes (Environment.create (Theory.environment theory)) in
    (* A quotient with no selected representation is presented by its
       representatives: a datatype whose one constructor is its projection,
       known only to be exhaustive. *)
    let representative ty = Option.is_none (Mapping.representation mappings ty) in
    let projection constant = match Source_quotient.projection theory constant with
      | Some quotient when representative quotient.ty -> Some quotient
      | _ -> None in
    (* Only a constant is registered here. *)
    let constructor constant = Option.is_some (projection constant) || match[@warning "-4"] constant with
      | Constant (identity, _) -> List.exists (fun (_, (datatype : Datatype.t)) ->
          Search_control.step control;
          List.exists (fun (constructor : Datatype.constructor) -> Search_control.step control; match constructor.constant with
            | Constant (other, _) -> symbol_equal identity other | _ -> false) datatype.constructors) declared_datatypes
      | _ -> false in
    let declared = declared_datatypes
      |> List.fold_left (fun found (_, (datatype : Datatype.t)) -> match datatype.ty with
          | Type_application (symbol, _, _) -> Symbols.add symbol datatype found
          | Type_variable _ -> found) Symbols.empty in
    let types = ref Positions.empty and datatypes = ref Types.empty and declarations = ref Symbols.empty in
    (* An instance of a datatype whose distinctness is derived from an
       index keeps the declaration's basis rather than its rules. *)
    let metadata (original : Datatype.t) (datatype : Datatype.t) : declaration =
      let constructors = List.map (fun (constructor : Datatype.constructor) ->
          Search_control.step control;
          if not (Signature.admits_term signature constructor.constant) then
            refuse Problem.IrSignature "datatype constructor belongs to another signature";
          {constant = constructor.constant; fields = List.map (Datatype.argument_type datatype.ty) constructor.arguments})
          datatype.constructors in
      let stated, distinctness = match Datatype_registry.distinctness original with
        | Derived basis -> [], Some basis
        | Stated _ -> Datatype.distinct datatype, None in
      let facts = stated @ datatype.injective @ [datatype.cases] in
      List.iter evidence facts;
      Option.iter (fun basis -> List.iter evidence (Constructor_distinctness.premises basis)) distinctness;
      {ty = datatype.ty; constructors; evidence = facts; distinctness} in
    let codata = ref Types.empty and codata_declarations = ref Symbols.empty in
    let codata_of ty = match Types.find_opt ty !codata with
      | Some instance -> Some instance
      (* Only a codata type with a declared generic is a view. *)
      | None -> match[@warning "-4"] Source_codata.find theory ty, Source_codata.declared theory ty, ty with
        | Some (instance : Source_codata.t), Some (generic : Source_codata.t), Type_application (symbol, _, _) ->
            let facts (codata : Source_codata.t) =
              List.iter (fun (observation : Source_codata.observation) ->
                  if not (Signature.admits_term signature observation.constant) then
                    refuse Problem.IrSignature "codata observation belongs to another signature") codata.observations;
              let facts = codata.coinduct :: codata.unfold_simps in
              List.iter evidence facts; facts in
            let declaration = match Symbols.find_opt symbol !codata_declarations with
              | Some declaration -> declaration
              | None ->
                  let declaration = {ty = generic.ty; observations = generic.observations; evidence = facts generic} in
                  codata_declarations := Symbols.add symbol declaration !codata_declarations; declaration in
            let instance = {ty; observations = instance.observations; evidence = facts instance; declaration} in
            codata := Types.add ty instance !codata; Some instance
        | _ -> None in
    let subtypes = ref Types.empty and subtype_declarations = ref Symbols.empty in
    let subtype_of ty = match Types.find_opt ty !subtypes with
      | Some subtype -> Some subtype
      (* Only a subtype with a declared generic is a view. *)
      | None -> match[@warning "-4"] Source_subtype.find theory ty, Source_subtype.declared theory ty, ty with
        | Some (instance : Subtype.t), Some (generic : Subtype.t), Type_application (symbol, _, _) ->
            List.iter evidence [instance.injective; instance.range; generic.injective; generic.range];
            let carrier (subtype : Subtype.t) = snd (destruct_function_type (type_of subtype.rep)) in
            let declaration = match Symbols.find_opt symbol !subtype_declarations with
              | Some declaration -> declaration
              | None ->
                  let declaration = {ty = generic.ty; carrier = carrier generic; rep = generic.rep;
                                     injective = generic.injective; range = generic.range} in
                  subtype_declarations := Symbols.add symbol declaration !subtype_declarations; declaration in
            let subtype = {ty; carrier = carrier instance; rep = instance.rep; injective = instance.injective;
                           range = instance.range; declaration} in
            subtypes := Types.add ty subtype !subtypes; Some subtype
        | _ -> None in
    let inspect_type ?(root = false) initial =
      let rec inspect = function
        | [] -> ()
        | (position, ty) :: pending when Positions.mem (ty, position) !types -> inspect pending
        | (position, ty) :: pending ->
            Search_control.step control;
            types := Positions.add (ty, position) !types;
            if type_equal ty prop_type && root && position = Spine then
              refuse Problem.Proposition "functional IR propositions require explicit executable reflection";
            let children = match ty with
              | Type_variable _ -> []
              | _ when type_equal ty prop_type -> []
              | _ when type_equal ty nat_type && Option.is_some natural_presentation -> []
              (* A measured dictionary is its natural at run time. *)
              | _ when Option.is_some (Mapping.measured_dictionary mappings ty) -> [position, nat_type]
              | Type_application (symbol, [input; result], _) when symbol_equal symbol function_symbol ->
                  if Option.is_some (view ty) then refuse Problem.MappingPosition "checked callable views are outside scalar admission";
                  if position = Spine then [Scalar, input; Spine, result] else [Nested, input; Nested, result]
              | Type_application (symbol, arguments, _) ->
                  match view ty with
                  | Some _ ->
                      if position = Nested then refuse Problem.MappingPosition
                          "opaque representations currently require scalar first-order inputs and results";
                      []
                  | None when Option.is_some (Mapping.representation mappings ty)
                      && Option.is_some (Source_quotient.find theory ty) ->
                      let quotient = Internal_error.expected "Source_quotient.find" (Source_quotient.find theory ty) in
                      (match Source_quotient.validate ~world theory quotient with
                       | Ok () -> List.map (fun ty -> Nested, ty) arguments
                       | Error problems -> raise (Mapping_refused problems))
                  | None ->
                  match Symbols.find_opt symbol declared, Source_quotient.find theory ty with
                  | None, Some quotient ->
                      (match Source_quotient.validate ~world theory quotient with
                       | Ok () -> () | Error problems -> raise (Mapping_refused problems));
                      let presented ty projection cases =
                        if not (Signature.admits_term signature projection) then
                          refuse Problem.IrSignature "quotient projection belongs to another signature";
                        evidence cases;
                        {ty; evidence = [cases]; distinctness = None;
                         constructors = [{constant = projection; fields = [fst (destruct_function_type (type_of projection))]}]} in
                      let declaration = match Symbols.find_opt symbol !declarations with
                        | Some declaration -> declaration
                        | None ->
                            let generic = quotient.declaration in
                            let declaration = presented generic.ty generic.projection generic.cases in
                            declarations := Symbols.add symbol declaration !declarations; declaration in
                      let instance = presented quotient.ty quotient.projection quotient.cases in
                      datatypes := Types.add ty {ty; constructors = instance.constructors; evidence = instance.evidence; declaration} !datatypes;
                      List.map (fun ty -> Nested, ty) (arguments @ List.concat_map (fun (constructor : constructor) -> constructor.fields) instance.constructors)
                  | None, None ->
                      (match codata_of ty, subtype_of ty with
                       (* Codata is observed, never matched: its observations' index
                          and result types stand inside it. *)
                       | Some instance, _ -> List.map (fun ty -> Nested, ty) (arguments @ List.concat_map
                           (fun (observation : Source_codata.observation) -> observation.indices @ [observation.result])
                           instance.observations)
                       | None, None -> refuse Problem.IrType ("no datatype representation for " ^ symbol.name)
                       (* A subtype is a nominal wrapper: its carrier stands where it does. *)
                       | None, Some subtype -> (position, subtype.carrier) :: List.map (fun ty -> Nested, ty) arguments)
                  | Some original, _ ->
                  let declaration = match Symbols.find_opt symbol !declarations with
                    | Some declaration -> declaration
                    | None -> let declaration = metadata original original in
                        declarations := Symbols.add symbol declaration !declarations; declaration in
                  let instance = metadata original (Datatype.instantiate (type_match original.ty ty []) original) in
                  datatypes := Types.add ty {ty; constructors = instance.constructors; evidence = instance.evidence; declaration} !datatypes;
                  List.map (fun ty -> Nested, ty) (arguments @ List.concat_map (fun (constructor : constructor) -> constructor.fields) instance.constructors) in
            inspect (List.rev_append children pending) in
      inspect [Spine, initial] in
    let nodes = ref 0 and bindings = ref 0 and globals = ref Terms.empty in
    let visit ty = Search_control.step control; incr nodes; inspect_type ty in
    let bind name variable =
      (* A binder must be a variable. *)
      match[@warning "-4"] variable with
      | Variable _ ->
          let binding = {id = !bindings; name; variable; ty = type_of variable} in
          incr bindings; inspect_type binding.ty; binding
      | _ -> refuse Problem.IrBinding "functional IR binder is not a source variable" in
    inspect_type ~root:true (type_of source);
    let parameters = List.mapi (fun index variable ->
        bind (Option.value ~default:(fst (destruct_variable variable)) (List.nth_opt names index)) variable) source_parameters in
    let scope = List.fold_left (fun scope binding ->
        if Terms.mem binding.variable scope then refuse Problem.IrBinding "functional IR parameters repeat a variable";
        Terms.add binding.variable binding scope) Terms.empty parameters in
    (* Only an application has a head to follow. *)
    let[@warning "-4"] rec specialised = function
      | Application (f, _, _) as call -> Terms.mem call interpreted || specialised f
      | call -> Terms.mem call interpreted in
    (* An application of a datatype's eliminator to one abstraction over
       each constructor's fields, then the scrutinee, is a case that keeps
       the eliminator as its source term: [observed] reads such cases in a
       corecursive field, in the value and the body of a local definition,
       such as [let y = (if t then f x else g x) in b], and in the body of a
       lambda, such as a tuple pattern's handler
       [uncurry (λa b. if t then x else y)], which the decision tree of the
       clauses does not reach. *)
    (* A case: the eliminator, the scrutinee, the operands its result is
       applied to and, for each constructor, the fields its handler takes,
       apart from the scope, its body, and how many of the handler's
       binders, its fields and then those operands, the body applies the
       rest of the handler to instead of the handler abstracting them. The
       operands are distinct variables of the scope that no handler
       mentions, which each handler takes in place of its binders after its
       fields. A handler abstracting fewer binders continues with a case on
       the next one, so that tuple patterns nest at any field and depth: a
       nested pattern's [λa. uncurry (λb c. t)] takes its last field apart,
       and [uncurry (uncurry (λa b c. t))] its first, whose case
       [uncurry (λa b c. t) p q] is applied to the second field [q], which
       [c] then is. *)
    let rec opened scope value =
      let head, arguments = strip_applications value in
      match datatype_of_eliminator declared_datatypes head with
      | None -> None
      (* An eliminator the selection maps to an operation is that operation's
         call, not a case. *)
      | Some _ when Option.is_some (Mapping.operation_entry mappings head) -> None
      | Some eliminated ->
      let count = List.length eliminated.constructors in
      if List.length arguments <= count then None else
      let handlers = List.filteri (fun index _ -> index < count) arguments
      and scrutinee = Internal_error.nth arguments count
      and operands = List.filteri (fun index _ -> index > count) arguments in
      let rec distinct = function
        | [] -> true
        | variable :: rest -> not (List.exists (term_equal variable) rest) && distinct rest in
      let absorbed operand = is_variable operand && Terms.mem operand scope
        && not (List.exists (fun handler -> term_member operand (free_variables handler)) handlers) in
      if not (List.for_all absorbed operands && distinct operands) then None else begin
        visit (type_of scrutinee);
        let name constant = fst (destruct_constant constant) in
        match Types.find_opt (type_of scrutinee) !datatypes with
        | Some datatype when List.compare_lengths datatype.constructors eliminated.constructors = 0
                             && List.for_all2 (fun (instance : constructor) (declared : Datatype.constructor) ->
              name instance.constant = name declared.constant) datatype.constructors eliminated.constructors ->
            (* The handler's fields, fresh in place of the binders it
               abstracts, and its body with the operands in place of the
               binders after them; where it abstracts no further binder, its
               rest applied to the fields and operands left, if a case. *)
            let take (constructor : constructor) handler =
              let fields = List.length constructor.fields and binders = List.length constructor.fields + List.length operands in
              let rec take index avoid taken term =
                if index = binders then Some (List.rev taken, term, 0) else
                match[@warning "-4"] term with
                | Abstraction (variable, body, _) when index < fields ->
                    let fresh = Extraction_proof.apart avoid variable.var_name variable.var_ty in
                    take (index + 1) (fresh :: avoid) (fresh :: taken) (substitute [fresh, variable] body)
                | Abstraction (variable, body, _) ->
                    let operand = Internal_error.nth operands (index - fields) in
                    if not (type_equal variable.var_ty (type_of operand)) then None
                    else take (index + 1) avoid taken (substitute [operand, variable] body)
                | _ ->
                    let rec components index avoid ty found =
                      if index >= fields then Some (List.rev found) else
                      match Syntax.as_function_type ty with
                      | Some (domain, range) ->
                          let fresh = Extraction_proof.apart avoid "component" domain in
                          components (index + 1) (fresh :: avoid) range (fresh :: found)
                      | None -> None in
                    Option.bind (components index avoid (type_of term) []) (fun components ->
                        let body = make_applications (term,
                            components @ List.filteri (fun at _ -> at >= index - fields) operands) in
                        let scope = List.fold_left (fun scope component ->
                            Terms.add component (bind "component" component) scope) scope components in
                        if Option.is_none (opened scope body) then None
                        else Some (List.rev taken @ components, body, binders - index)) in
              take 0 (List.map fst (Terms.bindings scope) @ free_variables handler) [] handler in
            let opened = List.map2 (fun constructor handler ->
                Option.map (fun taken -> constructor, taken) (take constructor handler)) datatype.constructors handlers in
            if List.exists Option.is_none opened then None
            else Some (head, scrutinee, operands, List.map (Internal_error.expected "an entry of opened") opened)
        | _ -> None
      end in
    let rec pure ?(passed = false) guards scope value =
      (* A proposition, or a function into propositions, has no
         computational content: it is never evaluated, and the target
         presents it by its unit value. *)
      if irrelevant (type_of value) then {ty = type_of value; node = Erased value} else begin
      visit (type_of value);
      if not (Signature.admits_term signature value) then refuse Problem.IrSignature "functional expression belongs to another signature";
      if not (World.leq (term_support value) bound) then refuse Problem.Grade "functional expression exceeds the selected world or has unresolved identities";
      match Functional_operation.match_call ~control ~allow_partial:true operations value with
      | Error problems -> raise (Mapping_refused problems)
      | Ok (Some call) ->
          let operation = Functional_operation.operation call in
          Option.iter (fun quotient -> Option.iter (fun helper -> globals := Terms.add helper () !globals)
              (Source_quotient_operation.helper quotient)) (Functional_operation.quotient operation);
          {ty = type_of value; node = Operation (operation,
              List.map (observed guards scope) (Functional_operation.operands call))}
      | Ok None ->
      (* A dictionary of a measured type built by instances is its natural:
         the measure's value at it, with the instance's operation
         dispatched. A closed dictionary that is not only passed to its
         measure is presented when the plan specialised that operation. A
         dictionary over dictionary variables, such as the superclass field
         of an instance over class-constrained parameters, has no other
         runtime form, since those variables are naturals: it is always
         presented, its operation called with their naturals. *)
      let dispatched natural = Option.bind dispatch (fun dispatch -> dispatch natural) in
      let open_dictionary = free_variables value <> [] in
      match if passed && not open_dictionary then None
            else Option.bind (Mapping.presented_natural mappings value) dispatched with
      | Some conversion when open_dictionary || specialised (right_side (conclusion conversion)) ->
          {ty = type_of value; node = Present {presented = value; conversion;
              computed = pure guards scope (right_side (conclusion conversion))}}
      | Some _ | None ->
      match Mapping.measured mappings value with
      | Some (measure, dictionary) ->
          let types = type_match (type_of measure.dictionary) (type_of dictionary) [] in
          {ty = type_of value; node = Measure {measure; natural = instantiate types measure.value;
              parameter = instantiate types measure.dictionary; dictionary = pure ~passed:true guards scope dictionary}}
      | None ->
      match Local_definition.recognise ~world (Theory.signature theory) value with
      | Some definition ->
          let bound = observed guards scope definition.value in
          let binding = bind (fst (destruct_variable definition.variable)) definition.variable in
          let guard = make_equation (definition.variable, definition.value) in
          {ty = type_of definition.body; node = Let {combinator = definition.combinator; binding; bound;
              within = observed (guard :: guards) (Terms.add definition.variable binding scope) definition.body;
              pattern = false}}
      | None ->
      match pattern guards scope value with
      | Some lowered -> lowered
      | None ->
      (* A selected view of a comprehension takes precedence over its
         subtype presentation. *)
      match Source_subtype.represent theory value with
      | Some (_, element) when Option.is_none (view (type_of element)) ->
          let subtype = Internal_error.expected "subtype_of" (subtype_of (type_of element)) in
          {ty = type_of value; node = Represent (subtype, pure guards scope element)}
      | _ ->
      match if Option.is_some (view (type_of value)) then None
            else Source_subtype.restrict ~control ~world ?dispatch theory value with
      | Some restriction ->
          (match Source_subtype.validate ~world theory ~guards ~element:value ~value:restriction.value
                   ~characterisation:restriction.characterisation ~membership:restriction.membership with
           | Ok () -> () | Error problems -> raise (Mapping_refused problems));
          let subtype = Internal_error.expected "subtype_of" (subtype_of (type_of value)) in
          {ty = type_of value; node = Restrict {subtype; value = pure guards scope restriction.value;
              element = value; characterisation = restriction.characterisation; membership = restriction.membership}}
      | None ->
      match Source_codata.observe theory value with
      | Some (_, observation, observed, indices) ->
          {ty = type_of value; node = Observe {observation; observed = pure guards scope observed;
              indices = List.map (pure guards scope) indices}}
      | None ->
      let mapped = contains_view (type_of value) in
      if mapped && List.exists (term_equal value) protected_terms then
        refuse Problem.MappingExpression "opaque source view operations require a separately admitted implementation";
      let node = match value with
        | Variable _ -> (match Terms.find_opt value scope with
            | Some binding -> Local binding
            | None -> refuse Problem.IrScope ("unbound functional variable " ^ fst (destruct_variable value)))
        | Constant _ ->
            if mapped && (constructor value || Option.is_some (Mapping.operation_entry mappings value) ||
                Option.is_none (Syntax.as_function_type (type_of value))) then
              refuse Problem.MappingExpression "opaque source values, constructors and mapped operations are not scalar aliases";
            globals := Terms.add value () !globals; Global value
        (* A call at a closed dictionary prefix is its own specialised
           symbol only when the plan selected it so; a prefix the plan could
           not specialise stays the ordinary call of the generic helper. *)
        | Application _ when Terms.mem value interpreted ->
            globals := Terms.add value () !globals; Global value
        | Application (f, x, _) -> Apply (observed guards scope f, observed guards scope x)
        | Abstraction (variable, body, _) ->
            if mapped then refuse Problem.MappingPosition "opaque representations do not yet support callback or local-lambda boundaries";
            let binding = bind variable.var_name (var_term variable) in
            Lambda (binding, observed guards (Terms.add (var_term variable) binding scope) body) in
      {ty = type_of value; node}
      end
    and observed guards scope value =
      match opened scope value with
      | None -> pure guards scope value
      | Some (head, scrutinee, absorbed, cases) ->
          visit (type_of value);
          let matched = pure guards scope scrutinee in
          let operands = List.map (pure guards scope) absorbed in
          let branches = List.map (fun ((constructor : constructor), (variables, body, applied)) ->
              let fields = List.map (fun variable -> bind (fst (destruct_variable variable)) variable) variables in
              let scope = List.fold_left (fun scope binding -> Terms.add binding.variable binding scope) scope fields in
              let guard = make_equation (scrutinee, make_applications (constructor.constant, variables)) in
              {constructor = constructor.constant; fields; body = observed (guard :: guards) scope body; applied}) cases in
          {ty = type_of value; node = Match {scrutinee = matched; test = false; branches; eliminator = Some head; view = None;
              operands}}
    (* A tuple pattern [let (a, b) = v in t] is [c v (uncurry (λa b. t))]:
       the local definition [c v (λx. k x)] of a fresh value [x], when [c] is
       a local definition's combinator, with the case [k x] on it as its
       body, when [k] is a datatype's eliminator awaiting its scrutinee. *)
    and pattern guards scope value =
      match[@warning "-4"] value with
      | Application (Application (combinator, bound, _), continuation, _)
        when (match Syntax.as_function_type (type_of continuation) with
            | Some (domain, _) -> type_equal domain (type_of bound)
            | None -> false) ->
          let avoid = List.map fst (Terms.bindings scope) @ free_variables value in
          let variable = Extraction_proof.apart avoid "value" (type_of bound) in
          let case = make_application (continuation, variable) in
          if Option.is_none (opened scope case) then None else
          Option.map (fun (definition : Local_definition.t) ->
              let binding = bind (fst (destruct_variable definition.variable)) definition.variable in
              let guard = make_equation (definition.variable, definition.value) in
              {ty = type_of value; node = Let {combinator = definition.combinator; binding;
                  bound = observed guards scope definition.value;
                  within = observed (guard :: guards) (Terms.add definition.variable binding scope) definition.body;
                  pattern = true}})
            (Local_definition.recognise ~world (Theory.signature theory)
               (make_applications (combinator, [bound; make_abstraction (variable, case)])))
      | _ -> None in
    (* [guards] are the branch equations [scrutinee = constructor fields] in
       scope, the only hypotheses a restriction's evidence may use. *)
    let rec tree guards scope (expression : Functional_lower.expression) =
      match expression.node with
      | Value leaf -> observed guards scope leaf.value
      | Match matching ->
          (* A presented natural is matched by testing it against the
             literal zero and taking the predecessor of a nonzero one, so the
             catalogue must bind the equality, the subtraction and the
             numeral one that the predecessor is built from. *)
          if type_equal (type_of matching.scrutinee) nat_type && Option.is_some natural_presentation then begin
            let catalogue = Functional_operation.naturals operations in
            let equal = List.exists (fun operation -> Natural_operation.kind operation = Equal)
                (Natural_operation.operations catalogue) in
            (* A match on a natural needs the bound equality. *)
            match[@warning "-4"] Natural_operation.predecessor catalogue with
            | Ok _ when equal -> ()
            | _ -> refuse Problem.IrNaturalMatch
                "a match on a presented natural needs its bound equality, subtraction and numeral one"
          end;
          (* An opaque value has no constructors to match on; a match on
             another type may still choose between viewed results. *)
          if contains_view (type_of matching.scrutinee) then
            refuse Problem.MappingExpression "opaque representations do not yet support source matches";
          let ty = fst (destruct_function_type (type_of expression.evaluation_relation)) in
          visit ty;
          (* A match on the view constructors of a codata type, such as a
             lazy list's [Done] and [More], is a match of the value's view
             observation on its layer's constructors. *)
          let view = match matching.branches with
            | branch :: _ when is_constant branch.constructor ->
                Codata_view.of_constructor (Theory.syntax theory).views
                  (Ident.of_string (fst (destruct_constant branch.constructor)))
            | _ -> None in
          let scrutinee, presented = match view with
            | None -> pure guards scope matching.scrutinee, (fun constructor -> constructor)
            | Some view ->
                let instance = type_match view.ty (type_of matching.scrutinee) [] in
                let layers = List.map2 (fun constructor equation ->
                    let _, body = strip_forall (conclusion equation) in
                    fst (destruct_constant constructor), instantiate instance (fst (strip_applications (right_side body))))
                    view.constructors view.view_constructors in
                pure guards scope (make_application (instantiate instance view.observation, matching.scrutinee)),
                (fun constructor -> match List.assoc_opt (fst (destruct_constant constructor)) layers with
                   | Some layer -> layer
                   | None -> refuse Problem.IrCase "a view match mixes constructors of different types") in
          let branches = List.map (fun (branch : Functional_lower.branch) ->
              let fields = List.map2 bind branch.names branch.fields in
              let scope = List.fold_left (fun scope binding -> Terms.add binding.variable binding scope) scope fields in
              let guard = make_equation (matching.scrutinee, make_applications (branch.constructor, branch.fields)) in
              {constructor = presented branch.constructor; fields; body = tree (guard :: guards) scope branch.body;
               applied = 0})
              matching.branches in
          let view = Option.map (fun _ ->
              List.map (fun (branch : Functional_lower.branch) -> branch.constructor) matching.branches) view in
          {ty; node = Match {scrutinee; test = matching.test; branches; eliminator = None; view; operands = []}} in
    let source_application = make_applications (source, source_parameters) in
    let body = match input with
      | Recovered recovered -> tree [] scope recovered.body
      | Corecursive construction ->
          visit construction.codata.ty;
          let fields = List.map (fun (field : Source_corecursion.field) ->
              let indices = List.map (fun variable -> bind (fst (destruct_variable variable)) variable) field.indices in
              let scope = List.fold_left (fun scope binding -> Terms.add binding.variable binding scope) scope indices in
              {selector = field.observation; arguments = indices; result = observed [] scope field.body}) construction.fields in
          {ty = construction.codata.ty; node = Construct fields} in
    if contains_view body.ty &&
       Option.is_some (Syntax.as_function_type body.ty) then
      refuse Problem.MappingPosition "opaque scalar aliases must expose all source arguments, not return a callable";
    if not (type_equal body.ty (type_of source_application)) then refuse Problem.IrType "functional IR has a different source result type";
    (* Only a construction carries its own equation. *)
    let[@warning "-4"] expected = match body.node with
      | Construct fields ->
          (* The observation equations of the construction, rebuilt from the IR. *)
          make_iterated_forall (source_parameters, make_conjunctions (List.map (fun field ->
              let indices = List.map (fun binding -> binding.variable) field.arguments in
              make_iterated_forall (indices, make_equation (
                  make_applications (field.selector.constant, source_application :: indices),
                  term control field.result))) fields))
      | _ ->
          let evaluation = relation control body in
          let source_result = Extraction_proof.apart source_parameters "result" body.ty in
          make_iterated_forall (source_parameters @ [source_result],
            make_equation (make_application (evaluation, source_result), make_equation (source_result, source_application))) in
    if not (alpha_equal expected (conclusion correspondence)) then
      refuse Problem.IrCorrespondence "reified functional evaluation does not match the supplied source theorem";
    Ok {source; parameters; body; globals = List.map fst (Terms.bindings !globals);
        datatypes = List.map snd (Types.bindings !datatypes); codata = List.map snd (Types.bindings !codata);
        subtypes = List.map snd (Types.bindings !subtypes);
        correspondence; nodes = !nodes; operations}
  with Refused problem -> Error [problem] | Mapping_refused problems -> Error problems

let lower ?control ?world ?dispatch ?mappings ?operations ?implementations ?contexts ?interpreted ?natural theory recovered =
  reify ?control ?world ?dispatch ?mappings ?operations ?implementations ?contexts ?interpreted ?natural theory (Recovered recovered)

let lower_corecursive ?control ?world ?dispatch ?mappings ?operations ?implementations ?contexts ?interpreted ?natural theory construction =
  reify ?control ?world ?dispatch ?mappings ?operations ?implementations ?contexts ?interpreted ?natural theory (Corecursive construction)
