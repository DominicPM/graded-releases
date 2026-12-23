[@@@warning "+4"]

open Graded
open Kernel
type state = Recovering | Reifying | Source_certified | Checking_recursion
  | Recursion_certified | Recursion_refused | Failed | Blocked
type event = {constant : term; state : state; recovery : Functional_lower.event option;
              requested_world : World.t; correspondence_world : World.t option; problems : Problem.t list}
type admission = Admitted | Rejected | Dependency_failed
type symbol = {constant : term; admission : admission; equations : thm list;
               implementation : (string * Equation_bundle.origin) option;
               normalisation : Source_normalisation.receipt option;
               specialisation : Source_specialisation.receipt option;
               documentation : Documentation.t option; context : Theory.t option;
               constructor : bool; shared : bool; problems : Problem.t list}
type request = {roots : term list; symbols : symbol list; problems : Problem.t list; contexts : Theory.t list;
                mappings : Mapping.t; operations : Functional_operation.selection; implementations : Equation_bundle.selection option}
let symbol ?implementation ?normalisation ?specialisation ?documentation ?context ?(shared = false) ~admission ~constructor ~equations ~problems constant =
  let head, fixed = Syntax.strip_applications constant in
  if not (Syntax.is_constant head && List.for_all (fun argument -> Kernel.free_variables argument = []) fixed) then
    invalid_arg "a functional implementation must name an actual constant, or one at a closed dictionary prefix";
  {constant; admission; equations; implementation; normalisation; specialisation; documentation; context; constructor; shared; problems}
let request_with_contexts ~contexts ~roots ~symbols ~problems =
  {roots; symbols; problems; contexts; mappings = Mapping.empty; operations = Functional_operation.empty (); implementations = None}
let request ~roots ~symbols ~problems = request_with_contexts ~contexts:[] ~roots ~symbols ~problems
let with_original_selection ~implementations (request : request) =
  {request with implementations = Some implementations}
let with_mappings mappings (request : request) = {request with mappings}
let with_operations operations (request : request) = {request with operations}
type definition = {symbol : symbol; code : Functional_ir.t; recursion : Functional_recursion.t option;
                   corecursion : Functional_recursion.guarded option}
type item = {symbol : symbol; state : state; definition : definition option;
             case_events : Functional_lower.case_event list; problems : Problem.t list}
type t = {roots : term list; items : item list; constructors : term list; datatypes : Functional_ir.datatype list;
          codata : Functional_ir.codata list;
          order : definition list; requires_recursion : term list; recursion_problems : (term * Problem.t list) list;
          problems : Problem.t list; theory : Theory.t; contexts : Theory.t list; world : World.t;
          mappings : Mapping.t; operations : Functional_operation.selection; implementations : Equation_bundle.selection option;
          placements : term list list}
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Symbols = Map.Make (struct type t = constant Kernel.symbol let compare = symbol_compare end)
type memo = {recoveries : (Functional_lower.case_event list * (Functional_ir.t, Problem.t list) result) Terms.t ref;
             receipts : (Functional_recursion.t, Problem.t list) result Terms.t ref}
let memo () = {recoveries = ref Terms.empty; receipts = ref Terms.empty}
let state_name = function Recovering -> "recovering" | Reifying -> "reifying"
  | Source_certified -> "source-certified" | Checking_recursion -> "checking-recursion"
  | Recursion_certified -> "recursion-certified" | Recursion_refused -> "recursion-refused"
  | Failed -> "failed" | Blocked -> "blocked"
let event_json (event : event) =
  let module J = Graded_wire.Json in
  let recovery = match event.recovery with
    | None -> J.Null
    | Some event ->
        let stage, details = match event with
          | Functional_lower.Compiling_patterns -> "compiling-patterns", []
          | Recovering -> "recovering", []
          | Proving_leaf {leaf; clause} -> "proving-leaf", ["sourceClause", J.integer (clause + 1); "decisionLeaf", J.integer (leaf + 1)]
          | Certified -> "cases-certified", []
          | Case_recovery case -> "case-recovery", ["case", Functional_lower.case_event_json case] in
        J.Object (("stage", J.String stage) :: details) in
  J.Object ["kind", J.String "functional"; "symbol", Symbol_reference.json event.constant; "recovery", recovery;
    "requestedWorld", J.String (World_name.name event.requested_world);
    "correspondenceWorld", Option.fold ~none:J.Null ~some:(fun world -> J.String (World_name.name world)) event.correspondence_world;
    "state", J.String (state_name event.state); "problems", J.Array (List.map Problem.json event.problems)]
(* The functions of a definition's call cycle, when it has several. *)
let call_group (definition : definition) = match definition.recursion with
  | Some receipt when List.compare_length_with (Functional_recursion.group receipt) 1 > 0 ->
      Functional_recursion.group receipt
  | _ -> []

(* Only a lambda adds a parameter. *)
let[@warning "-4"] rec leading_lambdas (body : Functional_ir.expression) = match body.node with
  | Lambda (_, body) -> 1 + leading_lambdas body
  | _ -> 0

let with_placements placements program = {program with placements}

(* A call of a declaration at a type instance runs the declaration's own
   generic definition when the program holds one: native code is
   parametric in its type parameters, and the instance's equations are the
   generic ones instantiated. The instance keeps its own recovered and
   checked definition; only which native item runs it changes. A call cycle
   keeps its members, since OCaml's recursive definitions are monomorphic,
   as does a root, a mapped operation, a definition whose parameters and
   leading lambdas differ from the generic one's, one at an instance of
   codata under an external observation contract, which the generic native
   type does not present, or one a target places apart from its generic
   definition, whose requested name and parameters the generic item does
   not carry. *)
let shared_map ?control program =
  let control = Search_control.resolve control in
  let signature = Theory.signature program.theory in
  let definitions = List.fold_left (fun found (definition : definition) ->
      Terms.add definition.code.source definition found) Terms.empty program.order in
  let shape (definition : definition) = List.length definition.code.parameters, leading_lambdas definition.code.body in
  let external_codata (definition : definition) = List.exists (fun (instance : Functional_ir.codata) ->
      Option.is_some (Option.bind (Mapping.representation_entry program.mappings instance.ty) Codata_external.project))
      definition.code.codata in
  (* Only a constant can have a generic counterpart. *)
  let[@warning "-4"] generic constant = match constant with
    | Constant _ when not (List.exists (term_equal constant) program.roots)
          && Option.is_none (Mapping.operation program.mappings constant) ->
        let name, _ = Syntax.destruct_constant constant in
        (match make_constant signature (name, []) with
         | exception Refusal.Refused _ -> None
         | declared when term_equal declared constant -> None
         | declared when List.exists (fun placed -> List.exists (term_equal constant) placed
               && not (List.exists (term_equal declared) placed)) program.placements -> None
         | declared -> match Terms.find_opt constant definitions, Terms.find_opt declared definitions with
           | Some instance, Some shared when call_group instance = [] && call_group shared = []
               && shape instance = shape shared && not (external_codata instance)
               && Option.is_none (Mapping.operation program.mappings declared) ->
               Some declared
           | _ -> None)
    | _ -> None in
  let candidates = List.fold_left (fun found (definition : definition) ->
      List.fold_left (fun found constant ->
          Search_control.step control;
          if Terms.mem constant found then found else
          match generic constant with Some shared -> Terms.add constant shared found | None -> found)
        found definition.code.globals) Terms.empty program.order in
  (* A call from the generic definition itself would recurse polymorphically. *)
  List.fold_left (fun found (definition : definition) ->
      List.fold_left (fun found constant -> match Terms.find_opt constant found with
          | Some shared when term_equal shared definition.code.source -> Terms.remove constant found
          | _ -> found) found definition.code.globals) candidates program.order

let shared_instances ?control program = Terms.bindings (shared_map ?control program)

let runtime_order ?control program =
  let control = Search_control.resolve control in
  let definitions = List.fold_left (fun found (definition : definition) ->
      Terms.add definition.code.source definition found) Terms.empty program.order in
  let shared = shared_map ~control program in
  let rec globals found (expression : Functional_ir.expression) =
    Search_control.step control;
    (* Only a global reference names a constant. *)
    let[@warning "-4"] found = match expression.node with
      | Functional_ir.Global term -> Terms.add (Option.value ~default:term (Terms.find_opt term shared)) () found
      | _ -> found in
    List.fold_left globals found (Functional_ir.children expression) in
  let rec visit reached = function
    | [] -> reached
    | constant :: rest when Terms.mem constant reached -> visit reached rest
    | constant :: rest ->
        Search_control.step control;
        let reached = Terms.add constant () reached in
        match Terms.find_opt constant definitions with
        | None -> visit reached rest
        | Some definition ->
            let dependencies = Terms.bindings (globals Terms.empty definition.code.body) |> List.map fst in
            visit reached (dependencies @ rest) in
  let reachable = visit Terms.empty program.roots in
  let runtime = List.filter (fun (definition : definition) -> Terms.mem definition.code.source reachable) program.order in
  if Terms.is_empty shared then runtime else
  (* A generic definition now runs before every caller of its shared
     instances: each definition, or call cycle, follows what it calls. *)
  let placed = ref Terms.empty and ordered = ref [] in
  let rec place (definition : definition) =
    if not (Terms.mem definition.code.source !placed) then begin
      Search_control.step control;
      let group = call_group definition in
      let members = if group = [] then [definition] else
          List.filter (fun (member : definition) -> List.exists (term_equal member.code.source) group) runtime in
      List.iter (fun (member : definition) -> placed := Terms.add member.code.source () !placed) members;
      List.iter (fun (member : definition) ->
          Terms.iter (fun dependency () -> Option.iter (fun (callee : definition) ->
              if Terms.mem callee.code.source reachable then place callee) (Terms.find_opt dependency definitions))
            (globals Terms.empty member.code.body)) members;
      ordered := List.rev_append members !ordered
    end in
  List.iter place runtime;
  List.rev !ordered

let runtime_operations ?control program =
  let control = Search_control.resolve control in
  let rec operations found (expression : Functional_ir.expression) =
    Search_control.step control;
    (* Only an operation has a source constant. *)
    let[@warning "-4"] found = match expression.node with
      | Functional_ir.Operation (operation, _) -> Terms.add (Functional_operation.source operation) () found
      | _ -> found in
    List.fold_left operations found (Functional_ir.children expression) in
  List.fold_left (fun found (definition : definition) ->
      operations (Terms.add definition.code.source () found) definition.code.body)
    Terms.empty (runtime_order ~control program)
  |> Terms.bindings |> List.map fst

let successful program = List.is_empty program.problems && List.for_all (fun item -> item.state = Source_certified) program.items
let acyclic program = successful program && List.is_empty program.requires_recursion
  && List.for_all (fun definition -> Option.is_none definition.recursion) program.order

let validate_normalisation catalog (symbol : symbol) =
  match symbol.normalisation with
  | None -> Ok ()
  | Some receipt ->
      if symbol.constructor then
        Error [Problem.make Problem.NormalisationBinding
            "a source normalisation receipt cannot replace a datatype constructor"]
      else Source_normalisation.validate_selection (Lazy.force catalog) ~constant:symbol.constant
          ~equations:symbol.equations ~implementation:symbol.implementation receipt

let validate_specialisation catalog (symbol : symbol) =
  match symbol.specialisation with
  | None when not (Syntax.is_constant symbol.constant) ->
      Error [Problem.make Problem.SpecialisationBinding
          "a specialised source requires its original specialisation receipt"]
  | None -> Ok ()
  | Some receipt ->
      Result.bind (Source_specialisation.validate (Lazy.force catalog) receipt) (fun () ->
        let original = match symbol.normalisation with
          | None -> Some symbol.equations
          | Some normalisation -> Option.map (fun (entry : Equation_bundle.entry) -> entry.equations)
              (Source_normalisation.original normalisation) in
        if term_equal symbol.constant (Source_specialisation.call receipt) &&
           Option.fold ~none:false ~some:(fun equations ->
               List.equal (fun first last -> Syntax.compare_thm first last = 0)
                 equations (Source_specialisation.entry receipt).equations) original then Ok ()
        else Error [Problem.make Problem.SpecialisationBinding
            "the specialised view does not bind the retained source and equations"])

let original_selection ?control ?(world = World.intuitionistic) theory (plan : request) =
  match plan.implementations with
  | None -> None
  | Some implementations ->
      let control = Search_control.resolve control in
      let contexts = plan.contexts @ List.filter_map (fun (symbol : symbol) -> symbol.context) plan.symbols in
      let resolver = Source_selection.create ~control ~world ~implementations ~contexts theory in
      let normalisation = lazy (Source_normalisation.create ~control ~world ~contexts theory) in
      let symbols = List.fold_left (fun symbols (symbol : symbol) ->
          Search_control.step control;
          Terms.add symbol.constant (symbol :: Option.value ~default:[] (Terms.find_opt symbol.constant symbols)) symbols)
          Terms.empty plan.symbols in
      let same_origin (first : Equation_bundle.origin) (last : Equation_bundle.origin) =
        first.label = last.label && Option.equal (fun first last -> Source.compare_range first last = 0) first.source last.source in
      let same_choice = Option.equal (fun (first, origin) (last, other) -> first = last && same_origin origin other) in
      Some (fun constant -> Search_control.observe control @@ fun () ->
        Search_control.step control;
        let refuse ?primary message = Error [Problem.make ?primary Problem.FunctionalOriginalSelection
            (message ^ ": " ^ Graded_wire.Json.encode (Symbol_reference.json constant))] in
        match Terms.find_opt constant symbols with
        | Some [symbol] when symbol.admission = Admitted && not symbol.constructor ->
            Result.bind (validate_normalisation normalisation symbol) (fun () ->
              let equations = match symbol.normalisation with
                | None -> Some symbol.equations
                | Some receipt -> Option.map (fun (entry : Equation_bundle.entry) -> entry.equations)
                    (Source_normalisation.original receipt) in
              match equations with
              | None -> refuse "derived-only source evidence cannot supply an original case implementation"
              | Some equations -> Result.bind (Source_selection.resolve resolver constant) (fun selected ->
                  if not (List.equal (fun first last -> Syntax.compare_thm first last = 0) equations selected.equations
                      && same_choice symbol.implementation selected.implementation
                      && Option.equal (==) symbol.context selected.context) then
                    refuse ?primary:selected.origin.source "original source choice differs from the admitted implementation selection"
                  else Ok selected))
        | _ -> refuse "original source queries require one admitted actual nonconstructor symbol")

let selected_mapping_context ~control ~world ~contexts ~implementations theory =
  let original_selection = Option.map (fun implementations ->
      Source_selection.create ~control ~world ~implementations ~contexts theory) implementations in
  Mapping_entry.context ~control ~world ?original_selection theory

let mapping_context ?control (program : t) =
  selected_mapping_context ~control:(Search_control.resolve control) ~world:program.world
    ~contexts:program.contexts ~implementations:program.implementations program.theory

let validate_mappings ~control ~world ~contexts ~implementations theory mappings =
  match Mapping.validate (selected_mapping_context ~control ~world ~contexts ~implementations theory) mappings with
  | Ok () -> [] | Error problems -> problems

(* The name of a selected symbol's constant and where its declaration was
   written, as the theory that declared it records it. *)
let declaration theory (symbol : symbol) =
  (* Only a constant has a declaration. *)
  match[@warning "-4"] fst (Syntax.strip_applications symbol.constant) with
  | Constant (identity, _) ->
      let declared = Option.value ~default:theory symbol.context in
      Some (identity.name, List.nth_opt (Theory.declaration_origins declared (Ident.of_string identity.name)) 0)
  | _ -> None

(* A refusal of a selected definition, placed at its declaration and naming
   it, unless the refusal has a place of its own. *)
let at_declaration theory symbol problems =
  match declaration theory symbol with
  | Some (name, Some origin) -> List.map (fun (problem : Problem.t) ->
      if Option.is_some problem.primary then problem
      else {problem with primary = Some origin; related = (origin, "in the selected definition " ^ name) :: problem.related})
      problems
  | Some (_, None) | None -> problems

let validate_execution ?control program =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  if not (successful program) then
    Error [Problem.make Problem.FunctionalSource "functional program has failed source items"]
  else if not (List.is_empty program.requires_recursion) then
    let related = List.filter_map (fun constant ->
        Option.bind (List.find_opt (fun (item : item) -> term_equal item.symbol.constant constant) program.items) (fun (item : item) ->
            match declaration program.theory item.symbol with
            | Some (name, Some origin) -> Some (origin, "requires operational recursion evidence: " ^ name)
            | Some (_, None) | None -> None)) program.requires_recursion in
    Error (Problem.make ~related Problem.FunctionalRecursion
             "selected recursive definitions and their callers require operational recursion evidence"
           :: List.concat_map snd program.recursion_problems)
  else
    let seen = ref Terms.empty and problems = ref
        (match Mapping.validate (mapping_context ~control program) program.mappings with
         | Ok () -> [] | Error problems -> problems) in
    (match Functional_operation.validate ~control ~world:program.world ?implementations:program.implementations
        ~contexts:program.contexts program.theory ~mappings:program.mappings program.operations with
     | Ok () -> () | Error failed -> problems := List.rev_append failed !problems);
    let normalisation = lazy (Source_normalisation.create ~control ~world:program.world ~contexts:program.contexts program.theory) in
    let specialisation = lazy (Source_specialisation.create ~control ~world:program.world
        ?implementations:program.implementations ~contexts:program.contexts program.theory) in
    let constructors = List.fold_left (fun found constant -> Terms.add constant () found) Terms.empty program.constructors in
    let helpers = Functional_recursion.index_helpers ~control (List.map (fun (definition : definition) ->
        {Functional_recursion.code = definition.code; equations = definition.symbol.equations}) program.order) in
    List.iter (fun (definition : definition) ->
        Search_control.step control;
        (match validate_normalisation normalisation definition.symbol with
         | Ok () -> () | Error failed -> problems := List.rev_append failed !problems);
        (match validate_specialisation specialisation definition.symbol with
         | Ok () -> () | Error failed -> problems := List.rev_append failed !problems);
        (match Functional_ir.validate_subtypes ~control ~world:program.world program.theory definition.code with
         | Ok () -> () | Error failed -> problems := List.rev_append failed !problems);
        if not (Functional_operation.same_selection program.operations definition.code.operations) then
          problems := Problem.make Problem.FunctionalOperationSelection
              "Functional IR does not retain the program's exact source-operation selection" :: !problems;
        let constant = definition.code.source in
        let self = List.exists (term_equal constant) definition.code.globals in
        let group = Option.fold ~none:[] ~some:Functional_recursion.group definition.recursion in
        (match self, definition.recursion with
         | true, None when Option.is_some definition.corecursion ->
             (match Functional_recursion.validate_guarded ~control definition.code (Internal_error.expected "definition.corecursion" definition.corecursion) with
              | Ok () -> () | Error failed -> problems := List.rev_append failed !problems)
         | _, Some _ when List.compare_length_with group 1 > 0 ->
             (* A cycle is rechecked once, at its first function. *)
             if term_equal constant (Internal_error.head group) then begin
               let members = List.filter_map (fun source -> List.find_opt (fun (other : definition) ->
                   term_equal other.code.source source) program.order) group in
               if List.compare_lengths members group <> 0 then
                 problems := Problem.make Problem.RecursionBinding
                     "a call cycle's functions are not all in the admitted order" :: !problems
               else
                 let receipts = List.filter_map (fun (member : definition) -> member.recursion) members in
                 match Functional_recursion.validate_group ~control ~world:program.world program.theory
                         (List.map (fun (member : definition) -> {Functional_recursion.code = member.code;
                             equations = member.symbol.equations; context = member.symbol.context}) members) receipts with
                 | Ok () -> ()
                 | Error failed -> problems := List.rev_append failed !problems
             end
         | true, Some receipt ->
             (match Functional_recursion.validate ~control ~world:program.world ~contexts:program.contexts ?context:definition.symbol.context
                      ~helpers ~equations:definition.symbol.equations program.theory definition.code receipt with
              | Ok _ -> () | Error failed -> problems := List.rev_append failed !problems)
         | false, None -> ()
         | _ -> problems := Problem.make Problem.RecursionBinding
             "actual self-call membership does not match the selected execution receipt" :: !problems);
        let rec quotient_helpers = function
          | [] -> ()
          | (expression : Functional_ir.expression) :: pending ->
              Search_control.step control;
              (* Only an operation can carry a quotient. *)
              (match[@warning "-4"] expression.node with
               | Operation (operation, _) ->
                   Option.iter (fun quotient -> match Source_quotient_operation.helper quotient with
                       | Some helper when Terms.mem helper constructors || Terms.mem helper !seen -> ()
                       | None when Source_quotient_operation.is_projection quotient -> ()
                       | _ -> problems := Problem.make Problem.QuotientOperationExecution
                           "a quotient operation's exact representative helper has no earlier operational account" :: !problems)
                     (Functional_operation.quotient operation)
               | _ -> ());
              quotient_helpers (Functional_ir.children expression @ pending) in
        quotient_helpers [definition.code.body];
        List.iter (fun dependency ->
            Search_control.step control;
            if not (term_equal dependency constant || List.exists (term_equal dependency) group
                    || Terms.mem dependency constructors || Terms.mem dependency !seen) then
              problems := Problem.make Problem.FunctionalRecursion
                  "an actual selected dependency has no earlier operational account" :: !problems) definition.code.globals;
        seen := Terms.add constant () !seen) program.order;
    if List.is_empty !problems then Ok () else Error (List.rev !problems)

(* A memo supplied by the caller is consulted by declaration, so that each
   is recovered and its recursion certified once however often the caller
   builds a program containing it. *)
(* What the code registry records for a symbol; only a constant can have an
   entry. *)
let[@warning "-4"] registered_code theory (symbol : symbol) = match symbol.constant with
  | Constant (identity, _) -> Code_registry.find (Theory.environment theory).code identity
  | _ -> None

let remember memo table constant compute = match memo with
  | None -> compute ()
  | Some memo -> let table = table memo in match Terms.find_opt constant !table with
    | Some result -> result
    | None -> let result = compute () in table := Terms.add constant result !table; result

(* The call cycles of several functions among [nodes], each in the order
   of [nodes], by Tarjan's algorithm. *)
let cycles ~control nodes successors =
  let index = ref Terms.empty and low = ref Terms.empty and stack = ref [] and on_stack = ref Terms.empty in
  let counter = ref 0 and found = ref [] in
  let rec connect node =
    Search_control.step control;
    index := Terms.add node !counter !index; low := Terms.add node !counter !low; incr counter;
    stack := node :: !stack; on_stack := Terms.add node () !on_stack;
    List.iter (fun next ->
        if not (Terms.mem next !index) then begin
          connect next;
          low := Terms.add node (min (Terms.find node !low) (Terms.find next !low)) !low
        end else if Terms.mem next !on_stack then
          low := Terms.add node (min (Terms.find node !low) (Terms.find next !index)) !low) (successors node);
    if Terms.find node !low = Terms.find node !index then begin
      let rec pop component = match !stack with
        | top :: rest ->
            stack := rest; on_stack := Terms.remove top !on_stack;
            if term_equal top node then top :: component else pop (top :: component)
        | [] -> component in
      let component = pop [] in
      if List.compare_length_with component 1 > 0 then
        found := List.filter (fun node -> List.exists (term_equal node) component) nodes :: !found
    end in
  List.iter (fun node -> if not (Terms.mem node !index) then connect node) nodes;
  List.rev !found

(* A value made by the first domain to ask for it, under a lock, and shared
   by every domain thereafter; a failure to make it is raised to the domain
   that asked, and the next to ask tries again. *)
let once make =
  let lock = Mutex.create () and made = ref None in
  fun () -> Mutex.protect lock (fun () -> match !made with
      | Some value -> value
      | None -> let value = make () in made := Some value; value)

(* The catalogues recovery consults, each made once for every domain under
   the request's own control, and read-only once made. *)
type catalogues = {
  normalising : unit -> Source_normalisation.t;
  specialising : unit -> Source_specialisation.t;
  natural_presentation : unit -> (Mapping_natural.view option, Problem.t list) result;
}

let catalogues ~control ~world ~contexts theory (plan : request) =
  {normalising = once (fun () -> Source_normalisation.create ~control ~world ~contexts theory);
   specialising = once (fun () -> Source_specialisation.create ~control ~world
       ?implementations:plan.implementations ~contexts theory);
   (* The natural presentation is validated once for every function the
      program reifies, rather than once for each of them. *)
   natural_presentation = once (fun () ->
       Mapping_natural.find (Mapping_entry.context ~control ~world theory) plan.mappings)}

(* What recovering one definition consults besides its symbol, as one domain
   sees it: its own view of the request, [local], under which it recovers;
   the original-selection resolver, made for each domain since it holds a
   lazy value of its own; and the shared catalogues. *)
type workspace = {
  local : Search_control.t;
  selection : (term -> (Source_selection.receipt, Problem.t list) result) option;
  normaliser : Source_normalisation.t Lazy.t;
  specialiser : Source_specialisation.t Lazy.t;
  natural_view : (Mapping_natural.view option, Problem.t list) result Lazy.t;
}

let workspace ~shared:control ~local ~world catalogues theory (plan : request) =
  {local; selection = original_selection ~control ~world theory plan;
   normaliser = lazy (catalogues.normalising ()); specialiser = lazy (catalogues.specialising ());
   natural_view = lazy (catalogues.natural_presentation ())}

(* [work] of each task that [roots] reach, once each, on the calling domain
   and up to [jobs - 1] helpers, in no particular order: [work] gives a
   task's result and the tasks it reaches. The results are by task, and
   they and the tasks reached do not depend on [jobs]. Each domain makes its
   own [state] for its control's view. The caller waits for every task to
   finish before it returns, since a helper's view is cancelled once the
   caller's own work is done. A failure is raised once all have finished,
   from the least task that failed. *)
let reach_in_parallel ~jobs ~control ~state work roots =
  let lock = Mutex.create () and changed = Condition.create () in
  let queue = Queue.create () and seen = ref Terms.empty and results = ref Terms.empty and running = ref 0 in
  let offer tasks = List.iter (fun task -> if not (Terms.mem task !seen) then begin
      seen := Terms.add task () !seen; Queue.add task queue end) tasks in
  offer roots;
  let run local =
    let state = lazy (state local) in
    let rec take () =
      (* Nothing is left once no task waits and none running may reach more. *)
      let task = Mutex.protect lock (fun () ->
          while Queue.is_empty queue && !running > 0 do Condition.wait changed lock done;
          if Queue.is_empty queue then None else (incr running; Some (Queue.take queue))) in
      match task with
      | None -> ()
      | Some task ->
          let result, reached = match work (Lazy.force state) task with
            | value, reached -> Ok value, reached
            | exception error -> Error (error, Printexc.get_raw_backtrace ()), [] in
          Mutex.protect lock (fun () ->
              results := Terms.add task result !results; offer reached; decr running;
              Condition.broadcast changed);
          take () in
    take () in
  if not (Queue.is_empty queue) then Theory_scheduler.assist ~jobs ~control run;
  Terms.map (function
      | Ok value -> value
      | Error (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) !results

let build ?control ?(world = World.intuitionistic) ?(on_event = fun _ -> ()) ?memo ?(jobs = Theory_scheduler.default_jobs ())
    theory (plan : request) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let signature = Theory.signature theory in
  let contexts = plan.contexts @ List.filter_map (fun (symbol : symbol) -> symbol.context) plan.symbols in
  let interpreted = List.filter_map (fun (symbol : symbol) ->
      Option.map (fun _ -> symbol.constant) symbol.specialisation) plan.symbols in
  (* Recovery reports from several domains at once, one event at a time. *)
  let on_event = let lock = Mutex.create () in fun event -> Mutex.protect lock (fun () -> on_event event) in
  let declared_constructors = Datatype.datatypes (Environment.create (Theory.environment theory))
    |> List.fold_left (fun found (_, (datatype : Datatype.t)) ->
        List.fold_left (fun found (constructor : Datatype.constructor) ->
            (* A constructor is a constant; anything else declares nothing. *)
            match[@warning "-4"] constructor.constant with Constant (identity, _) -> Symbols.add identity constructor.constant found
              | _ -> found) found datatype.constructors) Symbols.empty in
  let emit ?recovery (item : item) = on_event {constant = item.symbol.constant; state = item.state; recovery;
      requested_world = world;
      correspondence_world = Option.map (fun definition -> (grade definition.code.correspondence)) item.definition;
      problems = item.problems} in
  let operation_problems = match Functional_operation.validate ~control ~world ?implementations:plan.implementations
      ~contexts theory ~mappings:plan.mappings plan.operations with Ok () -> [] | Error problems -> problems in
  let constructor_problems = ref
      (operation_problems @ validate_mappings ~control ~world ~contexts ~implementations:plan.implementations theory plan.mappings) in
  if plan.roots = [] then constructor_problems :=
      Problem.make Problem.Roots "at least one functional root is required" :: !constructor_problems;
  let known = ref Terms.empty in
  List.iter (fun (symbol : symbol) ->
      Search_control.step control;
      if Terms.mem symbol.constant !known then constructor_problems :=
          Problem.make Problem.FunctionalSelection "an actual typed implementation was selected more than once" :: !constructor_problems;
      known := Terms.add symbol.constant symbol !known) plan.symbols;
  List.iter (fun root ->
      Search_control.step control;
      let selected = Terms.find_opt root !known in
      if not (Signature.admits_term signature root && Option.fold ~none:false
          ~some:(fun symbol -> Syntax.is_constant root || Option.is_some symbol.specialisation) selected) then
        constructor_problems := Problem.make Problem.FunctionalRoot "a functional root is absent from the admitted implementation selection" :: !constructor_problems) plan.roots;
  let constructors = List.filter_map (fun (symbol : symbol) ->
      if not symbol.constructor then None
      else if symbol.admission <> Admitted then begin
        let problems = if symbol.problems = [] then [Problem.make Problem.FunctionalSource "a constructor was not admitted by the selection"] else symbol.problems in
        constructor_problems := List.rev_append problems !constructor_problems; None
      end else if not (Signature.admits_term signature symbol.constant) then begin
        constructor_problems := Problem.make Problem.IrSignature "functional constructor belongs to another signature" :: !constructor_problems; None
      end else if not (World.leq (term_support symbol.constant) (world)) then begin
        constructor_problems := Problem.make Problem.Grade "functional constructor exceeds the selected world or has unresolved identities" :: !constructor_problems; None
      end else begin
        (* Only a constant can be a declared constructor. *)
        let[@warning "-4"] declared = match symbol.constant with
          | Constant (identity, _) -> (match Symbols.find_opt identity declared_constructors with
              | None -> false
              | Some scheme ->
                  Option.bind (Syntax.type_match_opt (type_of scheme) (type_of symbol.constant) [])
                    (fun types -> Syntax.instantiate_opt types scheme)
                  |> Option.fold ~none:false ~some:(term_equal symbol.constant))
          | _ -> false in
        (* The projection of a quotient presented by its representatives is
           its one constructor. *)
        let declared = declared || (match Source_quotient.projection theory symbol.constant with
            | Some quotient -> Option.is_none (Mapping.representation plan.mappings quotient.ty)
            | None -> false) in
        if declared then Some symbol.constant else begin
          constructor_problems := Problem.make Problem.FunctionalConstructor "constructor hint does not name an actual declared datatype constructor" :: !constructor_problems;
          None
        end
      end) plan.symbols in
  let constructor_set = List.fold_left (fun known constant -> Terms.add constant () known) Terms.empty constructors in
  let datatypes = ref Types.empty and codata = ref Types.empty and items = ref Terms.empty in
  (* One admitted definition's recovery from its symbol alone, on whichever
     domain runs it, with that domain's [workspace]. *)
  let recover (workspace : workspace) (item : item) =
    let {local = control; selection = original_selection; normaliser = normalisation; specialiser = specialisation;
         natural_view = natural} = workspace in
    let symbol = item.symbol in
    let dispatch term = match Source_normalisation.dispatch_conversion (Lazy.force normalisation) term with
      | Ok conversion -> conversion | Error _ -> None in
    let syntax = Option.fold ~none:(Theory.syntax theory) ~some:Theory.syntax symbol.context in
    let syntax = {syntax with Syntax_context.signature = signature} in
    (* A specification by quotient lifting has no presentation;
       its own equation is recovered as a split on representatives. *)
    let lifted = match symbol.implementation, symbol.normalisation with
      | None, None when Syntax.is_constant symbol.constant
          && Option.is_none (registered_code theory symbol) ->
          Source_quotient_lift.find ~world ~dispatch theory symbol.constant
      | _ -> None in
    let presentation = Result.bind (validate_normalisation normalisation symbol) (fun () ->
      Result.bind (validate_specialisation specialisation symbol) (fun () ->
      match symbol.implementation, symbol.normalisation with
      | None, None when Option.is_some lifted -> Ok None
      | None, None when Option.is_some (registered_code theory symbol) -> Ok None
      (* A specialised dictionary prefix, or an element of a
         comprehension characterised by its restriction, has no
         declared presentation: its own checked equation supplies one. *)
      | None, None ->
          let label = if Syntax.is_constant symbol.constant then "restriction to its carrier value"
            else "dictionary specialisation" in
          Result.bind (Equation_bundle.entry signature ~constant:symbol.constant ~equations:symbol.equations
              ~origin:{label; source = None})
            (fun entry -> Result.map Option.some (Equation_bundle.presentation ~control syntax entry))
      | None, Some receipt ->
          Result.map Option.some (Equation_bundle.presentation ~control syntax (Source_normalisation.entry receipt))
      | Some (_, origin), _ ->
          Result.bind (Equation_bundle.entry signature ~constant:symbol.constant ~equations:symbol.equations ~origin)
            (fun entry ->
               let context = Option.fold ~none:[]
                   ~some:(fun entry -> entry.Code_registry.presentation.context)
                   (registered_code theory symbol) in
               Result.map Option.some (Equation_bundle.presentation ~control ~context syntax entry)))) in
    let case_events = ref [] in
    let recovered presentation = match lifted with
      | Some lift -> Functional_lower.lift ~control ~world theory lift
      | None ->
          let on_event recovery =
            (match recovery with
             | Functional_lower.Case_recovery event -> case_events := event :: !case_events
             | Compiling_patterns | Recovering | Proving_leaf _ | Certified -> ());
            emit ~recovery item in
          Functional_lower.compile ~control ~world ~syntax ?original_selection ~mappings:plan.mappings ~on_event ?presentation ~equations:symbol.equations theory symbol.constant in
    (* A corecursive construction is reified from its observation
       equations, when they are exactly the selected equations. *)
    let corecursive = match symbol.implementation, symbol.normalisation, symbol.equations with
      (* A construction counts only if it produced exactly these equations. *)
      | None, None, [equations] -> (match[@warning "-4"] Source_corecursion.find theory symbol.constant with
          | Some (Ok construction) when Syntax.compare_thm construction.equations equations = 0 -> Some construction
          | _ -> None)
      | _ -> None in
    let code = match corecursive with
      | Some construction ->
          emit {item with state = Reifying};
          Functional_ir.lower_corecursive ~control ~world ~dispatch ~mappings:plan.mappings ~operations:plan.operations
            ~natural:(Lazy.force natural)
            ~contexts ~interpreted ?implementations:plan.implementations theory construction
      | None -> Result.bind presentation (fun presentation ->
        Result.bind (recovered presentation)
          (fun recovered ->
             emit {item with state = Reifying};
             Functional_ir.lower ~control ~world ~dispatch ~mappings:plan.mappings ~operations:plan.operations ~contexts ~interpreted ?implementations:plan.implementations
               ~natural:(Lazy.force natural) theory recovered)) in
    List.rev !case_events, code in
  (* The recovered item, given its recovery. *)
  let finished (item : item) (case_events, code) =
    let item = {item with case_events} in
    match code with
    | Error problems -> {item with state = Failed; problems = at_declaration theory item.symbol problems}
    | Ok code -> {item with state = Source_certified; definition = Some {symbol = item.symbol; code; recursion = None; corecursion = None}} in
  (* The generic definition whose native item a type instance's calls may
     run instead, when the plan selected it to be shared. Only a constant can
     be a shared instance. *)
  let[@warning "-4"] shared_generic constant = match constant with
    | Constant _ ->
        let name, _ = Syntax.destruct_constant constant in
        (match make_constant signature (name, []) with
         | exception Refusal.Refused _ -> []
         | declared -> match Terms.find_opt declared !known with
           | Some symbol when symbol.shared && not (term_equal declared constant) -> [declared]
           | _ -> [])
    | _ -> [] in
  (* The other selected symbols that a symbol's selected equations name. *)
  let named control (symbol : symbol) =
    let found = ref Terms.empty in
    let rec visit term =
      Search_control.step control;
      if Terms.mem term !known && not (term_equal term symbol.constant) then found := Terms.add term () !found;
      match term with
      | Application (operator, operand, _) -> visit operator; visit operand
      | Abstraction (_, body, _) -> visit body
      | Variable _ | Constant _ -> () in
    List.iter (fun equation -> visit (conclusion equation)) symbol.equations;
    List.map fst (Terms.bindings !found) in
  (* Each admitted definition that the roots, or the symbols the plan did
     not admit, reach is recovered from its own symbol alone, so the
     recoveries run on several domains at once; what a memo already holds is
     not recovered again. A recovered definition reaches the globals of its
     IR. One without IR, which the plan did not admit or whose recovery
     failed, reaches the symbols its selected equations name, so that the
     helpers of a refused caller keep their source proofs. A planned helper
     that nothing reaches, such as a case combinator whose every application
     the IR presents as a match, or the pair eliminator of a tuple pattern,
     is not recovered. A reached type instance also reaches its shared
     generic definition. The items, with every symbol the plan did not
     admit, are then gathered in the plan's order. *)
  let remembered constant = Option.bind memo (fun memo -> Terms.find_opt constant !(memo.recoveries)) in
  let reaches control (item : item) = shared_generic item.symbol.constant @ match item.definition with
    | Some definition -> definition.code.globals
    | None -> named control item.symbol in
  let refused = List.filter_map (fun (symbol : symbol) ->
      if symbol.constructor || symbol.admission = Admitted then None else Some symbol.constant) plan.symbols in
  let recoveries = reach_in_parallel ~jobs ~control
      ~state:(let catalogues = catalogues ~control ~world ~contexts theory plan in
              fun local -> workspace ~shared:control ~local ~world catalogues theory plan)
      (fun workspace constant ->
         let control = workspace.local in
         Search_control.step control;
         (* A constructor, and a symbol the plan did not select, are no
            recovery; nor is one it did not admit, which is gathered below. *)
         match Terms.find_opt constant !known with
         | Some symbol when symbol.constructor -> None, []
         | Some symbol when symbol.admission <> Admitted ->
             None, shared_generic constant @ named control symbol
         | Some symbol ->
             let item = {symbol; state = Recovering; definition = None; case_events = []; problems = []} in
             emit item;
             (match remembered constant with
              | Some recovery -> let item = finished item recovery in Some (`Remembered item), reaches control item
              | None ->
                  let recovery = recover workspace item in
                  let item = finished item recovery in emit item;
                  Some (`Recovered (recovery, item)), reaches control item)
         | None -> None, []) (plan.roots @ refused) in
  Option.iter (fun memo -> Terms.iter (fun constant -> function
      | Some (`Recovered (recovery, _)) -> memo.recoveries := Terms.add constant recovery !(memo.recoveries)
      | Some (`Remembered _) | None -> ()) recoveries) memo;
  (* A recovered item's states were reported as it was recovered. *)
  let gathered = List.filter_map (fun (symbol : symbol) ->
      Search_control.step control;
      if symbol.constructor then None
      else if symbol.admission <> Admitted then begin
        let item = {symbol; state = (if symbol.admission = Dependency_failed then Blocked else Failed); definition = None;
                    case_events = []; problems = symbol.problems} in
        emit item; Some item
      end else match Terms.find_opt symbol.constant recoveries with
        | Some (Some (`Recovered (_, item))) -> Some item
        | Some (Some (`Remembered item)) -> emit item; Some item
        | Some None | None -> None) plan.symbols in
  List.iter (fun (item : item) ->
      (match item.definition with
       | Some {code; _} ->
           List.iter (fun (datatype : Functional_ir.datatype) -> datatypes := Types.add datatype.ty datatype !datatypes) code.datatypes;
           List.iter (fun (instance : Functional_ir.codata) -> codata := Types.add instance.ty instance !codata) code.codata
       | None -> ());
      items := Terms.add item.symbol.constant item !items) gathered;
  let dependencies = ref Terms.empty and callers = ref Terms.empty in
  let queue = Queue.create () in
  Terms.iter (fun constant (item : item) ->
      Search_control.step control;
      if item.state = Failed || item.state = Blocked then Queue.add constant queue;
      match item.definition with
      | None -> ()
      | Some definition ->
          let missing, found = List.partition (fun dependency ->
              not (Terms.mem dependency constructor_set || Terms.mem dependency !items)) definition.code.globals in
          let found = List.filter (fun dependency -> not (Terms.mem dependency constructor_set)) found in
          dependencies := Terms.add constant found !dependencies;
          List.iter (fun dependency ->
              Search_control.step control;
              let previous = Option.value ~default:[] (Terms.find_opt dependency !callers) in
              callers := Terms.add dependency (constant :: previous) !callers) found;
          if not (List.is_empty missing) then begin
            let problems = List.map (fun dependency -> Problem.make Problem.IrDependency
                ("no selected functional implementation for " ^ Graded_wire.Json.encode (Symbol_reference.json dependency))) missing in
            let item = {item with state = Failed; problems} in
            items := Terms.add constant item !items; emit item; Queue.add constant queue
          end) !items;
  while not (Queue.is_empty queue) do
    Search_control.step control;
    let dependency = Queue.take queue in
    List.iter (fun constant ->
        let item = Terms.find constant !items in
        if item.state = Source_certified then begin
          let problems = [Problem.make Problem.IrDependency
              ("functional dependency failed: " ^ Graded_wire.Json.encode (Symbol_reference.json dependency))] in
          let item = {item with state = Blocked; problems} in
          items := Terms.add constant item !items; emit item; Queue.add constant queue
        end) (Option.value ~default:[] (Terms.find_opt dependency !callers))
  done;
  let recursion_problems = ref [] in
  let helpers = Functional_recursion.index_helpers ~control (List.filter_map (fun (_, (item : item)) ->
      Option.map (fun (definition : definition) ->
          {Functional_recursion.code = definition.code; equations = definition.symbol.equations}) item.definition)
      (Terms.bindings !items)) in
  (* The functions of a call cycle among the recovered definitions are
     admitted together by one joint account. *)
  (* Only a certified definition counts as recovered. *)
  let[@warning "-4"] recovered constant = match Terms.find_opt constant !items with
    | Some {state = Source_certified; definition = Some _; _} -> true
    | _ -> false in
  let cycles = cycles ~control (List.filter recovered (List.map fst (Terms.bindings !items)))
      (fun constant -> List.filter recovered (Option.value ~default:[] (Terms.find_opt constant !dependencies))) in
  let in_cycle = List.fold_left (fun found cycle ->
      List.fold_left (fun found constant -> Terms.add constant () found) found cycle) Terms.empty cycles in
  List.iter (fun cycle ->
      let members = List.map (fun constant -> Terms.find constant !items) cycle in
      List.iter (fun (item : item) -> emit {item with state = Checking_recursion; problems = []}) members;
      (* A memo holds each function's receipt, or the cycle's refusal. *)
      let remembered = match memo with
        | None -> None
        | Some memo ->
            let found = List.filter_map (fun constant -> Terms.find_opt constant !(memo.receipts)) cycle in
            let whole = function Ok receipt -> List.equal term_equal (Functional_recursion.group receipt) cycle
              | Error _ -> true in
            if List.compare_lengths found cycle = 0 && List.for_all whole found then Some found else None in
      let results = match remembered with
        | Some results -> results
        | None ->
            let results = match Functional_recursion.certify_group ~control ~world theory
                (List.map (fun (item : item) -> {Functional_recursion.code = (Internal_error.expected "item.definition" item.definition).code;
                                                 equations = item.symbol.equations; context = item.symbol.context}) members) with
              | Ok receipts -> List.map Result.ok receipts
              | Error problems -> List.map (fun _ -> Error problems) cycle in
            Option.iter (fun memo -> List.iter2 (fun constant result ->
                memo.receipts := Terms.add constant result !(memo.receipts)) cycle results) memo;
            results in
      List.iter2 (fun (item : item) result ->
          let constant = item.symbol.constant in
          match result with
          | Ok receipt ->
              let definition = {(Internal_error.expected "item.definition" item.definition) with recursion = Some receipt} in
              items := Terms.add constant {item with definition = Some definition} !items;
              emit {item with state = Recursion_certified; problems = []}
          | Error problems ->
              let problems = at_declaration theory item.symbol problems in
              recursion_problems := (constant, problems) :: !recursion_problems;
              emit {item with state = Recursion_refused; problems}) members results) cycles;
  Terms.iter (fun constant (item : item) ->
      Search_control.step control;
      (* Only a certified construction calling itself needs a guard. *)
      match[@warning "-4"] item.definition with
      | Some ({code = {body = {node = Construct _; _}; _}; _} as definition) when item.state = Source_certified
          && not (Terms.mem constant in_cycle) && List.exists (term_equal constant) definition.code.globals ->
          (* A construction calling itself is admitted by guardedness. *)
          emit {item with state = Checking_recursion; problems = []};
          (match Functional_recursion.guard ~control definition.code with
           | Ok receipt ->
               let definition = {definition with corecursion = Some receipt} in
               items := Terms.add constant {item with definition = Some definition} !items;
               emit {item with state = Recursion_certified; problems = []}
           | Error problems ->
               let problems = at_declaration theory item.symbol problems in
               recursion_problems := (constant, problems) :: !recursion_problems;
               emit {item with state = Recursion_refused; problems})
      | Some definition when item.state = Source_certified && not (Terms.mem constant in_cycle)
          && List.exists (term_equal constant) definition.code.globals ->
          emit {item with state = Checking_recursion; problems = []};
          (match remember memo (fun memo -> memo.receipts) constant (fun () ->
               Functional_recursion.certify ~control ~world ~contexts ?context:item.symbol.context
                 ~helpers ~equations:item.symbol.equations theory definition.code) with
           | Ok receipt ->
               let definition = {definition with recursion = Some receipt} in
               items := Terms.add constant {item with definition = Some definition} !items;
               emit {item with state = Recursion_certified; problems = []}
           | Error problems ->
               let problems = at_declaration theory item.symbol problems in
               recursion_problems := (constant, problems) :: !recursion_problems;
               emit {item with state = Recursion_refused; problems})
      | _ -> ()) !items;
  let remaining = ref Terms.empty and ready = ref Terms.empty in
  Terms.iter (fun constant (item : item) ->
      Search_control.step control;
      if item.state = Source_certified then begin
        let dependencies = Option.value ~default:[] (Terms.find_opt constant !dependencies) in
        let admitted = match item.definition with
          | Some {recursion = Some receipt; _} -> Functional_recursion.group receipt
          | Some {corecursion = Some _; _} -> [constant]
          | _ -> [] in
        let degree = List.length (List.filter (fun dependency -> not (List.exists (term_equal dependency) admitted)) dependencies) in
        remaining := Terms.add constant degree !remaining;
        if degree = 0 then ready := Terms.add constant () !ready
      end) !items;
  (* The functions of a call cycle are placed together, once all of them
     are ready. *)
  let group constant = match (Terms.find constant !items).definition with
    | Some {recursion = Some receipt; _} when List.compare_length_with (Functional_recursion.group receipt) 1 > 0 ->
        Functional_recursion.group receipt
    | _ -> [constant] in
  let order = ref [] and waiting = ref Terms.empty in
  while not (Terms.is_empty !ready) do
    Search_control.step control;
    let constant, () = Terms.min_binding !ready in
    ready := Terms.remove constant !ready;
    let members = group constant in
    if not (List.for_all (fun member -> term_equal member constant || Terms.mem member !ready || Terms.mem member !waiting) members)
    then waiting := Terms.add constant () !waiting
    else begin
      List.iter (fun member ->
          ready := Terms.remove member !ready; waiting := Terms.remove member !waiting;
          order := Internal_error.expected "Terms.find" (Terms.find member !items).definition :: !order;
          remaining := Terms.remove member !remaining) members;
      List.iter (fun member -> List.iter (fun caller ->
          Search_control.step control;
          match Terms.find_opt caller !remaining with
          | None -> ()
          | Some degree ->
              let degree = degree - 1 in
              remaining := Terms.add caller degree !remaining;
              if degree = 0 then ready := Terms.add caller () !ready)
          (Option.value ~default:[] (Terms.find_opt member !callers))) members
    end
  done;
  (* A shared symbol was selected only so that the type instances of its
     declaration may run its code. When it, or what it calls, cannot be
     admitted, it is left out, and each instance keeps its own definition. *)
  let placed = List.fold_left (fun found (definition : definition) ->
      Terms.add definition.symbol.constant () found) Terms.empty !order in
  let kept constant = match Terms.find_opt constant !items with
    | Some item -> not item.symbol.shared || Terms.mem constant placed
    | None -> true in
  (* Only a constant can be a shared instance. *)
  let[@warning "-4"] shared constant = match constant with
    | Constant _ ->
        let name, _ = Syntax.destruct_constant constant in
        (match make_constant signature (name, []) with
         | exception Refusal.Refused _ -> []
         | declared -> match Terms.find_opt declared !items with
           | Some item when item.symbol.shared && Terms.mem declared placed -> [declared]
           | _ -> [])
    | _ -> [] in
  (* Only what the roots reach is emitted: a helper the source names but whose
     every use became a native match, such as a Boolean case combinator, has
     no declaration of its own. A reached type instance also reaches its
     shared generic definition. *)
  let reachable = ref Terms.empty in
  let rec reach = function
    | [] -> ()
    | constant :: pending ->
        Search_control.step control;
        if Terms.mem constant !reachable then reach pending else begin
          reachable := Terms.add constant () !reachable;
          let globals = match Terms.find_opt constant !items with
            | Some {definition = Some definition; _} -> definition.code.globals
            | _ -> [] in
          reach (shared constant @ globals @ pending)
        end in
  reach plan.roots;
  let order = List.filter (fun (definition : definition) ->
      Terms.mem definition.symbol.constant !reachable) (List.rev !order) in
  let items = List.filter (fun (item : item) -> kept item.symbol.constant) (List.map snd (Terms.bindings !items)) in
  {roots = plan.roots; items; constructors; datatypes = List.map snd (Types.bindings !datatypes);
   codata = List.map snd (Types.bindings !codata);
   order; requires_recursion = List.filter kept (List.map fst (Terms.bindings !remaining));
   recursion_problems = List.filter (fun (constant, _) -> kept constant) (List.rev !recursion_problems); theory; contexts; world;
   mappings = plan.mappings; operations = plan.operations; implementations = plan.implementations; placements = [];
   problems = plan.problems @ List.rev !constructor_problems @ List.concat_map (fun (item : item) -> item.problems) items}
