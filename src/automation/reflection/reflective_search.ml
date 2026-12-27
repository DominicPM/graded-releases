[@@@warning "+4"]

(** Certified search through explicitly registered checkers. *)
open Kernel
open Syntax

let handler = "certify"

let refuse message = Refusal.refuse ("certify: " ^ message)

(* A native search that spent its allowance: the search is not run again
   for another instance or registration, which would spend it again. *)
exception Search_exhausted of string

let claim_role role = role = "claim" || String.starts_with ~prefix:"claim_" role

let option_prefix = "option_"

let option_defaults (entry : Reflection_registry.entry) =
  List.filter_map (fun (role, default) ->
      if String.starts_with ~prefix:option_prefix role then
        Some (String.sub role (String.length option_prefix) (String.length role - String.length option_prefix), default)
      else None) entry.terms

type route = Native | In_kernel

let search (entry : Reflection_registry.entry) =
  match List.assoc_opt "search" entry.terms, List.assoc_opt "kernel_search" entry.terms with
  | Some search, None -> search, Native
  | None, Some search -> search, In_kernel
  | None, None -> refuse ("the registration " ^ Ident.to_string entry.name ^ " has no search term")
  | Some _, Some _ ->
      refuse ("the registration " ^ Ident.to_string entry.name ^ " declares both a search and a kernel search")

(* A goal answered by a problem: the problem, the closed rule taking
   [interpretation problem] to the statement the goal is read as, or none
   when the goal is [interpretation problem] itself, the equation of the
   rule's conclusion with that statement where reification read terms of
   the goal as denotations of expressions, and the step from that
   statement to the goal. *)
type instance = { problem : term; rule : thm option; bridge : thm option; finish : thm -> thm }

let direct procedure (goal : Tactics.goal) =
  let interpretation = Reflective.interpretation procedure in
  let problem_type, _ = Reflective.types procedure in
  let variable = make_variable ("certify_problem", problem_type) in
  match Matching.first_order [] (make_application (interpretation, variable)) goal.w with
  | exception Matching.Match_miss _ -> None
  | terms, _ ->
      match List.find_opt (fun (_, var) -> alpha_equal (var_term var) variable) terms with
      | Some (problem, _) when alpha_equal (make_application (interpretation, problem)) goal.w ->
          Some {problem; rule = None; bridge = None; finish = Fun.id}
      | Some _ | None -> None

(* The goal read as one implication from its premises: the chained facts
   and premises the method is given, then the premises of [P₁ ⇒ … ⇒ Pₙ ⇒ C],
   as the conjunction [F₁ ∧ (… ∧ (Pₙ ∧ ⊤))], so that a claim [H ⇒ C] whose
   [H] is the denotation of a list of hypotheses, [⊤] at the empty list and
   a conjunction at a longer one, meets every number of them; and the step
   from that statement to the goal. Only those a list can hold, as [readable]
   says, are read, each once: a fact about something else, chained with
   them, is no hypothesis of the claim, and the theorem does not rest on
   it. The trace names the premises read. *)
let premised ~readable (goal : Tactics.goal) =
  let assumed, conclusion' = strip_implications goal.w in
  let candidates = List.map (fun (_, th) -> conclusion th, Some th) goal.asl @ List.map (fun p -> p, None) assumed in
  let read = List.fold_left (fun read (p, th) ->
      if List.exists (fun (q, _) -> alpha_equal p q) read || not (readable p) then read else (p, th) :: read)
      [] candidates |> List.rev in
  Proof_trace.event Proof_trace.Engine "certify premises" (fun () ->
      if read = [] then "none" else String.concat "; " (List.map (fun (p, _) -> Trace_printing.term p) read));
  let conjunction = make_conjunctions (List.map fst read @ [ truth_term ]) in
  let finish th =
    let context = Context.of_terms goal.ctx in
    let held = List.map (fun (p, th) -> match th with Some th -> th | None -> assume ~context p) read @ [ Logic.truth ] in
    let concluded = Logic.modus_ponens th (Logic.list_conj held) in
    List.fold_right Logic.discharge assumed concluded in
  (make_implication (conjunction, conclusion'), finish)

(* Match the conclusion of [∀x̄. interpretation p ⇒ G] with the goal. A rule
   of another shape is refused; one that leaves a variable unfixed, or whose
   instance is not the goal, does not apply. A dictionary the conclusion does
   not fix, as that of a class-constrained type variable used only by the
   premise's problem, is the instance class inference gives at the type the
   match fixes, whether the rule quantifies it or holds it free. Where the
   registration declares a reification, the denotations of expression
   variables in the conclusion match any terms of the goal, which are
   reified ({!Reification}), unless the goal states those denotations
   itself; where [G] is [H ⇒ C] with [H] such a denotation, the goal is
   read with its premises ({!premised}). *)
let claimed (environment : Computation.environment) reification procedure role rule (goal : Tactics.goal) =
  let interpretation = Reflective.interpretation procedure in
  let shape () = refuse ("the claim rule " ^ role ^ " is not of the form ∀x. interpretation p ⇒ G") in
  let parts rule =
    let variables, body = strip_forall (conclusion rule) in
    match as_implication body with
    | Some (premise, statement) ->
        (match as_application premise with
         | Some (head, _) when alpha_equal head interpretation -> variables, statement
         | _ -> shape ())
    | None -> shape () in
  let scope = List.map destruct_variable goal.ctx in
  let resolved variable =
    if environment.algebra.is_class (type_of variable) then environment.algebra.resolve ~scope (type_of variable)
    else None in
  let generalised rule = match reification with
    | Some r -> let variables, statement = parts rule in fst (Reification.generalise r ~variables statement)
    | None -> snd (parts rule) in
  let target, finish =
    match reification, parts rule with
    | Some r, (variables, statement) ->
        (match as_implication statement with
         | Some (premise, _) when List.equal term_equal (Reification.holes r ~variables premise) [ premise ] ->
             (* A premise a list holds is one its denotation reads as the
                list of that premise alone. *)
             let own = List.filter (fun v -> List.exists (alpha_equal v) (free_variables premise)) variables in
             let readable p =
               match Reification.solve r environment goal ~variables:own premise (make_conjunctions [ p; truth_term ]) with
               | Some _ -> true
               | None | exception Refusal.Refused _ -> false in
             premised ~readable goal
         | _ -> goal.w, Fun.id)
    | None, _ -> goal.w, Fun.id in
  match Matching.first_order [] (generalised rule) target with
  | exception Matching.Match_miss _ -> None
  | _, types ->
      let rule = if types = [] then rule else instantiate_type_variables types rule in
      let held = List.filter (fun v -> environment.algebra.is_class (type_of v)) (free_variables (conclusion rule)) in
      let settled = List.filter_map (fun v -> Option.map (fun d -> (d, to_variable v)) (resolved v)) held in
      let rule = if settled = [] then rule else Conversion.instantiate_theorem settled rule in
      let variables, statement = parts rule in
      let instance terms bridge =
        let value variable =
          match List.find_map (fun (term, var) -> if alpha_equal (var_term var) variable then Some term else None) terms with
          | Some _ as matched -> matched
          | None -> resolved variable in
        let values = List.map value variables in
        if List.exists Option.is_none values then None else
          let rule = Logic.specialise_list (List.filter_map Fun.id values) rule in
          let premise, statement = destruct_implication (conclusion rule) in
          let read = match bridge with Some th -> left_side (conclusion th) | None -> target in
          if not (alpha_equal statement read) then None
          else Some {problem = snd (destruct_application premise); rule = Some rule; bridge; finish} in
      match Matching.first_order [] statement target with
      | terms, _ -> instance terms None
      | exception Matching.Match_miss _ ->
          match reification with
          | Some r when Reification.holes r ~variables statement <> [] ->
              (match Reification.solve r environment goal ~variables statement target with
               | Some (values, bridge) -> instance values (Some bridge)
               | None -> None)
          | Some _ | None -> None

let instances environment (entry : Reflection_registry.entry) goal =
  let procedure = Reflection_registry.procedure entry in
  let reification = Reification.of_entry entry in
  let rules = List.filter_map (fun (role, rule) ->
      if claim_role role then claimed environment reification procedure role rule goal else None) entry.facts in
  match direct procedure goal with
  | Some instance -> instance :: rules
  | None -> rules

(* [⊢ p = p'] with [p'] the problem's value computed with every equation
   the goal's environment gives, as [compute] computes, or [⊢ p = p] where
   it computes no further. A problem the goal writes by a function of other
   data, as a programme read from a file is, is so handed to the search and
   the checker as the data it is: the checker computes only with its own
   equations, and need not know how the problem was built. *)
let normal_form ?limit environment (goal : Tactics.goal) problem =
  Proof_trace.span Proof_trace.Engine "problem normal form" @@ fun () ->
  let frame = Tactics.mk_goal ~bound:goal.bound truth_term in
  let evaluator = Computation.evaluator ?limit environment frame [] in
  match Computation.evaluate ~allow_unchanged:true evaluator problem with
  | equation -> equation
  | exception Refusal.Refused _ -> Conversion.reflexive problem

let search_name search = match fst (strip_applications search) with
  | Constant (symbol, _) -> symbol.name
  | Variable _ | Application _ | Abstraction _ -> "the registered search"

(* The untrusted search, evaluated by checked computation; its proof is
   discarded, since only the checker's acceptance is evidence. [why] says
   why the kernel computes it, which a computation exceeding its bound
   reports. *)
let certificate ?limit ~why environment (goal : Tactics.goal) search problem =
  Proof_trace.span Proof_trace.Engine "kernel search" @@ fun () ->
  let frame = Tactics.mk_goal ~bound:goal.bound truth_term in
  let evaluator = Computation.evaluator ?limit environment frame [] in
  let candidate = make_application (search, problem) in
  match Computation.evaluate ~allow_unchanged:true evaluator candidate with
  | equation -> right_side (conclusion equation)
  | exception Refusal.Refused {reason = message; _} -> refuse ("the registered search computes no certificate: " ^ message)
  | exception Search_control.Resource_limit limit when Computation.exhausted evaluator ->
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace
        (Search_control.Resource_limit (Control_exception.extend limit ("; the kernel computed the search " ^ why))) backtrace

(* Check a certificate proposed by the native providers of the search, and,
   when none is accepted, one the kernel's search computes where the route
   allows it. A provider that ran and spent its allowance has no fallback:
   the kernel's evaluation of the same search on the same problem would
   take longer still. Nor has one generated for the search's own equations
   whose certificate the checker refuses: the kernel would compute the same
   certificate, only slower, so the claim fails at once with what the
   search computed. Where every provider was generated for other
   equations, the build is out of date: the claim fails at once, naming the
   export and the theories whose equations changed. Where no provider is
   registered and the route is [In_kernel], the kernel's search is the
   registration's declared route, as for a search no export implements,
   however long it runs. The two remaining routes to a slow kernel search,
   a [Native] search without a registered provider and one whose providers
   could not run, are refused with what to do ({!native_policy}), unless
   [GRADED_NATIVE=fallback] allows them, when a [proof.fallback] warning
   says, before the kernel starts, why. A kernel search that exceeds its
   bound says why the kernel computed it. *)
type native_policy = Strict | Fallback

let native_variable = "GRADED_NATIVE"

(* Read at each fallback, not once, so that a run that sets it applies at
   once; an empty value is no setting, since it is how a process clears it. *)
let native_policy () = match Sys.getenv_opt native_variable with
  | None | Some "" | Some "strict" -> Strict
  | Some "fallback" -> Fallback
  | Some other -> refuse (Printf.sprintf "%s must be strict or fallback, not %S" native_variable other)

let allowance = native_variable ^ "=fallback"

let checked ?limit ~work ~route environment goal search problem check =
  let kernel ~why note =
    let certificate = certificate ?limit ~why environment goal search problem in
    Proof_trace.event Proof_trace.Engine "kernel search computed" (fun () ->
        Proof_trace.summary (Trace_printing.term certificate));
    try check certificate with
    | Refusal.Refused {reason = message; _} -> refuse ("the checker refuses the certificate the search proposed: " ^ message ^ note) in
  let fall_back ~why ~remedy note =
    match native_policy () with
    | Strict ->
        refuse ("the kernel would compute the search " ^ why ^ ", which can take far longer than a native search, and does so only where "
                ^ allowance ^ " allows it; " ^ remedy ^ ", or set " ^ allowance ^ " to let the kernel compute it")
    | Fallback ->
        Proof_trace.warn Proof_trace.Fallback ("certify: the kernel is computing the search " ^ why
                                               ^ ", which can take far longer than a native search, since " ^ allowance
                                               ^ " allows it; " ^ remedy);
        kernel ~why note in
  Native_providers.install ();
  match Native_search.propose ~allowance:work ~accept:check environment goal ~search problem with
  | Proposed (theorem, _) -> theorem
  | Exhausted reason -> raise (Search_exhausted reason)
  | Stale reason -> refuse reason
  | Refused answer ->
      refuse ("the search finds no certificate the checker accepts: " ^ answer
              ^ "; its native provider was generated for these equations, so computing the search in the kernel would give the same answer")
  | Unregistered -> (
      match route with
      | In_kernel -> kernel ~why:(search_name search ^ ", which its registration computes in the kernel") ""
      | Native ->
          fall_back ~why:(search_name search ^ " since no native provider of it is registered")
            ~remedy:"export the search with term codecs and rebuild the prover, declare it by the role kernel_search where the kernel's computation is its route"
            "")
  | Unavailable reason ->
      fall_back ~why:(search_name search ^ " since no native certificate was accepted: " ^ reason)
        ~remedy:"correct what stopped the native provider, regenerating its export and rebuilding the prover where the provider is at fault"
        ("; no native certificate was accepted, since " ^ reason)

(* The search applied to the value of each option the registration
   declares, in order: the value the call gives, or else the default. *)
let configured (entry : Reflection_registry.entry) given search =
  let name = Ident.to_string entry.name in
  let values = List.map (fun (word, default) ->
      match List.assoc_opt word given with
      | Some value when type_equal (type_of value) (type_of default) -> value
      | Some _ -> refuse (Printf.sprintf "the option %s of %s is not a natural number" word name)
      | None -> default) (option_defaults entry) in
  make_applications (search, values)

let prove ?limit ~work ~options:given environment (entry : Reflection_registry.entry) instance (goal : Tactics.goal) =
  let procedure = Reflection_registry.procedure entry in
  let search, route = search entry in
  let problem_type, certificate_type = Reflective.types procedure in
  let expected = List.fold_right (fun (_, default) result -> make_function_type (type_of default, result))
      (option_defaults entry) (make_function_type (problem_type, certificate_type)) in
  if not (type_equal (type_of search) expected) then
    refuse "the registered search must map the values of its options, in order, and then problems to certificates";
  let search = configured entry given search in
  let interpretation = Reflective.interpretation procedure in
  let normal = normal_form ?limit environment goal instance.problem in
  let problem = right_side (conclusion normal) in
  let target = {goal with w = make_application (interpretation, problem)} in
  let interpreted = checked ?limit ~work ~route environment goal search problem (fun certificate ->
      let candidate = {Reflective.problem; certificate; reification = Conversion.reflexive target.w} in
      Reflective.reconstruct ?limit environment procedure candidate target) in
  let interpreted = equality_modus_ponens (Conversion.apply_to_term interpretation (Conversion.sym normal)) interpreted in
  let proved = match instance.rule with
    | None -> interpreted
    | Some rule -> Logic.modus_ponens rule interpreted in
  let proved = match instance.bridge with
    | None -> proved
    | Some bridge -> equality_modus_ponens bridge proved in
  let proved = instance.finish proved in
  Proof_state.certify environment.algebra.signature goal ~operation:"certify" proved

let tactic ?limit ?work ?(options = []) environment entries goal =
  Mechanism_usage.(note_engine Certified_search);
  let work = Option.value work ~default:Native_search.default_allowance in
  Computation.protect_callbacks environment @@ fun environment ->
  List.iter (fun (entry : Reflection_registry.entry) ->
      if entry.handler <> handler then
        refuse ("the reflection " ^ Ident.to_string entry.name ^ " is registered by " ^ entry.handler
                ^ ", not by " ^ handler);
      List.iter (fun (word, _) ->
          if not (List.mem_assoc word (option_defaults entry)) then
            refuse (Printf.sprintf "the registration %s declares no option %s" (Ident.to_string entry.name) word))
        options) entries;
  let rec attempt first = function
    | [] ->
        (match first with
         | Some message -> Refusal.refuse message
         | None -> refuse "no registered claim matches the goal")
    | (entry, instance) :: rest ->
        match prove ?limit ~work ~options environment entry instance goal with
        | theorem -> Tactics.accept_as handler theorem goal
        | exception Search_exhausted reason -> refuse reason
        | exception Refusal.Refused {reason = message; _} ->
            attempt (match first with None -> Some message | Some _ -> first) rest in
  attempt None (List.concat_map (fun entry -> List.map (fun instance -> entry, instance) (instances environment entry goal)) entries)
