[@@@warning "+4"]

open Graded
open Kernel
module J = Graded_wire.Json
module Terms = Map.Make (struct type t = term let compare = term_compare end)

type refusal = {root : term; cause : term option; problems : Problem.t list}
type t = {plan : Plan.t; generation : Generation.t option; refused : refusal list}

let symbols (plan : Plan.t) =
  List.fold_left (fun index (symbol : Plan.symbol) -> Terms.add symbol.constant symbol index) Terms.empty plan.symbols

(* The symbols a root reaches through planned dependencies and generic
   constants, itself first, in breadth-first order. *)
let reach index root =
  let pending = Queue.create () in
  Queue.add root pending;
  let rec close reached order =
    match Queue.take_opt pending with
    | None -> List.rev order
    | Some constant when Terms.mem constant reached -> close reached order
    | Some constant ->
        (match Terms.find_opt constant index with
         | Some (symbol : Plan.symbol) ->
             List.iter (fun dependency -> Queue.add dependency pending) symbol.dependencies;
             Option.iter (fun generic -> Queue.add generic pending) symbol.generic
         | None -> ());
        close (Terms.add constant () reached) (constant :: order) in
  close Terms.empty []

(* A dependency's diagnostics also relate its declaration, so that a refused
   root's report names the symbol responsible. *)
let attributed index ~root cause problems =
  if term_equal root cause then problems else
  let declaration = Option.bind (Terms.find_opt cause index) (fun (symbol : Plan.symbol) ->
      Option.map (fun documentation -> Documentation.span (Documentation.source documentation)) symbol.documentation) in
  let note = "refused through " ^ Symbol_reference.name cause ^ " : " ^ Symbol_reference.type_text (type_of cause) in
  List.map (fun (problem : Problem.t) -> match declaration with
      | Some range -> {problem with related = (range, note) :: problem.related}
      | None -> {problem with message = problem.message ^ " (" ^ note ^ ")"}) problems

(* Roots that reach a failed symbol, each with the first such symbol it
   reaches, preferring an original failure to a blocked caller. *)
let refusals index roots failures =
  List.filter_map (fun root ->
      let reached = reach index root in
      let causes = List.filter_map (fun constant -> Option.map (fun failure -> constant, failure) (Terms.find_opt constant failures)) reached in
      let original = List.find_opt (fun (_, (original, _)) -> original) causes in
      match (match original with Some cause -> Some cause | None -> List.nth_opt causes 0) with
      | None -> None
      | Some (cause, (_, problems)) ->
          Some {root; cause = Some cause; problems = attributed index ~root cause problems}) roots

let planned (plan : Plan.t) =
  let failures = List.fold_left (fun failures (symbol : Plan.symbol) ->
      match symbol.state with
      | Failed -> Terms.add symbol.constant (true, symbol.problems) failures
      | Blocked -> Terms.add symbol.constant (false, symbol.problems) failures
      | Discovered | Selected | Admitted -> failures) Terms.empty plan.symbols in
  refusals (symbols plan) plan.roots failures

(* Symbols an unsuccessful generation names as failed: functional items that
   failed or were blocked, unproved recursion and its callers, and native
   lowering failures. *)
let generated (plan : Plan.t) (generation : Generation.t) =
  let failures = ref Terms.empty in
  let add original constant problems =
    match Terms.find_opt constant !failures with
    | Some (true, _) -> ()
    | _ -> failures := Terms.add constant (original, problems) !failures in
  Option.iter (fun (source : Functional_program.t) ->
      (* Only a failed item is reported. *)
      List.iter (fun (item : Functional_program.item) -> match[@warning "-4"] item.state with
          | Failed -> add true item.symbol.constant item.problems
          | Blocked -> add false item.symbol.constant item.problems
          | _ -> ()) source.items;
      List.iter (fun (constant, problems) -> add true constant problems) source.recursion_problems;
      List.iter (fun constant -> add false constant generation.problems) source.requires_recursion)
    generation.functional;
  List.iter (fun (event : Functional_native.event) ->
      if event.state = Failed then add true event.constant event.problems) generation.native_states;
  refusals (symbols plan) plan.roots !failures

let without plan refused =
  Plan.restrict plan (fun root -> not (List.exists (fun refusal -> term_equal refusal.root root) refused))

let build ~generate (plan : Plan.t) =
  let every plan problems = List.map (fun root -> {root; cause = None; problems}) plan.Plan.roots in
  let finish plan generation refused = {plan; generation; refused} in
  let positions = List.fold_left (fun (positions, index) root ->
      (if Terms.mem root positions then positions else Terms.add root index positions), index + 1)
      (Terms.empty, 0) plan.Plan.roots |> fst in
  let position root = Option.value ~default:max_int (Terms.find_opt root positions) in
  let sorted refused = List.stable_sort (fun left right -> compare (position left.root) (position right.root)) refused in
  if plan.problems <> [] then finish (Plan.restrict plan (fun _ -> false)) None (every plan plan.problems) else
  let first = planned plan in
  let memo = Functional_program.memo () in
  let rec attempt plan refused =
    if plan.Plan.roots = [] then finish plan None (sorted refused) else
    let generation = generate ~memo plan in
    if Generation.successful generation then finish plan (Some generation) (sorted refused) else
    match generated plan generation with
    | [] ->
        let problems = if generation.problems <> [] then generation.problems
          else List.concat_map (fun (root : Generation.root) -> root.problems) generation.roots in
        finish (Plan.restrict plan (fun _ -> false)) None (sorted (refused @ every plan problems))
    | more -> attempt (without plan more) (refused @ more) in
  attempt (without plan first) first

let refusal_json refusal = J.Object ["symbol", Plan.reference refusal.root;
  "cause", Option.fold ~none:J.Null ~some:Plan.reference refusal.cause;
  "problems", J.Array (List.map Problem.json refusal.problems)]
