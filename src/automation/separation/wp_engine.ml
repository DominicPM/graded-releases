(** Backward proof search through program assertions. *)
open Kernel

let discharge show dischargers goal =
  List.find_map (fun (name, tactic) ->
      match tactic goal with
      | [], _ as proved ->
          Proof_trace.event Proof_trace.Event "discharged" (fun () -> name ^ ": " ^ show goal goal.Tactics.w);
          Some proved
      | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) dischargers

let tactic ~control ~depth ~stop_after ~syntax ~rules ~show ~introduce ~dischargers ~normalise ~entailment =
  let open_premise goal =
    Search_control.step control;
    Tactics.orelse Tactics.gen_tac Tactics.disch_tac goal in
  (* Cited equations may expose the syntax of an expression, for example
     when a binding rule has renamed its body. Rewrite a program goal
     before indexing it, including beneath a separating connective. *)
  let can_normalise w = Option.is_some normalise && Option.is_some (Wp_rules.registered_assertion syntax rules w) in
  let prepare (goal : Tactics.goal) =
    match normalise with
    | Some rewrite when can_normalise goal.w -> Tactics.try_ rewrite goal
    | _ -> Tactics.all_tac goal in
  let program w = Wp_rules.candidates syntax rules w <> [] || can_normalise w in
  let rec solve ~nested remaining seen goal =
    Tactics.then_ prepare (search ~nested remaining seen) goal
  and search ~nested remaining seen (goal : Tactics.goal) =
    let leaf () =
      if nested then Refusal.refuse "sep: no matching WP introduction";
      let structural () =
        let wp child =
          if remaining = 0 || not (program child.Tactics.w) then None
          else match solve ~nested:true remaining seen child with
            | [], justify -> Some (justify [])
            | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
        entailment ~wp ~defer_wp:(fun _ -> false) goal in
      match seen with
      | [] -> structural ()
      | _ -> match discharge show dischargers goal with
        | Some proved -> proved
        | None -> structural () in
    let rec attempt tried fallback = function
      | [] -> (match fallback with
        | Some partial -> partial
        | None ->
          match leaf () with
           | result -> result
           | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) ->
               match Wp_rules.registered_assertion syntax rules goal.w with
               | None -> Refusal.refuse reason
               | Some rhs ->
                   let message = match tried with
                     | [] -> "no [wp] rule matches " ^ show goal rhs
                     | _ -> "no [wp] rule applies: " ^ String.concat "; " (List.rev_map Lazy.force tried) in
                   Refusal.refuse ("sep: " ^ message ^ ". " ^ reason))
      | theorem :: rest ->
          Search_control.step control;
          if not (World.leq (grade theorem) goal.bound) then attempt (lazy "grade exceeds the goal" :: tried) fallback rest
          else
            let describe () = show goal (conclusion theorem) in
            let stat = Proof_trace.attempt (Proof_trace.Theorem theorem) Proof_trace.Weakest_precondition describe ~fallback:Trace_printing.plain goal.w in
            match introduce theorem goal with
            | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) ->
                Proof_trace.event Proof_trace.Event "wp rule rejected" (fun () -> describe () ^ ": " ^ reason);
                attempt (lazy (describe () ^ ": " ^ reason) :: tried) fallback rest
            | applied ->
                Proof_trace.matched stat;
                Proof_trace.used stat;
                let descend premise =
                  match solve ~nested:false (remaining - 1) (goal :: seen) premise with
                  | result -> result
                  | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) ->
                      Proof_trace.event Proof_trace.Event "wp premise left"
                        (fun () -> show premise premise.Tactics.w ^ ": " ^ reason);
                      Tactics.all_tac premise in
                let premise = Tactics.then_ (Tactics.repeat open_premise) descend in
                match Tactics.then_ (fun _ -> applied) premise goal with
                | [], _ as complete -> complete
                | goals, _ as partial ->
                    (* Prefer a closing contract to one with outstanding conditions;
                       if none closes, preserve the first equally small result. *)
                    let best = match fallback with
                      | Some (old, _) when List.compare_lengths old goals <= 0 -> fallback
                      | _ -> Some partial in
                    attempt tried best rest in
    if remaining = 0 || List.exists (fun ancestor -> Tactics.compare_goal ancestor goal = 0) seen then leaf ()
    else attempt [] None (Wp_rules.candidates syntax rules goal.w) in
  match stop_after with
  | None -> Tactics.then_ (Tactics.repeat Tactics.gen_tac) (solve ~nested:false depth [])
  | Some limit -> fun initial ->
      let left = ref limit in
      let candidates w = Wp_rules.candidates syntax rules w in
      let rec inspect remaining seen goal =
        if !left = 0 then Tactics.all_tac goal
        else Tactics.then_ prepare (step remaining seen) goal
      and step remaining seen goal =
        let descend next_depth premise =
          if !left = 0 then Tactics.all_tac premise
          else Tactics.then_ (Tactics.repeat open_premise)
              (inspect next_depth (goal :: seen)) premise in
        if !left = 0 then Tactics.all_tac goal
        else if remaining = 0 || List.exists (fun old -> Tactics.compare_goal old goal = 0) seen
        then Tactics.all_tac goal
        else
          let rec first = function
            | [] ->
                let structural = entailment ~wp:(fun _ -> None) ~defer_wp:program in
                (match discharge show dischargers goal with
                 | Some proved -> proved
                 | None -> match structural goal with
                   | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> Tactics.all_tac goal
                   | pending -> Tactics.then_ (fun _ -> pending) (descend remaining) goal)
            | theorem :: rest ->
                Search_control.step control;
                if not (World.leq (grade theorem) goal.Tactics.bound) then first rest
                else match introduce theorem goal with
                  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> first rest
                  | applied ->
                      decr left;
                      Proof_trace.event Proof_trace.Event "wp step" (fun () -> show goal (conclusion theorem));
                      Tactics.then_ (fun _ -> applied) (descend (remaining - 1)) goal in
          first (candidates goal.Tactics.w) in
      if limit = 0 then Tactics.all_tac initial
      else Tactics.then_ (Tactics.repeat Tactics.gen_tac) (inspect depth []) initial
