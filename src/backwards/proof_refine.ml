(** Deterministic refinement of an obligation by an exported theorem:
    binder introduction, instantiation and premise lookup, never search. *)

(* A negation ¬p is introduced exactly as p ⇒ ⊥ is: its premise is p and
   its conclusion ⊥. *)
let dest_premise term =
  match (Syntax.as_negation term) with
  | Some p -> Some (p, Syntax.falsity_term)
  | None -> Syntax.as_implication term

let conclusion context target =
  let available = Proof_context.parameters context in
  let rec expose available target =
    match (Syntax.as_forall target) with
    | Some (v, body) ->
        let ty = Kernel.type_of v in
        let candidate = match List.find_opt (Kernel.term_equal v) available with
          | Some _ as found -> found
          | None -> List.find_opt (fun x -> Kernel.type_equal (Kernel.type_of x) ty) available in
        (match candidate with
         | Some x -> expose (List.filter (fun y -> not (Kernel.alpha_equal x y)) available) (Kernel.substitute [x, Kernel.to_variable v] body)
         | None -> target)
    | None ->
        match dest_premise target with
        | Some (p, q) when List.exists (fun (_, facts) ->
            List.exists (fun th -> Kernel.alpha_equal p (Kernel.conclusion th)) facts)
              (Proof_context.facts context) -> expose available q
        | _ -> target in
  expose available target

let close ?(dictionaries = Dictionary_matching.no_dictionaries) ~control theorem =
  (* What depends on the theorem alone is computed once, however many
     obligations it is tried against. *)
  let theorem_variables = Kernel.context theorem @ Kernel.free_variables_of_list (Kernel.hypotheses theorem) in
  let fixed = Rewrite.hypothesis_types theorem in
  let rec solve depth (goal : Tactics.goal) =
    Search_control.step control;
    if depth > 256 then Refusal.refuse "proof refinement exceeds 256 introductions";
    let direct () =
      (* A discharged premise may be the only occurrence of a parameter.
         Reuse the enclosing parameter when its name and rigid type agree;
         matching the conclusion alone cannot recover that correspondence. *)
      let rec specialise avoid th =
        match (Syntax.as_forall (Kernel.conclusion th)) with
        | None -> th
        | Some (v, _) ->
            let argument = match List.find_opt (Kernel.alpha_equal v) goal.ctx with
              | Some v -> v | None -> Kernel.variant avoid v in
            specialise (argument :: avoid) (Logic.specialise argument th) in
      let protected = goal.ctx @ theorem_variables in
      let instance = specialise protected theorem in
      let premises, result = Syntax.strip_implications (Kernel.conclusion instance) in
      (* A result that differs from the claim only in its dictionaries'
         routes does not match it syntactically; it is taken as it stands,
         and the dictionaries bridge it below. *)
      let substitution = try Dictionary_matching.higher_match ~fixed protected result goal.w
        with Refusal.Refused _ when Option.is_some (Rewrite.dictionaries_equal dictionaries result goal.w) -> [], [] in
      let instance = Conversion.instantiate_substitution substitution instance |> Conversion.beta_rule in
      let premises, result = Syntax.strip_n_implications (List.length premises) (Kernel.conclusion instance) in
      (* Matching is up to eta: the instance may name a function outright
         where the claim writes it as an abstraction. *)
      let instance, result =
        if Kernel.alpha_equal result goal.w || not (Matching.eta_equal result goal.w) then instance, result
        else Matching.eta_bridge (List.fold_right (fun p c -> Syntax.make_implication (p, c)) premises goal.w) instance, goal.w in
      (* A claim the context elaborated writes each dictionary along its
         canonical route, while the obligation a rule left may reach the
         same dictionary through superclasses of an instance; the two are
         one by the coherence laws. *)
      let instance, result =
        if Kernel.alpha_equal result goal.w then instance, result
        else
          let claim = List.fold_right (fun p c -> Syntax.make_implication (p, c)) premises goal.w in
          match Rewrite.dictionaries_bridge dictionaries claim instance with
          | bridged -> bridged, goal.w
          | exception Refusal.Refused _ -> instance, result in
      if not (Kernel.alpha_equal result goal.w) then Refusal.refuse "exported result does not match the claim";
      (* An introduced premise of the obligation may reach a dictionary
         along another route than the exported assumption, as the
         conclusion may; it discharges the assumption as the coherence
         laws and instance equations show. *)
      let available p =
        match List.find_opt (fun (_, fact) -> Kernel.alpha_equal (Kernel.conclusion fact) p) goal.asl with
        | Some (_, fact) -> Some fact
        | None when not (Dictionary_matching.has_classes dictionaries) -> None
        | None -> List.find_map (fun (_, fact) ->
            try Some (Rewrite.dictionaries_bridge dictionaries p fact) with Refusal.Refused _ -> None) goal.asl in
      let th = List.fold_left (fun th p ->
          match available p with
          | Some fact -> Logic.modus_ponens th fact
          | None when Kernel.alpha_equal p Syntax.truth_term -> Logic.modus_ponens th Logic.truth
          | None -> Refusal.refuse "an exported assumption has no matching premise in the enclosing claim") instance premises in
      Tactics.accept_tac th goal in
    (* A result that differs from the whole obligation only in its
       dictionaries' routes concludes it as it stands. Decomposing instead
       would meet a premise under a binder apart from the conclusion, where
       neither alone shows the two to be one. *)
    let bridged () =
      if depth > 0 || not (Dictionary_matching.has_classes dictionaries) then Refusal.refuse "no dictionary bridge"
      else Tactics.accept_tac (Rewrite.dictionaries_bridge dictionaries goal.w theorem) goal in
    try Tactics.accept_tac theorem goal with Refusal.Refused _ ->
    try direct () with Refusal.Refused _ ->
    try bridged () with Refusal.Refused _ ->
    match (Syntax.as_forall goal.w) with
    | Some _ -> Tactics.then_ Tactics.gen_tac (solve (depth + 1)) goal
    | None ->
        (match dest_premise goal.w with
         | Some _ -> Tactics.then_ Tactics.disch_tac (solve (depth + 1)) goal
         | None -> Refusal.refuse "the exported result cannot discharge this claim or its premises") in
  fun (goal : Tactics.goal) ->
    try solve 0 goal with Refusal.Refused _ as mismatch ->
      (* Export may have reduced a lambda application that the enclosing
         obligation still writes explicitly. Retry on its beta-normal form,
         then reconstruct the exact original conclusion through the kernel.
         Do not let conversion close a true goal without matching the result. *)
      let equation = Conversion.beta_normalise_conversion goal.w in
      let reduced = Syntax.right_side (Kernel.conclusion equation) in
      if Kernel.alpha_equal reduced goal.w then raise mismatch;
      let pending, justify = solve 0 {goal with w = reduced} in
      pending, fun proofs -> Kernel.equality_modus_ponens (Conversion.sym equation) (justify proofs)

let refinements ?dictionaries ~control theorem goal =
  (* Two candidates suffice to establish ambiguity. Never choose a conjunct
     merely because it happened to occur first in the statement. *)
  let has_shape dest term = try ignore (dest term); true with Refusal.Refused _ -> false in
  let two xs = match xs with a :: b :: _ -> [a; b] | _ -> xs in
  let rec find depth goal =
    Search_control.step control;
    if depth > 256 then Refusal.refuse "proof refinement exceeds 256 introductions";
    let closed = try
        let pending, justify = close ?dictionaries ~control theorem goal in
        if pending <> [] then None else
        let th = Tactics.finalise goal (justify []) in
        Some ([], (function [] -> th | _ -> Internal_error.violated "a closed refinement's justification received theorems"))
      with Refusal.Refused _ -> None in
    match closed with
    | Some result -> [result]
    | None ->
        let introduction =
          if has_shape Syntax.destruct_forall goal.Tactics.w then Some Tactics.gen_tac
          else if dest_premise goal.w <> None then Some Tactics.disch_tac else None in
        match introduction with
        | Some tactic ->
            let pending, justify = tactic goal in
            (match pending with
             | [inner] -> List.map (fun (goals, finish) ->
                   goals, fun proofs -> justify [finish proofs]) (find (depth + 1) inner)
             | _ -> Internal_error.violated "an introduction produced other than one obligation")
        | None when has_shape Syntax.destruct_conjunction goal.w ->
            let pending, justify = Tactics.conj_tac goal in
            (match pending with
             | [left; right] ->
                 let lift sibling swapped (goals, finish) =
                   sibling :: goals, function
                   | sibling_proof :: proofs ->
                       let selected = finish proofs in
                       justify (if swapped then [sibling_proof; selected] else [selected; sibling_proof])
                   | [] -> Internal_error.violated "a conjunction refinement's justification received no sibling proof" in
                 let lefts = List.map (lift right false) (find (depth + 1) left) in
                 if List.length lefts >= 2 then two lefts else
                   two (lefts @ List.map (lift left true) (find (depth + 1) right))
             | _ -> Internal_error.violated "conjunction introduction produced other than two obligations")
        | None -> [] in
  find 0 goal
