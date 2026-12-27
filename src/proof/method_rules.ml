[@@@warning "+4"]

(** A section registers rules exactly as [declare] does, for one call only. *)

type t = {
  simplifier : Simp.simpset;
  reasoner : Rules.ruleset;
  specs : Wp_rules.t;  (** Contracts used under separating frames. *)
  wp : Wp_rules.t;  (** Backward program-assertion rules. *)
  separation : Sep_rules.t;
  syntax : Syntax_context.t;
  facts : Kernel.thm list;
  cited : Kernel.thm list;
}

exception Rejected of Source.range * string

(* Offer identity is physical: two equal statements can have different
   proof provenance, and must remain separate. *)
module Offered = Hashtbl.Make (struct
  type t = Kernel.thm
  let equal a b = Work_budget.step (); a == b
  let hash th = Kernel.term_hash (Kernel.conclusion th)
end)

(* Deletion matches a rule by its statement, so nothing reports which named
   fact a removal was meant to find. Counting what the buckets hold on either
   side of a section is what turns a silently ineffective [del:] back into a
   diagnostic. *)
let size state =
  List.length (Simp.simp_rules state.simplifier) + List.length (Simp.congruences state.simplifier)
  + List.length (Simp.splits state.simplifier) + List.length (Rules.rules state.reasoner) + Sep_rules.size state.separation + Wp_rules.size state.wp + Wp_rules.size state.specs

(* Naming a bucket is a request, so a fact that cannot fill it is reported,
   at the section, as a rejection rather than as a method that failed to
   apply. Leaving the bucket to the method is not: an unqualified section
   offers a fact to each of the method's buckets, and a fact that reads as an
   introduction rule but not an elimination rule is perfectly ordinary. *)
let add range state ~strict selector safe theorems =
  let rules reasoner = {state with reasoner} in
  if safe && not (List.mem selector [Attribute.Intro; Elim; Dest]) then
    raise (Rejected (range, Attribute.to_string selector ^ "!: only a rule the reasoner applies can be declared safe"));
  try match (selector : Attribute.t) with
  | Trans | Sym | Algebra | Code | Recursion | Set _ ->
      Refusal.refuse "calculation, algebra, code, recursion and rule set attributes do not select a method rule bucket"
  | Spec -> {state with specs = Wp_rules.add ~kind:"spec" state.syntax state.specs theorems}
  | Wp -> {state with wp = Wp_rules.add state.syntax state.wp theorems}
  | Sep -> {state with separation = Sep_rules.add state.syntax state.separation theorems}
  | Simp -> {state with simplifier = Simp.addsimps ~strict state.simplifier theorems}
  | Cong -> {state with simplifier = Simp.addcongs state.simplifier theorems}
  (* A split is read from both places: the simplifier consults its own, and the
     reasoner hands its own to whatever simpset it builds. *)
  | Split -> {state with simplifier = Simp.addsplits state.simplifier theorems;
              reasoner = Rules.add_splits ~strict state.reasoner theorems}
  | Intro -> rules (Rules.add_intros ~strict ~safe state.reasoner theorems)
  | Elim -> rules (Rules.add_elims ~strict ~safe state.reasoner theorems)
  | Dest -> rules (Rules.add_dests ~strict ~safe state.reasoner theorems)
  with Refusal.Refused {reason = message; _} -> raise (Rejected (range, message))

let delete state selector theorems =
  match (selector : Attribute.t) with
  | Trans | Sym | Algebra | Code | Recursion | Set _ ->
      Refusal.refuse "calculation, algebra, code, recursion and rule set attributes do not select a method rule bucket"
  | Spec -> {state with specs = Wp_rules.delete state.specs theorems}
  | Wp -> {state with wp = Wp_rules.delete state.wp theorems}
  | Sep -> {state with separation = Sep_rules.delete state.separation theorems}
  | Simp -> {state with simplifier = Simp.delsimps state.simplifier theorems}
  | Cong -> {state with simplifier = Simp.delcongs state.simplifier theorems}
  | Split -> {state with simplifier = Simp.delsplits state.simplifier theorems;
                         reasoner = Rules.del_rules ~kind:Split state.reasoner theorems}
  | Intro -> {state with reasoner = Rules.del_rules ~kind:Intro state.reasoner theorems}
  | Elim | Dest -> {state with reasoner = Rules.del_rules ~kind:Elim state.reasoner theorems}

(* The reverse of an equation, under its universal quantifiers and the
   conditions it rests on: what [thm[symmetric]] is for a rewrite. *)
let reversed theorem =
  try Calculation_rules.reverse_equation theorem with Refusal.Refused {origin; reason = message} -> Refusal.refuse_as origin ("flip: " ^ message)

(* [flip:] turns rewrites round: each equation is deleted, whichever way round
   the simpset holds it, and its reverse added. *)
let flip range state selector theorems =
  match (selector : Attribute.t) with
  | Simp ->
      let flipped = List.map (fun theorem ->
          try reversed theorem with Refusal.Refused {reason = message; _} -> raise (Rejected (range, message))) theorems in
      let simplifier = try Simp.addsimps ~strict:true (Simp.delsimps state.simplifier (theorems @ flipped)) flipped
        with Refusal.Refused {reason = message; _} -> raise (Rejected (range, message)) in
      {state with simplifier}
  | Cong | Intro | Elim | Dest | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec | Set _ ->
      raise (Rejected (range, Attribute.to_string selector ^ " flip: only rewrites can be flipped"))

(* [only:] empties the bucket before filling it, so a proof can say that these
   rules and no others are to be used. For rewrites that keeps the
   congruences, procedures and solver, which is the simpset Isabelle restricts
   to. A theory's rules accumulate as it grows, and a search pays for every one
   of them on every branch, so narrowing the set is often what a proof needs
   rather than a larger one. *)
let clear state = function
  | Attribute.Trans | Sym | Algebra | Code | Recursion | Set _ ->
      Refusal.refuse "calculation, algebra, code, recursion and rule set attributes do not select a method rule bucket"
  | Spec -> {state with specs = Wp_rules.empty}
  | Wp -> {state with wp = Wp_rules.empty}
  | Sep -> {state with separation = Sep_rules.clear state.separation}
  | Simp -> {state with simplifier = Simp.clear_splits (Simp.clear_simps state.simplifier)}
  | Cong -> {state with simplifier = Simp.delcongs state.simplifier (Simp.congruences state.simplifier)}
  | Split -> {state with simplifier = Simp.clear_splits state.simplifier;
              reasoner = Rules.clear state.reasoner Split}
  | Intro -> {state with reasoner = Rules.clear state.reasoner Intro}
  (* A destruction rule is held as an elimination rule, so they empty together. *)
  | Elim | Dest -> {state with reasoner = Rules.clear state.reasoner Elim}

(* A section citing a simplification procedure brings it in, from the
   simpset of the theory its name was resolved in, or takes it out; it has no theorems to register in any
   other bucket, to turn round, or to offer a search. *)
let cite_procedures selectors polarity state procedures =
  let simp = List.mem Attribute.Simp selectors in
  List.fold_left (fun state ((fact : Fact_expression.t), (procedure, source)) ->
      let named = Ident.to_string fact.name in
      let refuse message = raise (Rejected (fact.range, named ^ " names the simplification procedure " ^ procedure ^ ", " ^ message)) in
      match (polarity : Proof_script.polarity) with
      | Flip -> refuse "which has no equations to turn round"
      | _ when not simp -> refuse "which only a simplifier section can cite"
      | Add | Only ->
          (try {state with simplifier = Simp.cite_proc ~from:source state.simplifier procedure}
           with Refusal.Refused {reason = message; _} -> raise (Rejected (fact.range, message)))
      | Delete ->
          if not (Simp.has_proc state.simplifier procedure) then
            raise (Rejected (fact.range, "del: removed no rule; " ^ named ^ " is not registered here"));
          {state with simplifier = Simp.del_proc state.simplifier procedure}) state procedures

let section ~resolve ~procedure ~default (state, offered) (modifier : Proof_script.modifier) =
  let range = modifier.range in
  let first, rest = modifier.facts in
  let cited = List.map (fun fact -> fact, procedure fact) (first :: rest) in
  let procedures = List.filter_map (fun (fact, found) -> Option.map (fun procedure -> fact, procedure) found) cited in
  let named = List.filter_map (fun (fact, found) ->
      if Option.is_some found then None else Some (fact, resolve (Proof_script.Fact fact))) cited in
  let theorems = List.concat_map snd named in
  let selectors = match modifier.selector with Some selector -> [selector] | None -> default in
  (* A bare [flip:] means the method's rewrites; it has no other bucket. *)
  let selectors = match modifier.polarity, modifier.selector with
    | Proof_script.Flip, None ->
        if List.mem Attribute.Simp selectors then [Attribute.Simp]
        else raise (Rejected (range, "flip: this method has no rewrites to flip"))
    | (Proof_script.Add | Delete | Only), _ | Flip, Some _ -> selectors in
  if selectors = [] then raise (Rejected (range, "this method has no default rule bucket; name one"));
  let strict = Option.is_some modifier.selector in
  let apply state selector =
    match modifier.polarity with
    | Proof_script.Add | Only -> add range state ~strict selector modifier.safe theorems
    | Delete -> delete state selector theorems
    | Flip -> flip range state selector theorems in
  (* Every bucket named is emptied before any is filled, so an unqualified
     [only:] spanning several does not have one of them undo another. *)
  let emptied =
    if modifier.polarity = Only then List.fold_left clear state selectors else state in
  let next = List.fold_left apply emptied selectors in
  let next = cite_procedures selectors modifier.polarity next procedures in
  (* Track which bucket offered each formula. Otherwise an earlier [add:]
     survives [del:] or [only:] in the formula-search adapter even though the
     corresponding registration has been removed. Destruction rules share the
     elimination bucket, just as they do in the underlying ruleset. *)
  let bucket : Attribute.t -> Attribute.t = function
    | Dest -> Elim
    | (Simp | Cong | Intro | Elim | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec | Set _) as bucket -> bucket in
  let selected selector = List.exists (fun s -> bucket s = bucket selector) selectors in
  let same a b = Kernel.alpha_equal (Kernel.conclusion a) (Kernel.conclusion b) in
  let offered = match modifier.polarity with
    | Add -> offered
    | Only -> List.filter (fun (selector, _, _) -> not (selected selector)) offered
    | Delete | Flip -> List.filter (fun (selector, th, _) ->
        not (selected selector && List.exists (same th) theorems)) offered in
  let offered = match modifier.polarity with
    | Delete -> offered
    | Flip -> offered @ List.map (fun th -> Attribute.Simp, reversed th, false) theorems
    | Add | Only ->
        let cited = Option.is_none modifier.selector in
        offered @ List.concat_map (fun selector -> List.map (fun th -> selector, th, cited) theorems) selectors in
  let seen_facts = Offered.create 16 and seen_cited = Offered.create 16 in
  let add seen th acc =
    if Offered.mem seen th then acc else (Offered.add seen th (); th :: acc) in
  let facts, cited = List.fold_left (fun (facts, cited) (_, th, is_cited) ->
      Work_budget.step ();
      let facts = add seen_facts th facts in
      let cited = if is_cited then add seen_cited th cited else cited in
      facts, cited) ([], []) offered in
  let next = {next with facts = List.rev facts; cited = List.rev cited} in
  (* Each fact named must remove something on its own: one that does not is
     reported where it is written, even when its neighbours remove plenty. *)
  if modifier.polarity = Delete then
    List.iter (fun ((fact : Fact_expression.t), theorems) ->
        let without = List.fold_left (fun state selector -> delete state selector theorems) state selectors in
        if size without >= size state then
          raise (Rejected (fact.range, "del: removed no rule; "
                                       ^ Ident.to_string fact.name ^ " is not registered here"))) named;
  next, offered

let formulae (goal : Tactics.goal) state =
  (* Nearly every named fact is already here as a rule, so the two lists are
     joined rather than concatenated; what survives only in [facts] is a fact
     that filled no bucket, and a branch should still see it. *)
  (* The introduction and elimination rules only. A split rule is the
     simplifier's shape, [∀P d. P d ⇔ ...], and putting one on a branch says
     nothing a search can act on while costing an instantiation every round. *)
  (* A section fact the bound refuses goes the way of a refused rule: the
     reasoner's own methods never offer it either. *)
  let admitted theorem = World.leq (Kernel.grade theorem) goal.bound in
  let rules = List.filter admitted (Rules.intro_rules state.reasoner @ Rules.elim_rules state.reasoner) in
  List.filter (fun theorem -> admitted theorem && not (List.memq theorem rules)) state.facts @ rules

let of_arguments ~resolve ?(procedure = fun _ -> None) ~default ~simplifier ~reasoner ~syntax ~separation ~wp ~specs arguments =
  List.fold_left (fun accumulated -> function
      | Proof_script.Modifier modifier -> section ~resolve ~procedure ~default accumulated modifier
      (* A parenthesised word tunes the method and was read by the caller
         before ever reaching here; it names nothing to register. *)
      | Term _ -> accumulated
      | Name (_, range) | Fact {range; _} | Bare_term range -> raise (Rejected (range, "this method takes facts in rule sections")))
    ({simplifier; reasoner; separation; wp; specs; syntax; facts = []; cited = []}, []) arguments |> fst
