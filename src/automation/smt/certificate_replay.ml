[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. The classification of leaves ([replayer])
   has no catch-all, so that an export adding a leaf kind or an operator
   does not compile until the classification names it. *)

open Kernel

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Basic = SMT.Certificate.Basic
module Proof = Engine.Logic.Congruence.Proof
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Strings = SMT.Strings.Theory.Certificate
module Split = Engine.Algebra.LinearInequalities.Integer.Split

type certificate = Table.node Basic.certificate

let refuse message = Refusal.refuse ("smt: " ^ message)

exception Lacking_laws of string

type gap =
  | Exclusive_or_definition
  | Conditional_definition
  | Distinctness_definition
  | Quotient_definition
  | Cycle_across_instances
  | Cycle_without_subterm_relation
  | Cycle_without_membership_equations
  | Read_out_of_order

type refusal =
  | Gap of gap
  | Interface of string
  | Grade of {what : string; world : World.t}
  | Laws of string
  | Context of string
  | Malformed of string

let gap_reason = function
  | Exclusive_or_definition -> "a definitional clause of an exclusive or is not yet replayed"
  | Conditional_definition -> "a definitional clause of a conditional on a condition that is no tester is not yet replayed"
  | Distinctness_definition -> "a definitional clause of a distinctness is not yet replayed"
  | Quotient_definition -> "a definitional clause of a real quotient is not yet replayed"
  | Cycle_across_instances -> "an acyclicity lemma whose cycle crosses datatype instances is not yet replayed"
  | Cycle_without_subterm_relation ->
      "an acyclicity lemma over a datatype with no recorded subterm relation is not yet replayed"
  | Cycle_without_membership_equations ->
      "an acyclicity lemma through a nested container without membership equations at its constructors \
       is not yet replayed"
  | Read_out_of_order ->
      "an acyclicity lemma with a read step that does not follow the step to its array is not yet replayed"

let reason = function
  | Gap gap -> gap_reason gap
  | Interface reason | Laws reason | Context reason | Malformed reason -> reason
  | Grade {what; world} -> Printf.sprintf "%s, and the goal's grade does not admit %s" what (World_name.name world)

(* An arithmetic lemma [what] whose atoms the laws visible here do not read,
   as [message] says. *)
let lacking ~what message =
  raise (Lacking_laws (what ^ "'s atoms are not read by the laws visible here: " ^ message))

let natural = Graded_rational.natural_of_small
let index = Smt_terms.index

module Atoms = Map.Make (struct type t = term let compare = alpha_compare end)

(* The extended table as replay reads it: the kernel term and the node of
   every position, the quoted ones first and then the certificate's, each
   denoted from earlier positions. A position under a binder of a quoted
   fact has no term: a bound variable, or a node with an argument under a
   binder, as a certificate's node may be. Nor has a difference at a
   carrier without subtraction, which only a comparison or an equation of
   it denotes ([Smt_terms.difference]). Nor has a certificate's node of an
   arithmetic sort that no quoted term's carrier owns, whose denotation
   refused it, or a node with such an argument: [unowned] keeps the
   refusal, raised only when a leaf reads the node, so that a refutation
   whose lemmas never read it replays. *)
type extended = {
  terms : term option Dynarray.t;
  nodes : Table.node Dynarray.t;
  differences : (int, Smt_terms.difference) Hashtbl.t;
  unowned : (int, string) Hashtbl.t;
}

let unbound = "a position under a binder has no term"

let difference_unbound =
  "a term with a subtraction at a carrier without one is denoted only in a comparison or an equation"

(* The refusal of a position that has no term: its unowned sort's, when
   its denotation met one, and otherwise the binder's. *)
let refuse_unbound unowned position =
  match Hashtbl.find_opt unowned position with
  | Some reason -> Refusal.refuse reason
  | None -> refuse unbound

(* Whether a sort is arithmetic. *)
let arithmetic_sort = function[@warning "-4"]
  | Sort.Integer | Sort.Real -> true
  | _ -> false

let extend ?(witness = fun _ -> None) quotation added =
  let size = Smt_terms.size quotation in
  let extended = {terms = Dynarray.init size (fun position ->
      if Smt_terms.under_binder quotation position then None else Some (Smt_terms.term quotation position));
                  nodes = Dynarray.init size (Smt_terms.node quotation);
                  differences = Hashtbl.create 8; unowned = Hashtbl.create 8} in
  let held position =
    if position < 0 || position >= Dynarray.length extended.terms then
      refuse "a node names a later or absent position";
    Dynarray.get extended.terms position in
  let difference = Hashtbl.find_opt extended.differences in
  let term position = match held position with
    | Some term -> term
    | None when Hashtbl.mem extended.differences position -> refuse difference_unbound
    | None -> refuse_unbound extended.unowned position in
  (* The first position of each sort that has a term. *)
  let first = Hashtbl.create 16 in
  let record position (node : Table.node) =
    if Option.is_some (Dynarray.get extended.terms position) && not (Hashtbl.mem first node.Table.sort) then
      Hashtbl.add first node.Table.sort position in
  Dynarray.iteri record extended.nodes;
  List.iter (fun (node : Table.node) ->
      let position = Dynarray.length extended.terms in
      let unowned = List.find_map (fun argument ->
          Hashtbl.find_opt extended.unowned (index argument)) node.Table.arguments in
      let under = match[@warning "-4"] node.Table.operator with
        | Operator.Bound _ -> true
        | _ -> List.exists (fun argument ->
            let argument = index argument in
            Option.is_none (held argument) && not (Hashtbl.mem extended.differences argument))
            node.Table.arguments in
      let denoted = match[@warning "-4"] node with
        | _ when Option.is_some unowned ->
            Option.iter (Hashtbl.add extended.unowned position) unowned; None
        | _ when under -> None
        | {Table.operator = Operator.Constant _; arguments = []; sort} ->
            (* A fresh constant that a datatype expansion, an array
               extensionality lemma or an instance chooses as a witness
               stands for the term [witness] gives it from earlier
               positions. Any other stands for the first node of its sort
               (Check's chosen_node); every lemma holds for any value of it.
               Skolem witnesses, the only other leaves that choose
               witnesses, are refused. A sort with no earlier node may be
               empty, so a fresh constant of it is refused. *)
            (match witness position, Hashtbl.find_opt first sort with
             | Some chosen, _ -> Some (chosen term)
             | None, Some j -> Some (term j)
             | None, None -> refuse "a fresh constant has no earlier node of its sort")
        | _ ->
            match Smt_terms.difference quotation term difference node with
            | Some d -> Hashtbl.add extended.differences position d; None
            | None ->
                match Smt_terms.denote ~differences:difference quotation term node with
                | denoted -> Some denoted
                | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason)
                  when arithmetic_sort node.sort && not (Smt_terms.owned quotation node.sort) ->
                    Hashtbl.add extended.unowned position reason; None in
      Dynarray.add_last extended.terms denoted;
      Dynarray.add_last extended.nodes node;
      record position node) added;
  extended

let term extended position =
  if position < 0 || position >= Dynarray.length extended.terms then
    refuse "a literal names an absent position";
  match Dynarray.get extended.terms position with
  | Some term -> term
  | None when Hashtbl.mem extended.differences position -> refuse difference_unbound
  | None -> refuse_unbound extended.unowned position

let node extended position =
  if position < 0 || position >= Dynarray.length extended.nodes then
    refuse "a step names an absent node";
  Dynarray.get extended.nodes position

(* The arguments of an equality node, as Terms.Congruence reads them. *)
let equality extended position =
  match[@warning "-4"] node extended position with
  | {Table.operator = Operator.Equal; arguments = [a; b]; _} -> Some (index a, index b)
  | _ -> None

(* The equation a congruence explanation reads off the hypothesis of a
   clause literal, which is the literal's negation, and its kernel proof
   under that hypothesis (Terms.Congruence's hypothesis_equation). The
   hypothesis of a positive equality literal, a denied equation, gives no
   equation; it takes the placeholder [⊤ = ⊤], so that the hypotheses keep
   the positions of the clause's literals, which explanations cite. *)
let hypothesis_equation extended = function
  | Engine.Negative at ->
      let at = index at in
      if Option.is_some (equality extended at) then Conversion.assumption (term extended at)
      else Logic.to_equals_truth (Conversion.assumption (term extended at))
  | Engine.Positive at ->
      let at = index at in
      let boolean = (node extended at).Table.sort = Sort.Boolean in
      if Option.is_none (equality extended at) && boolean then
        Logic.to_equals_falsity (Conversion.assumption (Syntax.make_negation (term extended at)))
      else Conversion.reflexive Syntax.truth_term

(* Prove [left = right] from argument equations by the structure of the two
   terms: an argument pair takes its equation, alpha-equivalent terms their
   reflexivity, and two applications the congruence of their parts. *)
let rec congruent equations left right =
  match List.find_opt (fun (a, b, _) -> alpha_equal a left && alpha_equal b right) equations with
  | Some (_, _, proof) -> proof
  | None when alpha_equal left right -> Conversion.reflexive left
  | None ->
      match left, right with
      | Application (f, x, _), Application (g, y, _) ->
          Kernel.application_congruence (congruent equations f g) (congruent equations x y)
      | (Variable _ | Constant _ | Application _ | Abstraction _), (Variable _ | Constant _ | Application _ | Abstraction _) -> refuse "a congruence step relates terms of different shapes"

let endpoints proof = Syntax.destruct_equation (conclusion proof)

(* The fact with its equation reversed: [y = x] from [x = y], and
   [¬(y = x)] from [¬(x = y)]. The core orders the arguments of the
   equations it builds, so a quoted equation and the core's may differ only
   in orientation. *)
let symmetric fact =
  let statement = conclusion fact in
  if Syntax.is_equation statement then Some (Conversion.sym fact)
  else if Syntax.is_negation statement && Syntax.is_equation (Syntax.destruct_negation statement) then
    let x, y = Syntax.destruct_equation (Syntax.destruct_negation statement) in
    let reversed = Syntax.make_equation (y, x) in
    Some (Logic.not_intro (Logic.discharge reversed
                             (Logic.modus_ponens (Logic.not_elim fact) (Conversion.sym (Conversion.assumption reversed)))))
  else None

(* The proof of the statement given, from a proof of it or of its
   symmetric form ([symmetric]). *)
let orient statement proof =
  if alpha_equal (conclusion proof) statement then Some proof
  else Option.bind (symmetric proof) (fun reversed ->
      if alpha_equal (conclusion reversed) statement then Some reversed else None)

(* A case of a replay that proves its target: falsity gives the target by
   ex falso, so that every case of a split concludes alike. *)
let agree ~target proof =
  match target with
  | Some statement when alpha_equal (conclusion proof) Syntax.falsity_term -> Logic.contradiction statement proof
  | Some _ | None -> proof

(* The positions that the hypothesis of a clause literal equates
   (Terms.Congruence's hypothesis_equation), truth being at position 0 and
   falsity at 1, as [hypothesis_equation] reads them. *)
let hypothesis_ends extended = function
  | Engine.Negative at ->
      let at = index at in
      Option.value (equality extended at) ~default:(at, 0)
  | Engine.Positive at ->
      let at = index at in
      if Option.is_none (equality extended at) && (node extended at).Table.sort = Sort.Boolean then at, 1
      else 0, 0

(* [⊢ statement] from the [facts] by the arithmetic method at the goal's
   laws ([Linear_arithmetic.arithmetic_method_tactic]), which proves a
   numeral's [d ⋅ d⁻¹ = 1] by the field's law or by evaluation, as
   quotation reads a fraction of numerals as its rational only where one
   of them proves it ([Linear_arithmetic.ordered_carrier]). It rests on the
   facts' hypotheses; a refusal names [what]. *)
let arithmetic_consequence ~what ~environment ~context ~bound statement facts =
  let goal = {(Tactics.mk_goal ~bound ~ctx:context statement) with
              asl = List.map (fun fact -> "", fact) facts} in
  match Linear_arithmetic.arithmetic_method_tactic environment facts goal with
  | [], justify -> justify []
  | _ :: _, _ -> refuse (what ^ " is not closed by its carrier's laws")
  | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> refuse (what ^ " is not closed by its carrier's laws: " ^ message)

(* Falsity from a congruence explanation of a clause over node literals.
   Given a [target], a positive literal's atom, the explanation proves the
   target instead where it can: an equation is the explanation's own
   conclusion, and a Boolean atom [q], whose hypothesis [q = ⊥] stands as
   [q = q], is read off [⊤ = q].

   Each step proves the equation of the two positions it relates, [x = y]
   for their terms. A difference of a carrier without subtraction has no
   term ([extended]), so an equation with one is its denotation
   ([Smt_terms.denote]), [x⁺ + y⁻ = y⁺ + x⁻], as the hypothesis of an
   equality atom with one is. A step through a difference, a transitivity
   whose ends or middle is one or a congruence of nodes with one among
   them or their arguments, is proved from the equations it cites by the
   arithmetic method at the goal's [arithmetic] laws, an equation of
   formulas by deduction from each side to the other, each in a span of
   its own so that a trace counts where it runs. *)
let congruence ~control ~arithmetic ~context ~bound ~target quotation extended literals steps =
  let targeted at = match target with
    | Some statement -> Option.is_none (equality extended at) && alpha_equal (term extended at) statement
    | None -> false in
  let hypotheses = Array.of_list (List.map (function[@warning "-4"]
      | Engine.Positive at when targeted (index at) -> Conversion.reflexive (term extended (index at))
      | literal -> hypothesis_equation extended literal) literals) in
  let ends = Array.of_list (List.map (hypothesis_ends extended) literals) in
  let difference at = Hashtbl.mem extended.differences at in
  let relation a b =
    if difference a || difference b then
      Smt_terms.denote ~differences:(Hashtbl.find_opt extended.differences) quotation (term extended)
        {Table.operator = Operator.Equal; arguments = [natural a; natural b]; sort = Sort.Boolean}
    else Syntax.make_equation (term extended a, term extended b) in
  let arguments at =
    if at < 0 || at >= Dynarray.length extended.nodes then
      refuse "a congruence step names an absent position";
    List.map index (node extended at).Table.arguments in
  let through_difference statement facts = match arithmetic with
    | None -> refuse "a congruence step through a difference needs the goal's arithmetic laws"
    | Some environment ->
        Proof_trace.span Proof_trace.Engine "smt congruence through a difference" (fun () ->
            let consequence = arithmetic_consequence ~what:"a congruence step through a difference" ~environment
                ~context ~bound in
            if type_equal (type_of (Syntax.left_side statement)) prop_type then
              let p, q = Syntax.destruct_equation statement in
              deduction_antisymmetry (consequence p (Conversion.assumption q :: facts))
                (consequence q (Conversion.assumption p :: facts))
            else consequence statement facts) in
  let proved = Dynarray.create () in
  let previous at =
    let at = index at in
    if at >= Dynarray.length proved then refuse "a congruence step cites a later step";
    Dynarray.get proved at in
  List.iter (fun step ->
      Search_control.step control;
      let related = match step with
        | Proof.Given at ->
            let at = index at in
            if at >= Array.length hypotheses then refuse "a congruence step cites an absent hypothesis";
            ends.(at), hypotheses.(at)
        | Proof.Reflexive at ->
            let at = index at in
            let side = if difference at then Syntax.left_side (relation at at) else term extended at in
            (at, at), Conversion.reflexive side
        | Proof.Symmetric at -> let (a, b), proof = previous at in (b, a), Conversion.sym proof
        | Proof.Transitive (first, second) ->
            let (a, b), left = previous first and (_, c), right = previous second in
            (a, c), if List.exists difference [a; b; c] then through_difference (relation a c) [left; right]
            else Kernel.transitivity left right
        | Proof.Congruent (left, right, references) ->
            let left = index left and right = index right in
            let cited = List.map (fun at -> snd (previous at)) references in
            (left, right),
            if List.exists difference (left :: right :: arguments left @ arguments right) then
              through_difference (relation left right) cited
            else
              let equations = List.map (fun proof -> let a, b = endpoints proof in a, b, proof) cited in
              congruent equations (term extended left) (term extended right) in
      Dynarray.add_last proved related) steps;
  if Dynarray.length proved = 0 then refuse "an empty congruence explanation";
  let _, last = Dynarray.get_last proved in
  let a, b = endpoints last in
  let reading statement = match orient statement last with
    | Some proof -> Some proof
    | None when alpha_equal a Syntax.truth_term && alpha_equal b statement ->
        Some (Logic.from_equals_truth (Conversion.sym last))
    | None when alpha_equal a statement && alpha_equal b Syntax.truth_term -> Some (Logic.from_equals_truth last)
    | None -> None in
  match Option.bind target reading with
  | Some proof -> proof
  | None when alpha_equal a Syntax.truth_term && alpha_equal b Syntax.falsity_term ->
      Logic.from_equals_truth (Conversion.sym last)
  | None ->
      let denied = List.find_map (function
          | Engine.Positive at when Option.is_some (equality extended (index at)) ->
              let atom = term extended (index at) in
              if alpha_equal atom (conclusion last) then Some atom else None
          | Engine.Positive _ | Engine.Negative _ -> None) literals in
      match denied with
      | Some atom -> Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation atom))) last
      | None -> refuse "a congruence explanation concludes neither falsity nor a denied equality"

(* The depth of the search that refutes a definitional or rewriting
   clause. Deepening stops at the first depth that refutes, so the bound
   caps only the work spent on a clause that is not refuted
   propositionally. A definitional clause of a connective eliminates one
   hypothesis, the node's or its negation, against the arguments'
   hypotheses, which needs at most an introduction of the node's
   connective under that elimination. *)
let propositional_depth = 4

(* The goal of a statement whose premises are the hypotheses of a clause's
   literals, so that a method's proof may rest on exactly those; a method
   that reads only its chained facts is given them as well. *)
let literal_goal ~context ~bound statement literals =
  {(Tactics.mk_goal ~bound ~ctx:context statement) with
   asl = List.map (fun literal -> "", Conversion.assumption (Clause.hypothesis literal)) literals}

let falsity_goal ~context ~bound literals = literal_goal ~context ~bound Syntax.falsity_term literals

(* The literals of a clause other than the positive ones on a target atom. *)
let besides target literals =
  List.filter (fun (literal : Clause.literal) -> not (literal.sign && alpha_equal literal.atom target)) literals

(* [⊢ (x = y) = (y = x)] for an equation [x = y] whose right side precedes
   its left in the term order, so that every equation read through it is
   written one way, whichever way a rewrite ordered its arguments. *)
let ordered_equation statement =
  let x, y = Syntax.destruct_equation statement in
  if alpha_compare x y <= 0 then Refusal.refuse "the equation is in order";
  let reversed = Syntax.make_equation (y, x) in
  deduction_antisymmetry (Conversion.sym (Conversion.assumption reversed))
    (Conversion.sym (Conversion.assumption statement))

(* The goal with every equation within its statement and the statements of
   its hypotheses in the term order ([ordered_equation]), and the proof of
   the goal from a proof of that one, or nothing when every equation is in
   order already. *)
let in_order ~control (goal : Tactics.goal) =
  let ordered statement =
    let equation = Conversion.depth_conversion ~control ordered_equation statement in
    let left, right = Syntax.destruct_equation (conclusion equation) in
    if alpha_equal left right then None else Some equation in
  let changed = ref false in
  let asl = List.map (fun (name, fact) -> match ordered (conclusion fact) with
      | None -> name, fact
      | Some equation -> changed := true; name, equality_modus_ponens equation fact) goal.asl in
  match ordered goal.w with
  | Some equation ->
      Some ({goal with asl; w = Syntax.right_side (conclusion equation)},
            equality_modus_ponens (Conversion.sym equation))
  | None -> if !changed then Some ({goal with asl}, Fun.id) else None

(* The statement from the facts by structural chaining
   ([Propositional_chaining.entails]), when it gives one. A refutation may
   split on excluded middles, which are then discharged, so the proof stays
   intuitionistic. *)
let chained ~control facts statement =
  let classical = alpha_equal statement Syntax.falsity_term in
  Option.map (fun (proof, excluded) ->
      if classical then Propositional_chaining.discharge_excluded excluded proof else proof)
    (Propositional_chaining.entails ~classical ~control facts statement)

(* Falsity from the hypotheses of a clause whose literals contradict each
   other propositionally once each node reads as its term, as a
   definitional clause of a connective or a proxy does: structural chaining
   over those hypotheses alone ([chained]), and failing that intuitionistic
   search over them, each equation among them also given reversed. Given a
   [target], a positive literal's atom, either proves the target from the
   hypotheses of the other literals instead.
   A rewrite may have ordered the arguments of an equation anywhere within
   a formula, such as within a conjunct, so when the clause as it stands
   has no proof, the search reads every equation within it in the term
   order and tries again. [rewrite] first rewrites each hypothesis and the
   target, as the word steps of an equivalence do. The [facts] are
   premises besides the hypotheses. *)
let propositional ?rewrite ?(facts = []) ~control ~context ~bound ~target what literals =
  let goal, sought = match target with
    | None -> falsity_goal ~context ~bound literals, "refuted"
    | Some statement -> literal_goal ~context ~bound statement (besides statement literals), "proved" in
  let goal = {goal with asl = goal.asl @ List.map (fun fact -> "", fact) facts} in
  (* The goal rewritten, and the proof of its statement from that of the
     rewritten statement. *)
  let goal, recover = match rewrite with
    | None -> goal, Fun.id
    | Some rewrite ->
        let asl = List.map (fun (name, fact) ->
            name, equality_modus_ponens (rewrite (conclusion fact)) fact) goal.asl in
        let equation = rewrite goal.w in
        {goal with asl; w = Syntax.right_side (conclusion equation)},
        equality_modus_ponens (Conversion.sym equation) in
  let search (goal : Tactics.goal) =
    match chained ~control (List.map snd goal.asl) goal.w with
    | Some proof -> Ok proof
    | None ->
        let reversed = List.filter_map (fun (_, fact) -> symmetric fact) goal.asl in
        match Iprover.iprover ~depth:propositional_depth ~control reversed goal with
        | [], justify -> Ok (justify [])
        | _ :: _, _ -> Error ""
        | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> Error (": " ^ message) in
  match search goal with
  | Ok proof -> recover proof
  | Error reason ->
      match Option.bind (in_order ~control goal) (fun (ordered, back) ->
          Result.to_option (Result.map back (search ordered))) with
      | Some proof -> recover proof
      | None -> refuse (Printf.sprintf "%s is not %s propositionally%s" what sought reason)

(* The connectives whose definitional clauses are propositional tautologies
   over the terms of their nodes. *)
let connective = function[@warning "-4"]
  | Operator.Truth | Operator.Falsity | Operator.Not | Operator.And | Operator.Or | Operator.Implies
  | Operator.Iff | Operator.Proxy -> true
  | _ -> false

(* The preparation of the comparison atoms of an arithmetic lemma's
   literals, and the position at which it reads the atom of each. Atoms are
   prepared with positions as identifiers. Distinct nodes may denote one
   kernel atom, as the comparison [x ≥ y] that the engine interns for the
   split of an equation denotes [y ≤ x]; that atom is prepared once, at the
   first of its positions, and read there for each. [read] gives the atom
   prepared for each kernel atom, itself by default. [what] names the
   lemma. *)
let prepare_atoms ?(read = fun atom -> atom) ~what ~arithmetic ~context ~bound extended literals =
  let term extended position = read (term extended position) in
  let positions = List.sort_uniq Int.compare (List.map (function
      | Engine.Positive at | Engine.Negative at -> index at) literals) in
  let first = List.fold_left (fun first position ->
      Atoms.update (term extended position) (function
          | None -> Some position
          | Some _ as held -> held) first) Atoms.empty positions in
  let atoms = List.sort (fun (left, _) (right, _) -> Int.compare left right)
      (List.map (fun (atom, position) -> position, atom) (Atoms.bindings first)) in
  match Linear_arithmetic.prepare_atoms arithmetic ~context ~bound atoms with
  | Error (Linear_arithmetic.Lacking_laws message) -> lacking ~what message
  | Error (Unsupported message) -> refuse (what ^ "'s atoms are not arithmetic: " ^ message)
  | Ok prepared -> prepared, (fun position -> Atoms.find (term extended position) first)

(* The atoms of an arithmetic lemma's literals that are read at the reals
   ([Linear_arithmetic.transported_atoms]), each with [⊢ A = A'], when one of
   them compares reals that have an integer cast: the engine reads the cast
   [c t] of an integer as [t], so a lemma may combine comparisons of both
   sorts, which [A'] reads all at the reals, a comparison [a ≤ b] of the
   integers as [c a ≤ c b], and each cast distributed. Otherwise none. *)
let carried_atoms ~what ~arithmetic ~context ~bound quotation extended literals =
  let positions = List.sort_uniq Int.compare (List.map (function
      | Engine.Positive at | Engine.Negative at -> index at) literals) in
  let real position = match[@warning "-4"] node extended position with
    | {Table.arguments = argument :: _; _} -> (node extended (index argument)).Table.sort = Sort.Real
    | _ -> false in
  match Smt_terms.reals quotation with
  | Some {Linear_arithmetic.cast = Some _; carrier = reals; _} when List.exists real positions ->
      let atoms = List.sort_uniq alpha_compare (List.map (term extended) positions) in
      (match Linear_arithmetic.transported_atoms arithmetic ~context ~bound reals atoms with
       | Some laws ->
           List.fold_left2 (fun carried atom law ->
               if alpha_equal atom (Syntax.right_side (conclusion law)) then carried else Atoms.add atom law carried)
             Atoms.empty atoms laws
       | None -> lacking ~what "the cast's laws of the order and of the ring operations are not all visible")
  | Some _ | None -> Atoms.empty

(* [proof] with each hypothesis of a carried atom's literal, [A'] or [¬A']
   for its reading [A'] by [⊢ A = A'] ([carried_atoms]), given by the one
   the literal's own atom [A] has. *)
let carried_back carried clause proof =
  let carry (literal : Clause.literal) proof =
    match Atoms.find_opt literal.atom carried with
    | None -> proof
    | Some law ->
        let read = Syntax.right_side (conclusion law) in
        let bridge =
          if literal.sign then
            let denied = Conversion.assumption (Syntax.make_negation literal.atom) in
            Logic.not_intro (Logic.discharge read
              (Logic.modus_ponens (Logic.not_elim denied)
                 (equality_modus_ponens (Conversion.sym law) (Conversion.assumption read))))
          else equality_modus_ponens law (Conversion.assumption literal.atom) in
        Conversion.cut_hypothesis bridge proof in
  List.fold_right carry clause proof

(* The reading of an atom among the [carried], and of a literal. *)
let reading carried atom = match Atoms.find_opt atom carried with
  | Some law -> Syntax.right_side (conclusion law)
  | None -> atom

let read_literal carried (literal : Clause.literal) = {literal with atom = reading carried literal.atom}

(* Falsity from a Farkas leaf on a clause: every weighted literal is the
   negation of a clause literal, over a comparison node. The kernel
   arithmetic replayer rebuilds each positive or complementary fact from
   the atoms' preparation ([prepare_atoms]) and combines them by the
   weights ([Linear_arithmetic.reconstruct_weights]). Where the target is
   the one atom the weights deny, it is proved as the sum of the others,
   with no complement. *)
let farkas ~arithmetic ~context ~bound ~limits ~target quotation extended clause weighted =
  let what = "a Farkas lemma" in
  let carried = carried_atoms ~what ~arithmetic ~context ~bound quotation extended (List.map snd weighted) in
  let read = reading carried in
  let prepared, read_at = prepare_atoms ~read ~what ~arithmetic ~context ~bound extended (List.map snd weighted) in
  let weights = List.map (fun (weight, literal) -> match literal with
      | Engine.Positive at -> weight, {Linear_arithmetic.positive = true; atom = read_at (index at)}
      | Engine.Negative at -> weight, {Linear_arithmetic.positive = false; atom = read_at (index at)})
      weighted in
  match Linear_arithmetic.reconstruct_weights ~limits ?target:(Option.map read target) prepared
          ~clause:(List.map (read_literal carried) clause) weights with
  | exception Linear_weights.Invalid_certificate message -> refuse ("a Farkas lemma does not replay: " ^ message)
  | exception Linear_arithmetic.Lacking_law message -> lacking ~what message
  | proof when Atoms.is_empty carried -> proof
  | proof ->
      (* A proved target is read back. *)
      let proof = carried_back carried clause proof in
      match Option.bind target (fun atom -> Atoms.find_opt atom carried) with
      | Some law when alpha_equal (conclusion proof) (Syntax.right_side (conclusion law)) ->
          equality_modus_ponens (Conversion.sym law) proof
      | Some _ | None -> proof

module Positivstellensatz = Engine.Algebra.LinearInequalities.Sparse.Positivstellensatz.Basic
module Nonlinear = SMT.Nonlinear.Certificate

(* Falsity from a degree-two certificate on a clause, over the hypotheses
   that the negations of its literals assert, in clause order
   (Logic.SMT.Nonlinear.Check): each weighted fact is derived in the kernel
   and the combination replayed ([Linear_arithmetic.reconstruct_products]).
   An affine form [r + e] over nodes is the term [e + Σ rₙ ⋅ n] at the
   carrier of the clause's comparisons. The definitions of product nodes
   need no fact: the term of a product node is the product of its factors'
   terms, which normalisation multiplies out. *)
let product ~arithmetic ~context ~bound ~limits quotation extended clause literals
    (certificate : (Graded_rational.natural, Graded_rational.rational) Positivstellensatz.product_certificate) =
  let prepared, _ =
    prepare_atoms ~what:"a product lemma" ~arithmetic ~context ~bound extended literals in
  let sort = match literals with
    | (Engine.Positive at | Engine.Negative at) :: _ ->
        (match (node extended (index at)).Table.arguments with
         | argument :: _ -> (node extended (index argument)).Table.sort
         | [] -> refuse "a product lemma's literal is not a comparison")
    | [] -> refuse "a product lemma has no literals" in
  let affine form constant =
    Smt_terms.affine quotation sort
      (List.map (fun (at, coefficient) -> coefficient, term extended (index at)) form) constant in
  let facts =
    List.map (fun (weight, k) -> weight, Linear_arithmetic.Hypothesis (index k))
      certificate.Positivstellensatz.linear_weights
    @ List.map (fun (weight, (i, j)) -> weight, Linear_arithmetic.Product (index i, index j))
      certificate.product_weights
    @ List.map (fun (form, (constant, (i, j))) ->
        Graded_rational.one, Linear_arithmetic.Multiple (affine form constant, index i, index j))
      certificate.equation_multiples
    @ List.map (fun (weight, (form, constant)) -> weight, Linear_arithmetic.Square (affine form constant))
      certificate.square_weights in
  try Linear_arithmetic.reconstruct_products ~limits prepared ~clause facts with
  | Linear_weights.Invalid_certificate message -> refuse ("a product lemma does not replay: " ^ message)
  | Linear_arithmetic.Lacking_law message -> lacking ~what:"a product lemma" message

(* The rank and name of a leaf's kind: the position of its constructor in
   the certificate type, and the constructor's name. *)
let leaf_kind = function
  | Basic.Congruence _ -> 0, "Congruence"
  | Basic.Farkas _ -> 1, "Farkas"
  | Basic.Integer _ -> 2, "Integer"
  | Basic.Product _ -> 3, "Product"
  | Basic.Array _ -> 4, "Array"
  | Basic.Datatype _ -> 5, "Datatype"
  | Basic.Blast _ -> 6, "Blast"
  | Basic.WordEquation -> 7, "WordEquation"
  | Basic.String _ -> 8, "String"
  | Basic.Instance _ -> 9, "Instance"
  | Basic.Rewrite _ -> 10, "Rewrite"
  | Basic.Skolem _ -> 11, "Skolem"

let leaf_counts certificate =
  let counts = Hashtbl.create 16 in
  let rec count = function
    | Basic.Refutation (_, _, _, proof) ->
        List.iter (function
            | LRAT.Lemma (_, _, leaf) ->
                let kind = leaf_kind leaf in
                Hashtbl.replace counts kind (1 + Option.value ~default:0 (Hashtbl.find_opt counts kind))
            | LRAT.Add _ | LRAT.Delete _ -> ()) proof
    | Basic.Cases (_, branches) -> cover branches
    | Basic.Symmetric (_, _, inner) -> count inner
  and cover = function
    | Basic.Covered -> ()
    | Basic.Branch (_, refutation, rest) -> count refutation; cover rest in
  count certificate;
  Hashtbl.fold (fun kind n counted -> (kind, n) :: counted) counts []
  |> List.sort (fun ((rank, _), _) ((other, _), _) -> Int.compare rank other)
  |> List.map (fun ((_, name), n) -> name, n)

(* Falsity from the denial of a definitional clause that the carrier's
   laws prove: the arithmetic method refutes the denied literals with the
   [facts] given and the laws it finds by their statements. [what] names
   the clause's kind.
   - For an axiomatised node, the laws the carrier registers for the
     operation: [d ⋅ (n div d) + n mod d = n], [0 < d ⇒ n mod d < d] and
     [0 < d ⇒ 0 ≤ n mod d] for a positive numeral [d], and the two cases
     of [|x|], which the omega test reads.
   - For the split of an equation [e : x = y] between arithmetic terms into
     its comparisons ([Logic.SMT.Preprocess.Tseitin]'s [equation_split]),
     whose clauses [¬e ∨ x ≤ y], [¬e ∨ x ≥ y] and [e ∨ ¬(x ≤ y) ∨ ¬(x ≥ y)]
     together state [x = y ⇔ x ≤ y ∧ y ≤ x], where [equation_split] does
     not replay the clause by instantiating them, the order laws:
     reflexivity, by which the method reads [x = y] as [x ≤ y] and
     [y ≤ x], and antisymmetry with totality, by which it splits [x ≠ y]
     into [x < y] or [y < x]. They hold at grade [I] where the order is
     decided.
   [arithmetic_proof] proves a statement other than falsity from the same
   hypotheses and facts, as the reductions of slices prove the bound of a
   length. *)
let arithmetic_proof ?(facts = []) ~what ~arithmetic ~context ~bound statement literals =
  let goal = literal_goal ~context ~bound statement literals in
  match Linear_arithmetic.arithmetic_method_tactic arithmetic (List.map snd goal.asl @ facts) goal with
  | [], justify -> justify []
  | _ :: _, _ -> refuse (what ^ " is not refuted by its carrier's laws")
  | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> refuse (what ^ " is not refuted: " ^ message)

let arithmetic_refutation ?facts ~what ~arithmetic ~context ~bound literals =
  arithmetic_proof ?facts ~what ~arithmetic ~context ~bound Syntax.falsity_term literals

(* Whether a node is a term of an arithmetic sort, as both arguments of an
   equation with a split are ([Logic.SMT.Preprocess.Tseitin]'s
   [split_nodes]). *)
let numeric = function[@warning "-4"]
  | Some {Table.sort = Sort.Integer | Sort.Real; _} -> true
  | Some _ | None -> false

(* The rows of an integer branch tree's root: the negations of the clause's
   literals, in clause order, each read from the prepared constraint of its
   atom at the position [read_at] gives, [form ≥ 0] or [form > 0]. Over a
   discrete carrier a strict row [form > 0] is [form - 1 ≥ 0], as the
   kernel replayer strengthens it. *)
let negated_row prepared ~read_at ~discrete literal =
  let at, positive = match literal with
    | Engine.Positive at -> read_at (index at), true
    | Engine.Negative at -> read_at (index at), false in
  let constraint_ = match List.assoc_opt at (Linear_arithmetic.prepared_constraints prepared) with
    | Some constraint_ -> constraint_
    | None -> refuse "an integer lemma names an atom its preparation does not read" in
  let row = if positive then
      {Linear_form.form = Linear_form.negate constraint_.Linear_form.form; strict = not constraint_.strict}
    else constraint_ in
  if discrete && row.strict then
    {Linear_form.form = Linear_form.add row.form (Linear_form.constant (Big_integer.neg Big_integer.one)); strict = false}
  else row

(* Falsity from an integer branch tree on a clause. The root hypotheses are
   the negated literals ([negated_row]); a split on [p] at [k] adds
   [k - p ≥ 0] below and [p - k - 1 ≥ 0] above, over the unknowns the
   preparation gives the terms of [p]; a leaf's rational weights are cleared
   to an integer combination of its branch's rows
   ([Linear_weights.of_weights]). The bounds and coefficients of splits are
   read under the same coefficient allowance as the weights
   ([Linear_weights.integer]). The kernel arithmetic replayer then
   rebuilds the tree ([Linear_arithmetic.reconstruct_integer_refutation]).
   A tree whose lemma compares reals with an integer cast is replayed at
   the reals, its atoms carried there ([carried_atoms]) and a split's term
   [t] of the integers read as its cast [c t].

   The engine numbers a leaf's hypotheses as the root rows and then one row
   per split on the leaf's path. The kernel replayer records both cases of
   a split before replaying either branch, so the two cases need distinct
   numbers: the split at depth [d] numbers its lower case [r + 2d] and its
   upper case [r + 2d + 1], for [r] root rows. A branch's rows hold its own
   case at its number and the trivial row [0 ≥ 0], which no weight cites, at
   the other case's. *)
let integer ~arithmetic ~context ~bound ~limits ~control quotation extended clause literals tree =
  let what = "an integer lemma" in
  let carried = carried_atoms ~what ~arithmetic ~context ~bound quotation extended literals in
  let prepared, read_at =
    prepare_atoms ~read:(reading carried) ~what ~arithmetic ~context ~bound extended literals in
  let discrete = Linear_arithmetic.prepared_discrete prepared in
  let unknowns = Linear_arithmetic.prepared_unknowns prepared in
  (* A split's term [t] of the integers is read at the reals, where the
     lemma compares them, as its cast [c t]. *)
  let cast = match Smt_terms.reals quotation with
    | Some {Linear_arithmetic.cast = Some cast; _} -> Some cast
    | Some _ | None -> None in
  let unknown node =
    let reading = term extended node in
    let cast_of cast =
      let integers, _ = Syntax.destruct_function_type (type_of cast) in
      if type_equal (type_of reading) integers then Some (make_application (cast, reading)) else None in
    let readings = reading :: Option.to_list (Option.bind cast cast_of) in
    match List.find_opt (fun (_, t) -> List.exists (alpha_equal t) readings) unknowns with
    | Some (unknown, _) -> Linear_form.Variable.of_int unknown
    | None -> refuse "an integer split names a term that no atom of its lemma reads" in
  let variables = Linear_arithmetic.prepared_variables prepared in
  let number = Linear_weights.integer ~control ~limits in
  let roots = List.length literals in
  let trivial = {Linear_form.form = Linear_form.constant Big_integer.zero; strict = false} in
  (* [path] holds, root first, whether the leaf lies above each split. *)
  let rec build rows path = function
    | Split.Leaf weights ->
        let number_of at =
          let at = index at in
          if at < roots then at
          else match List.nth_opt path (at - roots) with
            | Some upper -> roots + 2 * (at - roots) + Bool.to_int upper
            | None -> refuse "an integer leaf weights a hypothesis that its branch lacks" in
        Linear_weights.of_weights ~control ~limits ~variables ~inputs:(Array.of_list rows)
          (List.map (fun (weight, at) -> number_of at, weight) weights)
    | Split.Split (p, k, below, above) ->
        let k = number k in
        let form = Linear_form.make (List.map (fun (node, a) -> unknown (index node), number a) p)
            Big_integer.zero in
        let lower_number = roots + 2 * List.length path in
        let lower = {Linear_form.form = Linear_form.add (Linear_form.constant k) (Linear_form.negate form);
                     strict = false} in
        let upper = {Linear_form.form = Linear_form.add form (Linear_form.constant (Big_integer.sub (Big_integer.neg k) Big_integer.one));
                     strict = false} in
        Linear_certificate.Cases {form; bound = k; below = lower_number; above = lower_number + 1;
                                  if_below = build (rows @ [lower; trivial]) (path @ [false]) below;
                                  if_above = build (rows @ [trivial; upper]) (path @ [true]) above} in
  let refutation = build (List.map (negated_row prepared ~read_at ~discrete) literals) [] tree in
  match Linear_arithmetic.reconstruct_integer_refutation prepared ~clause:(List.map (read_literal carried) clause)
          refutation with
  | proof -> carried_back carried clause proof
  | exception Linear_weights.Invalid_certificate message ->
      refuse ("an integer branch tree does not replay: " ^ message)
  | exception Linear_arithmetic.Lacking_law message -> lacking ~what message

(* A clause hypothesis, or its symmetric form ([symmetric]), whose
   statement is the one given. *)
let given clause statement =
  List.find_map (fun literal ->
      let fact = Conversion.assumption (Clause.hypothesis literal) in
      if alpha_equal (conclusion fact) statement then Some fact
      else Option.bind (symmetric fact) (fun reversed ->
          if alpha_equal (conclusion reversed) statement then Some reversed else None)) clause

(* Falsity from a proof of a statement that a clause hypothesis denies, in
   either orientation, or the proof itself, oriented, when it proves the
   [target]. *)
let contradict ~target what clause proof =
  match Option.bind target (fun statement -> orient statement proof) with
  | Some proved -> proved
  | None ->
      match given clause (Syntax.make_negation (conclusion proof)) with
      | Some denial -> Logic.modus_ponens (Logic.not_elim denial) proof
      | None -> refuse (what ^ "'s conclusion is not denied by its clause")

(* Falsity from the instantiated law of a read lemma, an equation under
   any guards: each guard and the denial of the equation are hypotheses of
   the clause, in whichever orientation the law states them. *)
let read_law ~target clause law =
  let rec discharge proof =
    let statement = conclusion proof in
    if Syntax.is_implication statement then
      match given clause (fst (Syntax.destruct_implication statement)) with
      | Some guard -> discharge (Logic.modus_ponens proof guard)
      | None -> refuse "a read lemma's guard is not a hypothesis of its clause"
    else proof in
  contradict ~target "a read lemma" clause (discharge law)

(* Falsity from the hypotheses of a clause of the split of an equation
   [e : x = y] between arithmetic terms into its comparisons
   ([Logic.SMT.Preprocess.Tseitin]'s [equation_split]), by the order laws
   of its carrier, or the clause's positive literal where that is the
   [target]: for [¬e ∨ x ≤ y] and [¬e ∨ y ≤ x], the hypothesis [e]
   rewrites the reflexivity [x ≤ x] or [y ≤ y] to the comparison, and for
   [e ∨ ¬(x ≤ y) ∨ ¬(y ≤ x)], antisymmetry gives [e] from the hypotheses
   of the comparisons. [orders] gives the order laws of a carrier. [None]
   where the carrier has none, or the clause is not of these shapes at its
   order. *)
let equation_split ~target ~orders clause =
  let close proof = contradict ~target "the split of an arithmetic equation" clause proof in
  match List.filter (fun {Clause.atom; _} -> Syntax.is_equation atom) clause with
  | [{Clause.sign = positive; atom = e}] ->
      let x, y = Syntax.destruct_equation e in
      Option.bind (orders (type_of x)) (fun (laws : Linear_arithmetic.order_laws) ->
          let at_most a b = Syntax.make_applications (laws.at_most, [a; b]) in
          match clause, positive with
          | [_; _], false ->
              let rewritten a equal = equality_modus_ponens
                  (Conversion.apply_to_term (make_application (laws.at_most, a)) equal) (laws.reflexive a) in
              let equal = Conversion.assumption e in
              List.find_map (fun {Clause.sign; atom} ->
                  if not sign then None
                  else if alpha_equal atom (at_most x y) then Some (close (rewritten x equal))
                  else if alpha_equal atom (at_most y x) then Some (close (rewritten y (Conversion.sym equal)))
                  else None) clause
          | [_; _; _], true ->
              Option.bind (given clause (at_most x y)) (fun below ->
                  Option.map (fun above ->
                      close (Logic.modus_ponens (Logic.modus_ponens (laws.antisymmetric x y) below) above))
                    (given clause (at_most y x)))
          | _ -> None)
  | _ -> None

(* The array and index of a read node. *)
let select_of extended r = match[@warning "-4"] node extended r with
  | {Table.operator = Operator.Select; arguments = [a; j]; _} -> Some (index a, index j)
  | _ -> None

(* The read [select(a, j)] in a positive equality literal of the clause
   whose other side passes [other]. *)
let read_literal extended literals a j other =
  let reads r = select_of extended r = Some (a, j) in
  List.find_map (function
      | Engine.Positive at ->
          (match equality extended (index at) with
           | Some (x, y) when reads x && other y -> Some x
           | Some (x, y) when reads y && other x -> Some y
           | Some _ | None -> None)
      | Engine.Negative _ -> None) literals

(* Falsity from a read lemma, by the law of the arrays descriptor of the
   carrier of its store or constant array ([Array_solver]) instantiated at
   the read that its clause equates ([read_law]):
   - [ReadSame s], [select(s, i) = v] for [s = store(a, i, v)], by
     [read_same];
   - [ReadOther s j], [i = j] or [select(s, j) = select(a, j)], by
     [read_other] under its guard;
   - [ReadConstant c j], [select(c, j) = v] for [c = const(v)], by
     [read_constant] for the constant role, or by beta-reduction when the
     constant array is an abstraction.
   - [Extensional a b k w], [a = b] or [¬(select(a, k) = select(b, k))],
     by the assumption [a k = b k ⇒ a = b] that the witness [k] is
     declared with ([extensionality]). *)
let array_lemma ~control ~target quotation extended literals clause lemma =
  let descriptor at = match Smt_terms.array quotation (type_of (term extended at)) with
    | Some descriptor -> descriptor
    | None -> refuse "a read lemma's array has no arrays descriptor" in
  let read a j other = match read_literal extended literals a j other with
    | Some r -> term extended r
    | None -> refuse "a read lemma's clause equates no read of its array" in
  let store s = match[@warning "-4"] node extended s with
    | {Table.operator = Operator.Store; arguments = [a; i; v]; _} -> index a, index i, index v
    | _ -> refuse "a read lemma names a node that is not a store" in
  match lemma with
  | Engine.ReadSame s ->
      let s = index s in
      let _, i, v = store s in
      read_law ~target clause (Array_solver.read_same ~control (descriptor s) (read s i (Int.equal v)))
  | Engine.ReadOther (s, j) ->
      let s = index s and j = index j in
      let a, _, _ = store s in
      read_law ~target clause (Array_solver.read_other ~control (descriptor s)
                         (read s j (fun r -> select_of extended r = Some (a, j))))
  | Engine.ReadConstant (c, j) ->
      let c = index c and j = index j in
      let v = match[@warning "-4"] node extended c with
        | {Table.operator = Operator.ConstantArray _; arguments = [v]; _} -> index v
        | _ -> refuse "a read lemma names a node that is not a constant array" in
      let r = read c j (Int.equal v) in
      (match term extended c with
       | Abstraction _ -> read_law ~target clause (Conversion.beta_conversion r)
       | Variable _ | Constant _ | Application _ ->
           read_law ~target clause (Array_solver.read_constant ~control (descriptor c) r))
  | Engine.Extensional (a, b, k, _) ->
      (* [a = b] from the declared assumption [a k = b k ⇒ a = b] of the
         witness [k] ([extensionality]) and the clause's [a k = b k]. *)
      let a = term extended (index a) and b = term extended (index b) and k = term extended (index k) in
      let reads = Syntax.make_equation (make_application (a, k), make_application (b, k)) in
      let assumption = Conversion.assumption (Syntax.make_implication (reads, Syntax.make_equation (a, b))) in
      (match given clause reads with
       | Some read -> contradict ~target "an extensionality lemma" clause (Logic.modus_ponens assumption read)
       | None -> refuse "an extensionality lemma's clause does not equate its reads at its witness")

(* A registered law of a datatype at the arguments given, whose left side is
   exactly the statement given; none when no law has that instance. *)
let law_at laws statement arguments =
  List.find_map (fun law ->
      match Logic.specialise_matching_list arguments law with
      | instance when Syntax.is_equation (conclusion instance)
                      && alpha_equal (Syntax.left_side (conclusion instance)) statement -> Some instance
      | _ -> None
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) laws

(* The construction at a position: the instance of its constructor, the
   constructor's place among the instance's, and the terms of its
   arguments. *)
let construction quotation extended at =
  match[@warning "-4"] node extended at with
  | {Table.operator = Operator.Constructor c; arguments; _} ->
      Option.map (fun (instance, place) -> instance, place, List.map (fun a -> term extended (index a)) arguments)
        (Smt_terms.constructor quotation (index c))
  | _ -> None

(* [⊢ case fs (c args) = b] for an application of a datatype's eliminator to
   its branches and a construction: the eliminator's equation at the
   construction, and the branch applied to the arguments reduced. *)
let eliminate (datatype : Datatype_registry.t) application =
  let _, arguments = Syntax.strip_applications application in
  match List.rev arguments with
  | [] -> None
  | value :: reversed ->
      let _, fields = Syntax.strip_applications value in
      Option.map (fun law ->
          let branch = Syntax.right_side (conclusion law) in
          if List.is_empty fields then law else transitivity law (Conversion.list_beta_conversion branch))
        (law_at datatype.eliminator.equations application (List.rev reversed @ fields))

(* [⊢ f (c args) = a] for a selector [f] applied to a construction, by the
   selector's definition [f = λt. case fs t] at its instance and the
   eliminator's equation. *)
let project ~signature (datatype : Datatype_registry.t) application =
  match application with
  | Application (Constant (symbol, ty), value, _) ->
      Option.bind (Kernel.definition signature symbol.name) (fun definition ->
          let generic = Syntax.left_side (conclusion definition) in
          match Matching.match_type (type_of generic) ty [] with
          | exception Matching.Match_miss _ -> None
          | types ->
              let definition = instantiate_type_variables types definition in
              let applied = application_congruence definition (Conversion.reflexive value) in
              let opened = match Syntax.right_side (conclusion definition) with
                | Abstraction _ ->
                    transitivity applied (Conversion.beta_conversion (Syntax.right_side (conclusion applied)))
                | Variable _ | Constant _ | Application _ -> applied in
              Option.map (transitivity opened) (eliminate datatype (Syntax.right_side (conclusion opened))))
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(* The disjuncts of a right-nested disjunction of [n] parts. *)
let rec disjuncts n statement =
  if n <= 1 then [statement]
  else let first, rest = Syntax.destruct_disjunction statement in first :: disjuncts (n - 1) rest

(* Falsity from the cases of a value: the datatype's cases law at [value],
   each case [value = c xs] at fresh witnesses refuted by [refute]. Given a
   [target], each case proves it instead, falsity by ex falso ([agree]). *)
let by_cases ~avoid ~target (instance : Smt_terms.instance) value refute =
  let cases = Logic.specialise_matching value instance.datatype.cases in
  let parts = disjuncts (Array.length instance.constructors) (conclusion cases) in
  Logic.disj_elim parts cases (fun place case ->
      let arity = List.length (snd instance.constructors.(place)) in
      if arity = 0 then agree ~target (refute place [] case)
      else Logic.choose_chain_fresh avoid arity case (fun fields case -> agree ~target (refute place fields case))) 0

(* The tester node of a constructor at a value among the literals of a
   clause, with the literal's sign. *)
let tester_literal extended literals c value =
  List.find_map (fun literal ->
      let sign, at = match literal with Engine.Positive at -> true, at | Engine.Negative at -> false, at in
      match[@warning "-4"] node extended (index at) with
      | {Table.operator = Operator.Tester d; arguments = [v]; _} when index d = c && index v = value ->
          Some (sign, index at)
      | _ -> None) literals

(* [⊢ test (c xs) = ⊤] or [⊥] for a tester term at a value, given
   [⊢ value = c xs], by congruence and the eliminator's equation. *)
let evaluate_test (instance : Smt_terms.instance) tester equation =
  let head, _ = Syntax.destruct_application tester in
  let moved = application_congruence (Conversion.reflexive head) equation in
  match eliminate instance.datatype (Syntax.right_side (conclusion moved)) with
  | Some law -> transitivity moved law
  | None -> refuse "a tester's eliminator has no equation at the construction"

(* Falsity from a tester's value, ⊤ or ⊥, against the clause literal on it. *)
let test_value ~target what clause tester law =
  let value = Syntax.right_side (conclusion law) in
  if alpha_equal value Syntax.truth_term then contradict ~target what clause (Logic.from_equals_truth law)
  else if alpha_equal value Syntax.falsity_term then
    match given clause tester with
    | Some asserted -> equality_modus_ponens law asserted
    | None -> refuse (what ^ "'s tester is not asserted by its clause")
  else refuse (what ^ "'s tester does not reduce to truth or falsity")

(* [⊢ b xs↓ = g] for the branch [b] of the constructor [c] at a place,
   [g] its reading at the value [v] ([Smt_terms.definitions]) and
   [⊢ v = c xs] the case: each selector [f] of [c]'s fields agrees with its
   field at the construction, [f v = f (c xs) = x] ([project]), so [b]
   applied to the selections is [b] applied to [xs], both beta-reduced. *)
let reading ~signature quotation (instance : Smt_terms.instance) branch place case =
  match Smt_terms.field_selectors quotation instance place with
  | Some (_ :: _ as selectors) ->
      let selection selector =
        let moved = application_congruence (Conversion.reflexive selector) case in
        match project ~signature instance.datatype (Syntax.right_side (conclusion moved)) with
        | Some law -> transitivity moved law
        | None -> refuse "a case analysis's selector has no equation at a construction" in
      let applied = List.fold_left application_congruence (Conversion.reflexive branch)
          (List.map selection selectors) in
      let reduced side = Conversion.list_beta_conversion (side (conclusion applied)) in
      transitivity (Conversion.sym (reduced Syntax.right_side))
        (transitivity (Conversion.sym applied) (reduced Syntax.left_side))
  | Some [] | None -> refuse "a case analysis's branch has fields without selectors"

(* [⊢ t = g] for the case analysis [t] in the case [⊢ v = c xs] of its
   value [v], [c] the constructor at a place: the eliminator's equation
   gives [t]'s branch at [c xs], which is [g] or else that branch's reading
   [g] at [v] ([reading]). *)
let branch_at ~signature quotation instance analysis goal place case =
  let chosen = evaluate_test instance analysis case in
  if alpha_equal (Syntax.right_side (conclusion chosen)) goal then chosen
  else
    let _, arguments = Syntax.strip_applications analysis in
    let read = reading ~signature quotation instance (List.nth arguments place) place case in
    if alpha_equal (Syntax.right_side (conclusion read)) goal then transitivity chosen read
    else refuse "a case analysis's branch is neither its definition's side nor that branch's reading"

(* The theorem of a definition at a position ([Smt_terms.definitions]) of
   a case analysis [t] on a value [v], [t = r] or [c ⇒ t = r] for a tester
   [c] at [v], by the cases law at [v] with witnesses that avoid the goal's
   context and the definition: in each case [t]'s branch there is [r]
   ([branch_at]), or [c] reduces to [⊥], at grade I. *)
let case_definition ~signature ~context quotation (instance : Smt_terms.instance) position =
  let statement = Smt_terms.term quotation position in
  let test, equation = if Syntax.is_implication statement then
      let test, equation = Syntax.destruct_implication statement in Some test, equation
    else None, statement in
  let t = Syntax.left_side equation and r = Syntax.right_side equation in
  match List.rev (snd (Syntax.strip_applications t)) with
  | value :: _ ->
      by_cases ~avoid:(context @ free_variables statement) ~target:(Some statement) instance value
        (fun place _ case ->
           match test with
           | None -> branch_at ~signature quotation instance t r place case
           | Some test ->
               let tested = evaluate_test instance test case in
               Logic.discharge test
                 (if alpha_equal (Syntax.right_side (conclusion tested)) Syntax.truth_term then
                    branch_at ~signature quotation instance t r place case
                  else Logic.contradiction equation
                      (Logic.modus_ponens (Logic.not_elim (Logic.from_equals_falsity tested))
                         (Conversion.assumption test))))
  | [] -> refuse "a definition defines no case analysis"

(* The instance and the value of a condition node that is the tester of
   the first constructor of an instance of two constructors without fields
   at the value ([Smt_terms.conditional_instance]), as quotation writes the
   condition of a conditional. *)
let conditional_tester quotation = function[@warning "-4"]
  | Some {Table.operator = Operator.Tester c; arguments = [value]; _} ->
      (match Smt_terms.constructor quotation (index c) with
       | Some (instance, 0) when Smt_terms.conditional_instance instance -> Some (instance, index value)
       | Some _ | None -> None)
  | _ -> None

let conditional_condition quotation condition = Option.is_some (conditional_tester quotation condition)

(* Falsity from the hypotheses of a definitional clause of the conditional
   [t] at a position, the case analysis [e x y v] whose condition is the
   tester [c] of the first constructor at [v] ([conditional_tester]), or
   the clause's [target]: by the cases law at [v], in each case [v = cⱼ]
   the eliminator's equation gives [c = ⊤] and [t = x] at the first
   constructor, [c = ⊥] and [t = y] at the second ([evaluate_test]), and
   these, with the clause's hypotheses, are contradictory propositionally,
   whether the conditional is a term, whose clauses are [¬c ∨ t = x] and
   [c ∨ t = y], or a formula, whose clauses are those of its equivalence
   with [(c ⇒ x) ∧ (¬c ⇒ y)]; at grade I. *)
let conditional_definition ~control ~context ~bound ~target quotation extended at clause =
  let conditional = node extended at in
  match[@warning "-4"] conditional with
  | {Table.operator = Operator.IfThenElse; arguments = [condition; _; _]; _} ->
      (match conditional_tester quotation (Some (node extended (index condition))) with
       | None -> refuse "a conditional's condition is not the tester that quotation writes"
       | Some (instance, value) ->
           let analysis = term extended at and test = term extended (index condition) in
           by_cases ~avoid:context ~target instance (term extended value) (fun _ _ case ->
               let tested = evaluate_test instance test case in
               let decided = if alpha_equal (Syntax.right_side (conclusion tested)) Syntax.truth_term
                 then Logic.from_equals_truth tested else Logic.from_equals_falsity tested in
               propositional ~facts:[decided; evaluate_test instance analysis case] ~control ~context ~bound
                 ~target "a conditional's definitional clause" clause))
  | _ -> refuse "a conditional's definitional clause names no conditional"

(* The theorem of a definition at a position ([Smt_terms.definitions]) of
   an application [t] of a function by pattern matching on its argument [v]
   at [column] by its case form [e b₁ … bₘ v], [t = e b₁ … bₘ v], by the
   cases law at [v] with witnesses that avoid the goal's context and the
   definition: in each case [v = cⱼ xs], [t] with [cⱼ xs] at [column] is
   [bⱼ]'s body at [xs] by the function's own equation for [cⱼ], and so is
   the case form, by the eliminator's equation at the construction, at
   grade I. Another argument equal to [v] is left as it is, as [bⱼ] has
   it. *)
let equations_definition ~context quotation (instance : Smt_terms.instance) column position =
  let statement = Smt_terms.term quotation position in
  let t = Syntax.left_side statement and r = Syntax.right_side statement in
  let head, arguments = Syntax.strip_applications t in
  let equations = match head with
    | Constant (symbol, _) -> List.concat_map Logic.conjuncts (Smt_terms.function_equations quotation symbol.name)
    | Variable _ | Application _ | Abstraction _ -> refuse "a case form does not apply a function" in
  match Syntax.strip_applications r with
  | _, (_ :: _ as analysed) ->
      let value = List.nth analysed (List.length analysed - 1) in
      if column >= List.length arguments || not (alpha_equal (List.nth arguments column) value) then
        refuse "a case form analyses no argument of its function at its column";
      by_cases ~avoid:(context @ free_variables statement) ~target:(Some statement) instance value
        (fun _ _ case ->
           let moved = List.fold_left (fun law (place, argument) ->
               application_congruence law (if place = column then case else Conversion.reflexive argument))
               (Conversion.reflexive head) (List.mapi (fun place argument -> place, argument) arguments) in
           let constructed = Syntax.right_side (conclusion moved) in
           let computed = match List.find_map (fun equation ->
               match Rewrite.top_rewrite_conversion (Rewrite.types_apart_from [constructed] equation) constructed with
               | law -> Some law
               | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _ | Matching.Match_miss _) -> None) equations with
             | Some law -> law
             | None -> refuse "no equation of a function computes it at a construction" in
           let operator, _ = Syntax.destruct_application r in
           let constructed_form = application_congruence (Conversion.reflexive operator) case in
           let branch = match eliminate instance.datatype (Syntax.right_side (conclusion constructed_form)) with
             | Some law -> law
             | None -> refuse "a case form's eliminator has no equation at the construction" in
           let left = transitivity moved computed and right = transitivity constructed_form branch in
           if alpha_equal (Syntax.right_side (conclusion left)) (Syntax.right_side (conclusion right))
           then transitivity left (Conversion.sym right)
           else refuse "a function's equation and its case form disagree at a construction")
  | _, [] -> refuse "a case form analyses no value"

(* [⊢ t = t'] for [t'] the term [t] with each redex at the head of its
   spine reduced in turn, by β-conversion and application congruence. *)
let rec head_beta_conversion term =
  match term with
  | Application (f, x, _) ->
      let inner = application_congruence (head_beta_conversion f) (Conversion.reflexive x) in
      (match Syntax.right_side (conclusion inner) with
       | Application (Abstraction _, _, _) as redex ->
           let step = Conversion.beta_conversion redex in
           transitivity inner (transitivity step (head_beta_conversion (Syntax.right_side (conclusion step))))
       | Variable _ | Constant _ | Application _ | Abstraction _ -> inner)
  | Variable _ | Constant _ | Abstraction _ -> Conversion.reflexive term

(* The theorem of an unfolding at a position ([Smt_terms.definitions]),
   [c a₁ … aₙ = r]: the kernel's definition [c = λx₁ … xₖ. b] at [c]'s
   type in the application, applied to each argument by congruence, its
   head redexes reduced ([head_beta_conversion]). *)
let unfolding_definition ~signature quotation position =
  let statement = Smt_terms.term quotation position in
  match Syntax.strip_applications (Syntax.left_side statement) with
  | Constant (symbol, ty), arguments ->
      let definition = match Kernel.definition signature symbol.name with
        | Some definition -> definition
        | None -> refuse "an unfolded constant has no definition" in
      let types = match Matching.match_type (type_of (Syntax.left_side (conclusion definition))) ty [] with
        | types -> types
        | exception Matching.Match_miss _ -> refuse "an unfolded constant is not an instance of its definition" in
      let applied = List.fold_left (fun law argument -> application_congruence law (Conversion.reflexive argument))
          (instantiate_type_variables types definition) arguments in
      let unfolded = transitivity applied (head_beta_conversion (Syntax.right_side (conclusion applied))) in
      if alpha_equal (conclusion unfolded) statement then unfolded
      else refuse "an unfolding is not its constant's definition at its arguments"
  | (Variable _ | Application _ | Abstraction _), _ -> refuse "an unfolding does not apply a constant"

(* The theorem of a cited fact's instance at a position
   ([Smt_terms.definitions]): the fact's theorem, asserted at its atom,
   specialised at the witnesses. *)
let cited_definition assertions quotation ~fact ~witnesses position =
  match List.assoc_opt fact assertions with
  | None -> refuse "a cited definition's fact is not asserted"
  | Some theorem ->
      let instance = Logic.specialise_list witnesses theorem in
      if alpha_equal (conclusion instance) (Smt_terms.term quotation position) then instance
      else refuse "a cited definition is not its fact's instance at its witnesses"

(* [⊢ R s' s] for a cycle step from a construction [s] to a part [p] of
   its value, given the next source [s'] that the clause equates with [p]:
   the subterm relation's equation at [s] holds of [p] by [member], a proof
   of one of its disjuncts, and the clause's hypothesis [p = s'] carries it
   to [s'], unless they are one term. *)
let subterm_step (subterm : Datatype_registry.subterm) clause source arguments part member next =
  let law = List.find_map (fun equation ->
      match Logic.specialise_matching_list (part :: arguments) equation with
      | instance when Syntax.is_equation (conclusion instance) ->
          let _, read = Syntax.strip_applications (Syntax.left_side (conclusion instance)) in
          (match read with
           | [y; s] when alpha_equal y part && alpha_equal s source -> Some instance
           | _ -> None)
      | _ -> None
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) subterm.equations in
  let law = match law with
    | Some law -> law
    | None -> refuse "an acyclicity step's construction has no subterm equation" in
  let parts = Syntax.strip_disjunctions (Syntax.right_side (conclusion law)) in
  let at = match List.find_index (alpha_equal (conclusion member)) parts with
    | Some at -> at
    | None -> refuse "an acyclicity step leaves its datatype through a field that is no subterm" in
  let related = equality_modus_ponens (Conversion.sym law) (Logic.disj_inject parts at member) in
  if alpha_equal part next then related
  else match given clause (Syntax.make_equation (part, next)) with
    | Some moved ->
        let relation, _ = Syntax.destruct_application (conclusion related) in
        let relation, _ = Syntax.destruct_application relation in
        let congruence = application_congruence (application_congruence (Conversion.reflexive relation) moved)
            (Conversion.reflexive source) in
        equality_modus_ponens congruence related
    | None -> refuse "an acyclicity lemma's clause does not equate a part with the next source"

(* [⊢ ∀P. (∀x. (∀y. R y x ⇒ P y) ⇒ P x) ⇒ ∀x. P x] from [⊢ well_founded R],
   by the definition of its head at its instance. *)
let induction_of ~signature founded =
  let head, relation = Syntax.destruct_application (conclusion founded) in
  match head with
  | Constant (symbol, ty) ->
      (match Kernel.definition signature symbol.name with
       | None -> refuse "a subterm relation's well-foundedness has no definition"
       | Some definition ->
           let types = Matching.match_type (type_of (Syntax.left_side (conclusion definition))) ty [] in
           let applied = application_congruence (instantiate_type_variables types definition)
               (Conversion.reflexive relation) in
           let opened = transitivity applied (Conversion.beta_conversion (Syntax.right_side (conclusion applied))) in
           equality_modus_ponens opened founded)
  | Variable _ | Application _ | Abstraction _ -> refuse "a subterm relation's well-foundedness is not a definition"

(* Falsity from a cycle of relations [R s₁ s₀, R s₂ s₁, …, R s₀ sₗ₋₁]
   between the sources, by well-founded induction at
   [P x = ¬(x = s₀ ∨ … ∨ x = sₗ₋₁)]: a source's successor is a source, so
   no source satisfies [P], yet every value does. *)
let no_cycle ~avoid induction sources related =
  let count = List.length sources in
  let ty = type_of (List.hd sources) in
  let on value = List.map (fun source -> Syntax.make_equation (value, source)) sources in
  let z = variant (avoid @ sources) (make_variable ("z", ty)) in
  let predicate = make_abstraction (z, Syntax.make_negation (Syntax.make_disjunctions (on z))) in
  let instance = Logic.specialise predicate induction in
  let step, _ = Syntax.destruct_implication (conclusion instance) in
  let x = variant (z :: avoid @ sources) (make_variable ("x", ty)) in
  let body = conclusion (Logic.specialise x (Conversion.assumption step)) in
  let below, goal = Syntax.destruct_implication body in
  (* [⊢ ¬(on v)] from [⊢ P v], a redex of the predicate. *)
  let opened proof = equality_modus_ponens (Conversion.beta_conversion (conclusion proof)) proof in
  let member value at = Logic.disj_inject (on value) at (Conversion.reflexive value) in
  let off =
    let membership = Syntax.make_disjunctions (on x) in
    Logic.not_intro (Logic.discharge membership
      (Logic.disj_elim (on x) (Conversion.assumption membership) (fun at equation ->
           let next = List.nth sources ((at + 1) mod count) in
           let relation = List.nth related at in
           let moved = equality_modus_ponens
               (application_congruence (Conversion.reflexive (fst (Syntax.destruct_application (conclusion relation))))
                  (Conversion.sym equation)) relation in
           let successor = opened (Logic.modus_ponens (Logic.specialise next (Conversion.assumption below)) moved) in
           Logic.modus_ponens (Logic.not_elim successor) (member next ((at + 1) mod count))) 0)) in
  let proved = equality_modus_ponens (Conversion.sym (Conversion.beta_conversion goal)) off in
  let everywhere = Logic.modus_ponens instance (Logic.generalise x (Logic.discharge below proved)) in
  let first = List.hd sources in
  Logic.modus_ponens (Logic.not_elim (opened (Logic.specialise first everywhere))) (member first 0)

(* [⊢ ∃i. r = x i] for a read [r = select(a, j)] of an array [a] that the
   clause equates with the field [x] of a construction, or that is [x]
   itself: [r] is [a j], so [x j] by congruence, with the witness [j]. This
   is the membership of a value stored in a function-space field. *)
let read_member clause extended field read =
  let array, at = match select_of extended read with
    | Some (array, at) -> term extended array, term extended at
    | None -> refuse "an acyclicity read step names a node that is not a read" in
  let value = term extended read in
  if not (alpha_equal value (make_application (array, at))) then
    refuse "an acyclicity read step's node does not denote its array's application";
  let same = if alpha_equal array field then Some (Conversion.reflexive field)
    else given clause (Syntax.make_equation (array, field)) in
  match same with
  | Some same ->
      let ty = fst (Syntax.destruct_function_type (type_of field)) in
      let i = variant (free_variables value @ free_variables field) (make_variable ("i", ty)) in
      let stored = Syntax.make_exists (i, Syntax.make_equation (value, make_application (field, i))) in
      value, Logic.exists stored at (application_congruence same (Conversion.reflexive at))
  | None -> refuse "an acyclicity lemma's clause does not equate a field with the array it reads"

(* The group of the instances of a cycle's constructions, when each is a
   sort of one group declared together, all at one instance of the group's
   parameters: the group, the instantiation of its parameters, and its
   sorts at that instance in declared order. *)
let cycle_group (instances : Smt_terms.instance list) =
  match instances with
  | [] -> None
  | first :: _ ->
      Option.bind first.datatype.group (fun (group : Datatype_registry.group) ->
          match Matching.match_type (List.nth group.sorts group.sort) first.ty [] with
          | exception Matching.Match_miss _ -> None
          | types ->
              let sorts = List.map (substitute_types types) group.sorts in
              let member (instance : Smt_terms.instance) = match instance.datatype.group with
                | Some (other : Datatype_registry.group) ->
                    alpha_equal (conclusion other.mutual_induct) (conclusion group.mutual_induct)
                    && type_equal (List.nth sorts other.sort) instance.ty
                | None -> false in
              if List.for_all member instances then Some (group, types, sorts) else None)

(* Falsity from a cycle through the constructions of the sorts of one group
   ([cycle_group]), each step a field [k] of a source [c ys], its part
   [y_k], and the next source, by the group's joint induction at
   [P z = ¬(z = s₁ ∨ … ∨ z = sⱼ)] for each sort, over the sources [sᵢ] of
   that sort, or [P z = ⊤] for a sort with none. In the induction's step for
   a constructor [c'], a construction [c' xs] equal to a source [c ys] is
   refuted by the distinctness of [c'] and [c] when they differ, and
   otherwise by injectivity, which makes [x_k] the part, so the next source
   by the clause, as the step's hypothesis [P x_k] denies. Every value of a
   sort then satisfies its [P], yet the first source does not. *)
let mutual_cycle ~avoid clause (group : Datatype_registry.group) types sorts steps =
  let count = List.length steps in
  let linked = List.mapi (fun at (instance, source, arguments, k, part) ->
      let _, next, _, _, _ = List.nth steps ((at + 1) mod count) in
      instance, source, arguments, k, part, next) steps in
  let of_sort ty =
    List.filter (fun ((instance : Smt_terms.instance), _, _, _, _, _) -> type_equal instance.ty ty) linked in
  let on value =
    List.map (fun (_, source, _, _, _, _) -> Syntax.make_equation (value, source)) (of_sort (type_of value)) in
  let fixed = avoid @ List.concat_map (fun (_, source, _, _, part, _) -> [source; part]) linked in
  let predicate ty =
    let z = variant fixed (make_variable ("z", ty)) in
    make_abstraction (z, match on z with
      | [] -> Syntax.truth_term
      | equations -> Syntax.make_negation (Syntax.make_disjunctions equations)) in
  let induction =
    Logic.specialise_list (List.map predicate sorts) (instantiate_type_variables types group.mutual_induct) in
  let premise, _ = Syntax.destruct_implication (conclusion induction) in
  (* [⊢ φ] from [⊢ P v], a redex of a predicate. *)
  let opened proof = equality_modus_ponens (Conversion.beta_conversion (conclusion proof)) proof in
  (* Falsity from [⊢ value = source], for a construction [value] whose
     recursive arguments have the hypotheses [P x] of the step. *)
  let refute hypotheses value ((instance : Smt_terms.instance), source, arguments, k, part, next) equation =
    let head, fields = Syntax.strip_applications value in
    if not (alpha_equal head (fst (Syntax.strip_applications source))) then
      match law_at (Datatype_registry.distinct instance.datatype) (conclusion equation) (fields @ arguments) with
      | Some law -> equality_modus_ponens law equation
      | None -> refuse "an acyclicity lemma's constructors have no distinctness law"
    else
      match law_at instance.datatype.injective (conclusion equation) (fields @ arguments), List.nth_opt fields k with
      | None, _ -> refuse "an acyclicity lemma's constructor has no injectivity law"
      | _, None -> refuse "an acyclicity step names a field its constructor lacks"
      | Some law, Some field ->
          let parts = Logic.conj_parts (List.length fields) (equality_modus_ponens law equation) in
          let stated = Syntax.make_equation (field, part) in
          let equal = match List.find_opt (fun proof -> alpha_equal (conclusion proof) stated) parts with
            | Some proof -> proof
            | None -> refuse "an acyclicity step's field has no conjunct in its constructor's injectivity law" in
          let reaches = if alpha_equal part next then equal
            else match given clause (Syntax.make_equation (part, next)) with
              | Some moved -> transitivity equal moved
              | None -> refuse "an acyclicity lemma's clause does not equate a part with the next source" in
          let denial = match List.find_opt (fun hypothesis -> match conclusion hypothesis with
              | Application (_, argument, _) -> alpha_equal argument field
              | Variable _ | Constant _ | Abstraction _ -> false) hypotheses with
            | Some hypothesis -> opened hypothesis
            | None -> refuse "an acyclicity step's field is no recursive argument of its group" in
          let options = on field in
          match List.find_index (alpha_equal (conclusion reaches)) options with
          | Some at -> Logic.modus_ponens (Logic.not_elim denial) (Logic.disj_inject options at reaches)
          | None -> refuse "an acyclicity step's next source is not of its field's sort" in
  (* [⊢ ∀xs. hypotheses ⇒ P (c xs)], a step of the induction. *)
  let step statement =
    let bound, _ = Syntax.strip_forall statement in
    let fresh = List.fold_left (fun chosen v -> chosen @ [variant (fixed @ chosen) v]) [] bound in
    let body = conclusion (Logic.specialise_list fresh (Conversion.assumption statement)) in
    let premise, goal = if Syntax.is_implication body then
        let premise, goal = Syntax.destruct_implication body in Some premise, goal
      else None, body in
    let hypotheses = match premise with
      | Some premise -> Logic.conjuncts (Conversion.assumption premise)
      | None -> [] in
    let value = snd (Syntax.destruct_application goal) in
    let holds = match on value with
      | [] -> Logic.truth
      | equations ->
          let membership = Syntax.make_disjunctions equations in
          let sources = of_sort (type_of value) in
          Logic.not_intro (Logic.discharge membership
            (Logic.disj_elim equations (Conversion.assumption membership)
               (fun at equation -> refute hypotheses value (List.nth sources at) equation) 0)) in
    let holds = equality_modus_ponens (Conversion.sym (Conversion.beta_conversion goal)) holds in
    let holds = match premise with
      | Some premise -> Logic.discharge premise holds
      | None -> holds in
    Logic.generalise_list fresh holds in
  let premises = List.map conclusion (Logic.conjuncts (Conversion.assumption premise)) in
  let everywhere = Logic.modus_ponens induction (Logic.list_conj (List.map step premises)) in
  let _, first, _, _, _, _ = List.hd linked in
  let place = match List.find_index (fun ty -> type_equal ty (type_of first)) sorts with
    | Some place -> place
    | None -> refuse "an acyclicity lemma's source is of no sort of its group" in
  let all = List.nth (Logic.conj_parts (List.length sorts) everywhere) place in
  let options = on first in
  match List.find_index (alpha_equal (Syntax.make_equation (first, first))) options with
  | Some at -> Logic.modus_ponens (Logic.not_elim (opened (Logic.specialise first all)))
                 (Logic.disj_inject options at (Conversion.reflexive first))
  | None -> refuse "an acyclicity lemma's source is not among its sort's sources"

(* Falsity from a cycle of a recorded subterm relation [R] between the
   sources, [related] relating each next source to its own, by the
   relation's well-foundedness ([no_cycle]). *)
let subterm_cycle ~signature ~avoid (subterm : Datatype_registry.subterm) sources related =
  let relation = fst (Syntax.strip_applications (conclusion (List.hd related))) in
  let founded = subterm.well_founded in
  let generic = snd (Syntax.destruct_application (conclusion founded)) in
  let founded = instantiate_type_variables (Matching.match_type (type_of generic) (type_of relation) []) founded in
  if not (alpha_equal (snd (Syntax.destruct_application (conclusion founded))) relation) then
    refuse "an acyclicity lemma's relation is not its datatype's subterm relation";
  no_cycle ~avoid (induction_of ~signature founded) sources related

(* The segments of a cycle through a nested datatype, read from each
   step's instance, constructor place and field ([locate]): the cycle
   starts at a step at a construction of its owner, an instance with a
   recorded subterm relation, at a nested field, and each segment is a step
   at the owner, at a recursive field alone, or at a nested field followed
   by the steps through constructions of that field's type up to the next
   step at the owner. [None] unless every step belongs to such a segment. *)
let nested_segments locate steps =
  let argument ((instance : Smt_terms.instance), place, k) =
    Option.bind (List.nth_opt instance.datatype.constructors place)
      (fun (constructor : Datatype_registry.constructor) -> List.nth_opt constructor.arguments k) in
  let nested step = match argument (locate step) with
    | Some (Datatype_registry.Nested _) -> true
    | Some (Datatype_registry.Field _ | Datatype_registry.Rec) | None -> false in
  let owned step = let (instance : Smt_terms.instance), _, _ = locate step in Option.is_some instance.subterm in
  match List.find_index (fun step -> owned step && nested step) steps with
  | None -> None
  | Some first ->
      let steps = List.filteri (fun at _ -> at >= first) steps @ List.filteri (fun at _ -> at < first) steps in
      let (owner : Smt_terms.instance), _, _ = locate (List.hd steps) in
      let at_owner step = let (instance : Smt_terms.instance), _, _ = locate step in instance.first = owner.first in
      let rec split inner = function
        | step :: rest when not (at_owner step) -> split (step :: inner) rest
        | rest -> List.rev inner, rest in
      let rec segments = function
        | [] -> Some []
        | step :: rest when at_owner step ->
            let (_, place, k) as located = locate step in
            (match argument located with
             | Some Datatype_registry.Rec -> Option.map (fun later -> (step, None) :: later) (segments rest)
             | Some (Datatype_registry.Nested nesting) ->
                 let body = Option.map fst (List.nth_opt (snd owner.constructors.(place)) k) in
                 let inner, rest = split [] rest in
                 let within step = let (instance : Smt_terms.instance), _, _ = locate step in
                   Option.fold ~none:false ~some:(type_equal instance.ty) body in
                 if inner = [] || not (List.for_all within inner) then None
                 else Option.map (fun later -> (step, Some (nesting, inner)) :: later) (segments rest)
             | Some (Datatype_registry.Field _) | None -> None)
        | _ :: _ -> None in
      Option.map (fun segments -> owner, segments) (segments steps)

(* The membership equation of a nested argument at a constructor of its
   body ([Datatype_registry.nesting]'s [member_equations]), found by the
   constructor's name. *)
let membership_at (nesting : Datatype_registry.nesting) constructor =
  let name = if Syntax.is_constant constructor then Some (fst (Syntax.destruct_constant constructor)) else None in
  List.find_opt (fun law ->
      match Syntax.strip_applications (Syntax.left_side (snd (Syntax.strip_forall (conclusion law)))) with
      | _, [_; value] ->
          let head = fst (Syntax.strip_applications value) in
          Syntax.is_constant head && Option.equal String.equal name (Some (fst (Syntax.destruct_constant head)))
      | _ -> false) nesting.member_equations

(* [⊢ member y u] for a nested argument [u] of an owner's construction,
   given the steps through the constructions of its body from [u] to [y]:
   each step's source [c xs] and part [x_k], which the clause equates with
   the next step's source, or the last's with [y]. Backwards from the last
   step, each construction has [y] as a member by its membership equation
   at [c], at the disjunct [y = x_k] at the last step and [member y x_k] at
   the others, and the clause carries the membership of the next source to
   the part. [u] itself the clause equates with the first source. *)
let nested_member clause (nesting : Datatype_registry.nesting) y u inner =
  (* [⊢ φ'] for [φ'] the conclusion of [⊢ member y t] at [t'] in place of
     [t], from the clause's [t' = t], unless they are one term. *)
  let carried proof target =
    let membership, value = Syntax.destruct_application (conclusion proof) in
    if alpha_equal value target then proof
    else match given clause (Syntax.make_equation (target, value)) with
      | Some moved ->
          let congruence = application_congruence (Conversion.reflexive membership) (Conversion.sym moved) in
          equality_modus_ponens congruence proof
      | None -> refuse "an acyclicity lemma's clause does not equate a part with the next source" in
  let rec member = function
    | [] -> refuse "an acyclicity lemma's nested step has no step through its container"
    | (source, arguments, part) :: rest ->
        let law = match Option.map (Logic.specialise_matching_list (y :: arguments))
                          (membership_at nesting (fst (Syntax.strip_applications source))) with
          | Some law when alpha_equal (snd (Syntax.destruct_application (Syntax.left_side (conclusion law)))) source ->
              law
          | Some _ | None -> refuse "an acyclicity step's container has no membership equation at its constructor"
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) ->
              refuse "an acyclicity step's container has no membership equation at its constructor" in
        let disjunct = match rest with
          | [] ->
              let stored = Syntax.make_equation (y, part) in
              if alpha_equal y part then Conversion.reflexive y
              else (match given clause stored with
                  | Some proof -> proof
                  | None -> refuse "an acyclicity lemma's clause does not equate a part with the next source")
          | _ :: _ -> carried (member rest) part in
        let parts = Syntax.strip_disjunctions (Syntax.right_side (conclusion law)) in
        match List.find_index (alpha_equal (conclusion disjunct)) parts with
        | Some at -> equality_modus_ponens (Conversion.sym law) (Logic.disj_inject parts at disjunct)
        | None -> refuse "an acyclicity step leaves its container through a field that holds no member" in
  carried (member inner) u

(* Falsity from a cycle through a nested datatype ([nested_segments]):
   each segment relates the next source at its owner to its own by the
   owner's subterm relation, directly at a recursive field
   ([subterm_step]), or at a nested field by the membership of the next
   source in the field ([nested_member]), the relation's disjunct there,
   and the cycle of the relation contradicts its well-foundedness
   ([subterm_cycle]). *)
let nested_cycle ~signature ~avoid clause (owner : Smt_terms.instance) segments =
  let subterm = match owner.subterm with
    | Some subterm -> subterm
    | None -> refuse "an acyclicity lemma's datatype has no recorded subterm relation" in
  let sources = List.map (fun (((_, source, _, _, _), _, _), _) -> source) segments in
  let count = List.length sources in
  let related = List.mapi (fun at (((_, source, arguments, part, member), _, _), inner) ->
      let next = List.nth sources ((at + 1) mod count) in
      match inner with
      | None -> subterm_step subterm clause source arguments part member next
      | Some (nesting, inner) ->
          let inner = List.map (fun ((_, source, arguments, part, _), _, _) -> source, arguments, part) inner in
          subterm_step subterm clause source arguments next (nested_member clause nesting next part inner) next)
      segments in
  subterm_cycle ~signature ~avoid subterm sources related

(* Falsity from an acyclicity lemma over the parts of constructions: a
   field, or a read of an array field after the field's step. Over one
   datatype instance with a recorded subterm relation, each step relates
   the next source to its own by the relation ([subterm_step]), and a
   cycle of the relation contradicts its well-foundedness ([no_cycle]).
   Over fields of the sorts of one group ([cycle_group]), the group's
   joint induction refutes the cycle ([mutual_cycle]); through a nested
   datatype, the owner's subterm relation does, a nested container's
   steps folded into the membership of the next source at the owner
   ([nested_cycle]). The lemma's clause is the same from any first step,
   so the path starts at a field step. *)
let acyclic ~signature ~avoid quotation extended clause path =
  let is_field = function Engine.Field _ -> true | Engine.Read _ -> false in
  let path = match List.find_index is_field path with
    | Some first -> List.filteri (fun at _ -> at >= first) path @ List.filteri (fun at _ -> at < first) path
    | None -> if path = [] then [] else refuse "an acyclicity lemma's cycle has no field step" in
  let field m k =
    let m = index m and k = index k in
    match construction quotation extended m with
    | Some ((instance : Smt_terms.instance), _, arguments) ->
        (match List.nth_opt arguments k with
         | Some part -> instance, term extended m, arguments, part
         | None -> refuse "an acyclicity step names a field its constructor lacks")
    | None -> refuse "an acyclicity step starts at a node that is not a constructor application" in
  let rec steps = function
    | [] -> []
    | Engine.Field (m, k) :: Engine.Read r :: rest ->
        let instance, source, arguments, part = field m k in
        let value, member = read_member clause extended part (index r) in
        (instance, source, arguments, value, member) :: steps rest
    | Engine.Field (m, k) :: rest ->
        let instance, source, arguments, part = field m k in
        (instance, source, arguments, part, Conversion.reflexive part) :: steps rest
    | Engine.Read _ :: _ -> refuse "an acyclicity read step does not follow the step to its array" in
  let steps = steps path in
  match steps with
  | [] -> refuse "an acyclicity lemma has no steps"
  | (instance, _, _, _, _) :: _ ->
      let single = List.for_all (fun ((other : Smt_terms.instance), _, _, _, _) -> other.first = instance.first) steps in
      match single, instance.subterm with
      | true, Some subterm ->
          let sources = List.map (fun (_, source, _, _, _) -> source) steps in
          let count = List.length sources in
          let related = List.mapi (fun at (_, source, arguments, part, member) ->
              subterm_step subterm clause source arguments part member (List.nth sources ((at + 1) mod count))) steps in
          subterm_cycle ~signature ~avoid subterm sources related
      | _ ->
          let fields = List.filter_map (function Engine.Field (_, k) -> Some (index k) | Engine.Read _ -> None) path in
          let fielded = List.length fields = List.length path in
          let grouped =
            if fielded then cycle_group (List.map (fun (instance, _, _, _, _) -> instance) steps) else None in
          (* The place of each step's constructor among its instance's. *)
          let places = List.filter_map (function
              | Engine.Field (m, _) ->
                  Option.map (fun (_, place, _) -> place) (construction quotation extended (index m))
              | Engine.Read _ -> None) path in
          let nested = if fielded && List.length places = List.length steps then
              nested_segments (fun ((instance, _, _, _, _), place, k) -> instance, place, k)
                (List.map2 (fun step (place, k) -> step, place, k) steps (List.combine places fields))
            else None in
          match grouped, nested with
          | Some (group, types, sorts), _ ->
              mutual_cycle ~avoid clause group types sorts
                (List.map2 (fun (instance, source, arguments, part, _) k -> instance, source, arguments, k, part)
                   steps fields)
          | None, Some (owner, segments) -> nested_cycle ~signature ~avoid clause owner segments
          | None, None when single -> refuse "an acyclicity lemma's datatype has no recorded subterm relation"
          | None, None -> refuse "an acyclicity lemma's cycle crosses datatype instances"

(* Falsity from a datatype lemma, by the laws the registry holds for the
   instance of its nodes ([Smt_terms.instance]):
   - [Injective m n k], [¬(m = n)] or [arg_k m = arg_k n] for applications
     of one constructor, by its injectivity law;
   - [Clash m n], [¬(m = n)] for applications of different constructors, by
     their distinctness law;
   - [Test r], [r] or [¬r] for a tester at a construction, by the
     eliminator's equation;
   - [Project r], [r = arg_k m] for a selector at a construction, by the
     selector's definition and the eliminator's equation;
   - [Projected r m], [¬(u = m)] or [r = arg_k m] for a selection
     [r = f u] and a construction [m], by congruence from the equation and
     the projection at [m];
   - [Exhaustive t], [is_c₁ t] or … or [is_cₙ t], by the cases law at [t];
   - [Eta t e], [t = c (f₁ t) … (fₖ t)] for a datatype of one constructor,
     by the cases law and each selector at the case.
   - [Acyclic path], by the well-foundedness of the instance's subterm
     relation ([acyclic]), a read of an array field holding of the value
     stored in the function ([read_member]) and a step through a nested
     container into the membership of the next source ([nested_cycle]),
     or, through the sorts of one group, by its joint induction
     ([mutual_cycle]).
   - [Expand u e xs ws], [¬is_c u] or [u = c xs], by the cases law at
     [u]: another constructor's case contradicts the tester, and in the
     tester's own each witness, the field that it stands for
     ([witnesses]), is that case's field. *)
let datatype_lemma ~signature ~avoid ~target quotation extended literals clause lemma =
  let constructed what at = match construction quotation extended at with
    | Some found -> found
    | None -> refuse (what ^ " names a node that is not a constructor application") in
  let equation_of what m n =
    let statement = Syntax.make_equation (term extended m, term extended n) in
    match given clause statement with
    | Some hypothesis -> statement, hypothesis
    | None -> refuse (what ^ "'s equation is not a hypothesis of its clause") in
  match lemma with
  | SMT.Datatypes.Certificate.Injective (m, n, k) ->
      let m = index m and n = index n and k = index k in
      let (instance : Smt_terms.instance), c, xs = constructed "an injectivity lemma" m in
      let _, d, ys = constructed "an injectivity lemma" n in
      if c <> d then refuse "an injectivity lemma names applications of different constructors";
      let statement, hypothesis = equation_of "an injectivity lemma" m n in
      (match law_at instance.datatype.injective statement (xs @ ys) with
       | None -> refuse "an injectivity lemma's constructor has no injectivity law"
       | Some law ->
           (* The law equates labels, then recursive children, then nested
              arguments, not the constructor's arguments in order, so the
              field's conjunct is found by its statement. *)
           let parts = Logic.conj_parts (List.length xs) (equality_modus_ponens law hypothesis) in
           match List.nth_opt xs k, List.nth_opt ys k with
           | Some x, Some y ->
               let field = Syntax.make_equation (x, y) in
               (match List.find_opt (fun part -> alpha_equal (conclusion part) field) parts with
                | Some part -> contradict ~target "an injectivity lemma" clause part
                | None -> refuse "an injectivity lemma's field has no conjunct in its constructor's injectivity law")
           | _ -> refuse "an injectivity lemma names a field its constructor lacks")
  | SMT.Datatypes.Certificate.Clash (m, n) ->
      let m = index m and n = index n in
      let (instance : Smt_terms.instance), c, xs = constructed "a distinctness lemma" m in
      let _, d, ys = constructed "a distinctness lemma" n in
      if c = d then refuse "a distinctness lemma names applications of one constructor";
      let statement, hypothesis = equation_of "a distinctness lemma" m n in
      (match law_at (Datatype_registry.distinct instance.datatype) statement (xs @ ys) with
       | Some law -> equality_modus_ponens law hypothesis
       | None -> refuse "a distinctness lemma's constructors have no distinctness law")
  | SMT.Datatypes.Certificate.Test r ->
      let r = index r in
      (match[@warning "-4"] node extended r with
       | {Table.operator = Operator.Tester _; arguments = [m]; _} ->
           let instance, _, _ = constructed "a tester lemma" (index m) in
           let tester = term extended r in
           (match eliminate instance.datatype tester with
            | Some law -> test_value ~target "a tester lemma" clause tester law
            | None -> refuse "a tester lemma's eliminator has no equation at the construction")
       | _ -> refuse "a tester lemma names a node that is not a tester")
  | SMT.Datatypes.Certificate.Project r ->
      let r = index r in
      (match[@warning "-4"] node extended r with
       | {Table.operator = Operator.Selector _; arguments = [m]; _} ->
           let instance, _, _ = constructed "a selector lemma" (index m) in
           (match project ~signature instance.datatype (term extended r) with
            | Some law -> contradict ~target "a selector lemma" clause law
            | None -> refuse "a selector lemma's selector is not defined by the eliminator")
       | _ -> refuse "a selector lemma names a node that is not a selector")
  | SMT.Datatypes.Certificate.Projected (r, m) ->
      let r = index r and m = index m in
      (match[@warning "-4"] node extended r, term extended r with
       | {Table.operator = Operator.Selector _; arguments = [u]; _}, Application (selector, _, _) ->
           let instance, _, _ = constructed "a conditional selector lemma" m in
           let _, hypothesis = equation_of "a conditional selector lemma" (index u) m in
           (* [⊢ f u = f m] from the clause's hypothesis [u = m]. *)
           let moved = application_congruence (Conversion.reflexive selector) hypothesis in
           (match project ~signature instance.datatype (Syntax.right_side (conclusion moved)) with
            | Some law -> contradict ~target "a conditional selector lemma" clause (transitivity moved law)
            | None -> refuse "a conditional selector lemma's selector is not defined by the eliminator")
       | _ -> refuse "a conditional selector lemma names a node that is not a selector application")
  | SMT.Datatypes.Certificate.Exhaustive t ->
      let t = index t in
      let instance = match[@warning "-4"] (node extended t).Table.sort with
        | Sort.Datatype k -> Smt_terms.datatype quotation (index k)
        | _ -> None in
      (match instance with
       | None -> refuse "an exhaustiveness lemma names a node of no quoted datatype"
       | Some instance ->
           by_cases ~avoid ~target instance (term extended t) (fun place _ case ->
               match tester_literal extended literals (instance.first + place) t with
               | Some (true, at) -> test_value ~target "an exhaustiveness lemma" clause (term extended at)
                                      (evaluate_test instance (term extended at) case)
               | Some (false, _) | None -> refuse "an exhaustiveness lemma's clause lacks a constructor's tester"))
  | SMT.Datatypes.Certificate.Eta (t, e) ->
      let t = index t and e = index e in
      let instance, _, arguments = constructed "an eta lemma" e in
      if Array.length instance.constructors <> 1 then refuse "an eta lemma names a datatype of several constructors";
      let value = term extended t in
      if List.length arguments <> List.length (snd instance.constructors.(0)) then
        refuse "an eta lemma's construction is not of its constructor's arity";
      by_cases ~avoid ~target instance value (fun _ witnesses case ->
          let constructor, _ = instance.constructors.(0) in
          (* [⊢ fᵢ t = wᵢ] for each selector application [fᵢ t] of [e]. *)
          let selected = List.map2 (fun argument witness ->
              match argument with
              | Application (selector, at, _) when alpha_equal at value ->
                  let moved = application_congruence (Conversion.reflexive selector) case in
                  (match project ~signature instance.datatype (Syntax.right_side (conclusion moved)) with
                   | Some law when alpha_equal (Syntax.right_side (conclusion law)) witness -> transitivity moved law
                   | Some _ | None -> refuse "an eta lemma's selectors are not its constructor's fields in order")
              | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "an eta lemma's construction is not of selectors at its value") arguments witnesses in
          let rebuilt = List.fold_left (fun built field -> application_congruence built field)
              (Conversion.reflexive constructor) selected in
          contradict ~target "an eta lemma" clause (transitivity case (Conversion.sym rebuilt)))
  | SMT.Datatypes.Certificate.Acyclic path -> acyclic ~signature ~avoid quotation extended clause path
  | SMT.Datatypes.Certificate.Expand (u, e, _, _) ->
      let u = index u and e = index e in
      let instance, place, chosen = constructed "an expansion lemma" e in
      let value = term extended u in
      let tester = match tester_literal extended literals (instance.first + place) u with
        | Some (false, at) -> term extended at
        | Some (true, _) | None -> refuse "an expansion lemma's clause does not assert its constructor's tester" in
      by_cases ~avoid ~target instance value (fun d fields case ->
          if d <> place then test_value ~target "an expansion lemma" clause tester (evaluate_test instance tester case)
          else begin
            if List.compare_lengths chosen fields <> 0 then
              refuse "an expansion lemma's application is not of its constructor's arity";
            (* [⊢ xᵢ = yᵢ] for each witness, the field it selects from [u],
               at the case [u = c ys]. *)
            let selected = List.map2 (fun witness field ->
                match witness with
                | Application (head, at, _) when alpha_equal at value ->
                    let moved = application_congruence (Conversion.reflexive head) case in
                    (match eliminate instance.datatype (Syntax.right_side (conclusion moved)) with
                     | Some law when alpha_equal (Syntax.right_side (conclusion law)) field -> transitivity moved law
                     | Some _ | None -> refuse "an expansion lemma's witnesses do not select its value's fields")
                | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "an expansion lemma's application is not of its witnesses") chosen fields in
            let rebuilt = List.fold_left application_congruence
                (Conversion.reflexive (fst instance.constructors.(place))) selected in
            contradict ~target "an expansion lemma" clause (transitivity case (Conversion.sym rebuilt))
          end)

(* The input clause of an assertion: its unit, refuted under the denial of
   the atom by the assertion's theorem. *)
let unit_clause atom theorem =
  Clause.make [] [] [{Clause.sign = true; atom}]
    (lazy (Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation atom))) theorem))

(* What the replayer of a leaf reads besides its clause: the search
   control, the signature, the goal's context and world bound, the
   quotation, the extended table, the certificate's string replay, its
   bit-blasting replay with the atom of each variable, a wire's included,
   the order laws of each carrier, proved once for the session, and the
   target, the atom of a positive literal to prove from the hypotheses of
   the clause's other literals rather than falsity from them all. A
   replayer that cannot prove its target proves falsity, under the
   target's hypothesis as well when it needs that. *)
type setting = {
  control : Search_control.t;
  signature : Kernel.signature;
  context : term list;
  bound : World.t;
  quotation : Smt_terms.t;
  extended : extended;
  strings : String_replay.t Lazy.t option;
  target : term option;
  words : Word_replay.t option;
  atom : int -> term;
  memberships : thm list;
  orders : simple_type -> Linear_arithmetic.order_laws option;
}

(* Why a string lemma does not replay, if it does not: it needs the goal's
   computation, and a strings interface of the quotation that binds the
   laws its replay reads, the memberships and their laws for an unfolding
   ([String_replay.missing]), and for the first clause of a denied one,
   whose membership [node] reads, the laws of the alphabet too
   ([String_replay.unfolding_missing]), the laws of words that meet themselves again
   for a loop ([String_replay.loop_missing]), the laws of lengths for a
   length lemma ([String_replay.length_missing]), the matcher's law for
   an evaluation ([String_replay.evaluation_missing]), the laws of
   agreeing factors for a comparison ([String_replay.comparison_missing]),
   the laws of slices for a reduction, of the operation of its node [node]
   reads, and those of first differences for the reduction of one
   ([String_reduction_replay.missing]), and the laws of first differences
   for a disequality ([String_reduction_replay.disequality_missing]), and
   the laws of the prefixes and suffixes of words of the stars of classes for
   a slice of one ([String_replay.star_slice_missing]), the law of their
   concatenations for an append in one ([String_replay.star_append_missing])
   and for a factor of a word of one ([String_replay.star_factor_missing]),
   the law of derivatives by literals for a derivation
   ([String_replay.derivation_missing]), and the laws of common languages
   for a combination of memberships with no common word, whose memberships
   [node] reads ([String_replay.no_common_word_missing]). *)
let string_replay ?computation quotation ~node lemma =
  match computation, Smt_terms.strings quotation with
  | None, _ -> Some "a string lemma needs the goal's computation"
  | Some _, None -> Some "a string lemma needs the strings interface"
  | Some _, Some strings ->
      match lemma with
      | Strings.Loop _ -> String_replay.loop_missing strings ~constructors:(Smt_terms.constructors quotation)
      | Strings.LengthNonnegative _ | Strings.LengthConcatenation _ | Strings.LengthLiteral _
      | Strings.EmptyLength _ | Strings.Cycle _ -> String_replay.length_missing strings
      | Strings.Evaluate _ -> String_replay.evaluation_missing strings
      | Strings.Associate _ | Strings.Unify _ | Strings.EndpointEmpty _ | Strings.EndpointConflict _ ->
          String_replay.comparison_missing strings
      | Strings.LetterConflict _ | Strings.AtomSplit _ | Strings.LetterSplit _ -> String_replay.split_missing strings
      | Strings.Reduction (u, _) -> String_reduction_replay.missing strings ~node u
      | Strings.Disequality _ -> String_reduction_replay.disequality_missing strings
      | Strings.Unfold (m, k) -> String_replay.unfolding_missing strings ~node ~truth:true m k
      | Strings.UnfoldNegated (m, k) -> String_replay.unfolding_missing strings ~node ~truth:false m k
      | Strings.StarSlice _ -> String_replay.star_slice_missing strings
      | Strings.StarAppend _ -> String_replay.star_append_missing strings
      | Strings.StarFactor _ -> String_replay.star_factor_missing strings
      | Strings.Derive _ | Strings.DeriveNegated _ -> String_replay.derivation_missing strings
      | Strings.NoCommonWord (_, ms, _) -> String_replay.no_common_word_missing strings ~node ms

(* Why the lemmas on machine words, bit-blasting lemmas and word equations,
   do not replay, if they do not: they need the goal's computation, and
   machine words of the quotation whose interface binds the realizability
   of the reference blaster ([Word_replay.missing]). *)
let blast_replay ?computation quotation =
  match computation with
  | None -> Some "a lemma on machine words needs the goal's computation"
  | Some _ -> Word_replay.missing quotation

(* The node at a position of the extended table, beside the replayers'
   lookup of nodes before any is denoted. *)
let extended_node = node

(* The node at a position of the table that a refutation's added nodes
   extend, when it holds one: the quoted nodes first, then the added ones,
   read before any is denoted. *)
let lookup quotation added =
  let size = Smt_terms.size quotation in
  let added = Array.of_list added in
  fun position -> match Graded_rational.natural_index position with
    | Some at when 0 <= at && at < size -> Some (Smt_terms.node quotation at)
    | Some at when size <= at && at - size < Array.length added -> Some added.(at - size)
    | Some _ | None -> None

(* The term a witness of an expansion stands for: the field at [field] of
   the value at [value] when it is an application of the constructor at
   [place], selected by the eliminator at the field's type, whose branches
   at the other constructors give the inhabitant at [inhabitant]. *)
let witness_term (instance : Smt_terms.instance) place field value inhabitant term =
  let value = term value and inhabitant = term inhabitant in
  match List.nth_opt (snd instance.constructors.(place)) field with
  | None -> refuse "an expansion names more witnesses than its constructor has fields"
  | Some (field_type, _) ->
      if not (type_equal field_type (type_of inhabitant)) then
        refuse "an expansion's inhabitant is not of its witness's field type";
      if not (type_equal instance.ty (type_of value)) then refuse "an expansion's value is not of its datatype";
      match Smt_terms.eliminator instance field_type with
      | None -> refuse "an expansion's datatype has no eliminator at a field's type"
      | Some eliminator ->
          let avoid = free_variables inhabitant in
          let branches = Array.to_list (Array.mapi (fun d (_, fields) ->
              let binders = List.rev (List.fold_left (fun bound (ty, _) ->
                  variant (bound @ avoid) (make_variable ("field", ty)) :: bound) [] fields) in
              Syntax.make_abstractions (binders, if d = place then List.nth binders field else inhabitant))
              instance.constructors) in
          Syntax.make_applications (eliminator, branches @ [value])

(* [⊢ ∃x. a x = b x ⇒ a = b] for functions [a] and [b] and an inhabitant
   [w] of their domain, at grade C: were there no such [x], every [x]
   would have [a x = b x], by reductio, since otherwise it would be one
   vacuously; so [a = b] by extensionality, and [w] would be one. *)
let extensionality ~avoid a b w =
  let index, _ = Syntax.destruct_function_type (type_of a) in
  let x = variant (avoid @ [a; b; w]) (make_variable ("x", index)) in
  let equal = Syntax.make_equation (a, b) in
  let reads y = Syntax.make_equation (make_application (a, y), make_application (b, y)) in
  let statement = Syntax.make_exists (x, Syntax.make_implication (reads x, equal)) in
  let none = Conversion.assumption (Syntax.make_negation statement) in
  let one y proof = Logic.modus_ponens (Logic.not_elim none) (Logic.exists statement y proof) in
  let differ = Conversion.assumption (Syntax.make_negation (reads x)) in
  let vacuous = Logic.discharge (reads x)
      (Logic.contradiction equal (Logic.modus_ponens (Logic.not_elim differ) (Conversion.assumption (reads x)))) in
  let pointwise = Schemas.reductio (reads x) (one x vacuous) in
  let extensional = transitivity (Conversion.sym (Schemas.eta a))
      (transitivity (abstraction_congruence x pointwise) (Schemas.eta b)) in
  Schemas.reductio statement (one w (Logic.discharge (reads w) extensional))

(* The index witnesses that the array extensionality lemmas of a refutation
   choose, by position: each fresh constant [k] of [Extensional a b k w],
   with [a], [b] and [w]. A constant chosen by two lemmas is refused. *)
let extensional_witnesses proof =
  let chosen = Hashtbl.create 4 in
  List.iter (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Array (Engine.Extensional (a, b, k, w))) ->
          let k = index k in
          if Hashtbl.mem chosen k then refuse "a fresh constant is the witness of two extensionality lemmas";
          Hashtbl.add chosen k (index a, index b, index w)
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> ()) proof;
  chosen

(* The position of the atom of the fact numbered [k]. *)
let fact_atom quotation k =
  let rec find position =
    if position >= Smt_terms.size quotation then refuse "an instance names a fact that the problem does not cite"
    else match[@warning "-4"] (Smt_terms.node quotation position).Table.operator with
      | Operator.Quantifier n when index n = k -> position
      | _ -> find (position + 1) in
  find 0

(* The type of the witness at [place] of an instance of the fact [∀x̄. ∃ȳ. φ]
   at [universals] terms: that of [y] at [place]. *)
let witness_type fact universals place =
  let rec strip as_binder n statement =
    if n = 0 then statement
    else match as_binder statement with
      | Some (_, body) -> strip as_binder (n - 1) body
      | None -> refuse "an instance names more terms or witnesses than its fact binds" in
  match Syntax.as_exists (strip Syntax.as_exists place (strip Syntax.as_forall universals fact)) with
  | Some (bound, _) -> type_of bound
  | None -> refuse "an instance names more witnesses than its fact binds"

(* The witnesses that the instances of facts with witness variables in a
   refutation choose, by position: each fresh constant of
   [Instance k terms ws], with the fact's number, the terms, the witnesses
   and its place among them. A constant chosen by two instances is
   refused. *)
let instance_witnesses proof =
  let chosen = Hashtbl.create 4 in
  List.iter (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Instance (k, terms, witnesses)) ->
          List.iteri (fun place w ->
              let w = index w in
              if Hashtbl.mem chosen w then refuse "a fresh constant is the witness of two instances";
              Hashtbl.add chosen w (index k, terms, witnesses, place)) witnesses
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> ()) proof;
  chosen

(* The witnesses that the datatype expansions of a refutation choose, by
   position: each fresh constant [xᵢ] of [Expand u e xs ws] stands for the
   [i]-th field of [u] ([witness_term]), the constructor being that of
   [e]. A constant chosen by two expansions is refused. *)
let witnesses quotation added proof =
  let lookup = lookup quotation added in
  let chosen = Hashtbl.create 8 in
  List.iter (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Datatype (SMT.Datatypes.Certificate.Expand (u, e, xs, ws))) when not (List.is_empty xs) ->
          let instance, place = match[@warning "-4"] lookup e with
            | Some {Table.operator = Operator.Constructor c; _} ->
                (match Smt_terms.constructor quotation (index c) with
                 | Some found -> found
                 | None -> refuse "an expansion's constructor belongs to no quoted datatype")
            | Some _ | None -> refuse "an expansion's application is not of a constructor" in
          if List.compare_lengths xs ws <> 0 then refuse "an expansion has not one inhabitant for each witness";
          List.iteri (fun field (x, w) ->
              let x = index x in
              if Hashtbl.mem chosen x then refuse "a fresh constant is the witness of two expansions";
              Hashtbl.add chosen x (witness_term instance place field (index u) (index w)))
            (List.combine xs ws)
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> ()) proof;
  Hashtbl.find_opt chosen

(* Formulas as formulas over fresh propositions, which are named apart from
   [avoid]. [over cut] replaces each subterm that [cut] selects, other than
   [⊤] and [⊥], whose rules a rewrite uses, and each atom that is not built
   by the connectives of formulas, by a proposition, one for each term up
   to alpha-equivalence; [abstracted] tells the terms
   so replaced, [variables] gives their propositions, and [restore] and
   [restored] instantiate the propositions of a theorem and of a formula by
   their terms. *)
type abstraction = {
  over : (term -> bool) -> term -> term;
  abstracted : term -> bool;
  variables : unit -> term list;
  restore : thm -> thm;
  restored : term -> term;
}

let abstraction avoid =
  let avoid = ref avoid and abstracted = ref Atoms.empty in
  let atom term =
    match Atoms.find_opt term !abstracted with
    | Some p -> p
    | None ->
        let p = variant !avoid (make_variable ("p", prop_type)) in
        avoid := p :: !avoid;
        abstracted := Atoms.add term p !abstracted;
        p in
  let formula term = type_equal (type_of term) prop_type in
  let rec over cut term =
    match Syntax.connective term with
    | Truth | Falsity -> term
    | _ when cut term -> atom term
    | Conj (a, b) -> Syntax.make_conjunction (over cut a, over cut b)
    | Disj (a, b) -> Syntax.make_disjunction (over cut a, over cut b)
    | Imp (a, b) -> Syntax.make_implication (over cut a, over cut b)
    | Neg a -> Syntax.make_negation (over cut a)
    | Eq (a, b) when formula a -> Syntax.make_equation (over cut a, over cut b)
    | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> atom term in
  let instance () = List.map (fun (t, p) -> t, to_variable p) (Atoms.bindings !abstracted) in
  {over; abstracted = (fun term -> Atoms.mem term !abstracted);
   variables = (fun () -> List.map snd (Atoms.bindings !abstracted));
   restore = (fun th -> Conversion.instantiate_theorem (instance ()) th);
   restored = (fun formula -> substitute (instance ()) formula)}

(* Falsity from the hypotheses of a definitional clause of a connective
   node, or the clause's [target]. The clause is a tautology over the
   node's [arguments], whatever they are, so it is refuted with each of
   them a fresh proposition ([abstraction]), and the refutation
   instantiated: the search then never opens an argument, as it would
   refute a large one through its structure. A clause that is not so
   refuted is refuted over its whole formulas instead. *)
let definitional ~control ~context ~bound ~target arguments clause =
  let whole () = propositional ~control ~context ~bound ~target "a definitional clause" clause in
  let atoms = List.map (fun (literal : Clause.literal) -> literal.atom) clause in
  let abstraction = abstraction (context @ Syntax.free_variables_each (Option.to_list target @ atoms)) in
  let arguments = List.fold_left (fun set a -> Atoms.add a () set) Atoms.empty arguments in
  let over = abstraction.over (fun term -> Atoms.mem term arguments) in
  let literals = List.map (fun (literal : Clause.literal) -> {literal with atom = over literal.atom}) clause in
  let target = Option.map over target in
  match propositional ~control ~context:(abstraction.variables () @ context) ~bound ~target
          "a definitional clause" literals with
  | proof -> abstraction.restore proof
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> whole ()

(* [⊢ left = right] for two formulas that one Boolean rewrite relates, as a
   propositional tautology over the subterms they share, and the formulas
   [q] of the hypotheses [q ∨ ¬q] on which it may rest. Each maximal
   subterm of [left] that occurs within [right] as a proper part, and each
   other atom, becomes a fresh proposition ([abstraction]); the two
   abstracted formulas are proved equivalent by structural chaining, which
   reads a regrouped, reordered or repeated conjunction or disjunction and
   its units as they are, and may split on excluded middles where the
   rewrite is classical ([Propositional_chaining]), failing which by
   intuitionistic search ([propositional_depth]); and the equation is
   instantiated. An equation whose arguments a rewrite ordered is the
   symmetry of equations, and one between a term and itself is truth by
   reflexivity. *)
let tautology ~control ~context ~bound left right =
  if alpha_equal left right then Conversion.reflexive left, []
  else match Syntax.connective left, Syntax.connective right with
  | Eq (x, y), Eq (y', x') when alpha_equal x x' && alpha_equal y y' ->
      deduction_antisymmetry (Conversion.sym (Conversion.assumption right))
        (Conversion.sym (Conversion.assumption left)), []
  | Eq (x, y), Truth when alpha_equal x y -> Logic.to_equals_truth (Conversion.reflexive x), []
  | (Truth | Falsity | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other), _ ->
      let formula term = type_equal (type_of term) prop_type in
      let rec collect shared term =
        if not (formula term) then shared
        else
          let shared = Atoms.add term () shared in
          match Syntax.connective term with
          | Conj (a, b) | Disj (a, b) | Imp (a, b) -> collect (collect shared a) b
          | Eq (a, b) when formula a -> collect (collect shared a) b
          | Neg a -> collect shared a
          | Truth | Falsity | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> shared in
      (* The parts of [right], but not [right] itself: [left] may hold
         [right] whole beside its parts, as a disjunction does that a
         rewrite flattens and deduplicates, and cut there it would hide that
         those parts make up [right]. *)
      let shared = Atoms.remove right (collect Atoms.empty right) in
      let abstraction = abstraction (context @ free_variables left @ free_variables right) in
      (* [left] cut at the subterms that it shares with [right], and
         [right] at the subterms so abstracted. *)
      let phi = abstraction.over (fun term -> term != left && Atoms.mem term shared) left in
      let psi = abstraction.over abstraction.abstracted right in
      let variables = abstraction.variables () in
      let chain hypothesis statement =
        let fact = Conversion.assumption hypothesis in
        Propositional_chaining.entails ~classical:true ~control [fact] statement in
      let prove hypothesis statement =
        let goal = {(Tactics.mk_goal ~bound ~ctx:(variables @ context) statement) with
                    asl = ["", Conversion.assumption hypothesis]} in
        match Iprover.iprover ~depth:propositional_depth ~control [] goal with
        | [], justify -> justify []
        | _ :: _, _ -> refuse "a rewrite step is not a propositional tautology over its shared subterms" in
      let both forwards = Option.map (fun backwards -> forwards, backwards) (chain phi psi) in
      match Option.bind (chain psi phi) both with
      | Some ((forwards, excluded), (backwards, excluded')) ->
          abstraction.restore (deduction_antisymmetry forwards backwards),
          List.map abstraction.restored (excluded @ excluded')
      | None -> abstraction.restore (deduction_antisymmetry (prove psi phi) (prove phi psi)), []

(* Whether the node at [a] is a numeral. *)
let numeral_at extended a = match[@warning "-4"] node extended (index a) with
  | {Table.operator = Operator.Numeral _; arguments = []; _} -> true
  | _ -> false

(* The rewrite of preprocessing's simplification of arithmetic
   ([Logic.SMT.Preprocess.Rewrite]) that a step from the node [n] takes,
   read with its arguments as the earlier steps rewrote them, as a refusal
   names it, or [None] for a node that no such rewrite
   rewrites: the fold of ground arithmetic, the removal of a sum's zero
   summands, the decision of a comparison of numerals or of a term with
   itself and of an equation between numerals, and the rewrites of
   conditionals. *)
let arithmetic_rewrite extended (n : Table.node) =
  let numerals = List.for_all (numeral_at extended) n.arguments in
  match[@warning "-4"] n.operator with
  | Operator.Add when numerals -> Some "the fold of a sum of numerals"
  | Operator.Add -> Some "the removal of a sum's zero summands"
  | Operator.Subtract -> Some "the fold of a difference of numerals"
  | Operator.Multiply -> Some "the fold of a product of numerals"
  | Operator.Negate -> Some "the fold of a negated numeral"
  | (Operator.LessEqual | Operator.Less | Operator.GreaterEqual | Operator.Greater) when numerals ->
      Some "the decision of a comparison of numerals"
  | Operator.LessEqual | Operator.Less | Operator.GreaterEqual | Operator.Greater ->
      Some "the decision of a comparison of a term with itself"
  | Operator.Equal when numerals -> Some "the decision of an equation between numerals"
  | Operator.IfThenElse -> Some "the simplification of a conditional"
  | _ -> None

(* [⊢ left = right] for a step of preprocessing's simplification of
   arithmetic named [what] ([arithmetic_rewrite]), by the arithmetic method
   at the goal's laws ([Linear_arithmetic.arithmetic_method_tactic]): for
   terms of an arithmetic carrier, the equation itself, as the fold of
   ground arithmetic and the removal of zero summands state it; for a
   formula rewritten to [⊤], the formula; and for one rewritten to [⊥], its
   negation, from falsity under the formula. The decisions of comparisons
   and of equations so rewrite their formulas. *)
let arithmetic_step ~environment ~context ~bound what left right =
  let prove = arithmetic_consequence ~what ~environment ~context ~bound in
  if not (type_equal (type_of left) prop_type) then prove (Syntax.make_equation (left, right)) []
  else match Syntax.connective right with
    | Truth -> Logic.to_equals_truth (prove left [])
    | Falsity ->
        let refuted = prove Syntax.falsity_term [Conversion.assumption left] in
        Logic.to_equals_falsity (Logic.not_intro (Logic.discharge left refuted))
    | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> refuse (what ^ " rewrites a formula to one that is neither truth nor falsity")

(* Whether a rewrite step rewrites a read of an array. *)
let read_step extended (SMT.Preprocess.Certificate.Step (t, _, _)) =
  match[@warning "-4"] node extended (index t) with
  | {Table.operator = Operator.Select; arguments = [_; _]; _} -> true
  | _ -> false

(* The equations [⊢ s = t'] of the read steps of a rewriting lemma, in
   order: [s] the read of the step's array at its index, each rewritten to
   its last rewrite by an earlier read step, as bottom-up rewriting
   presents it, and [t'] the step's result, by the walk of the read down
   the stores of its array ([Read_replay.walk]). A read that passes a
   store, whose index only the word replay proves different, is refused. *)
let read_equations ~control quotation extended steps =
  let rewritten = Hashtbl.create 16 in
  let fuel = List.length steps in
  let rec current fuel a = match Hashtbl.find_opt rewritten a with
    | Some a' when a' <> a && fuel > 0 -> current (fuel - 1) a'
    | Some _ | None -> a in
  List.filter_map (fun (SMT.Preprocess.Certificate.Step (t, t', _)) ->
      let t = index t and t' = index t' in
      let equation = match[@warning "-4"] node extended t with
        | {Table.operator = Operator.Select; arguments = [array; at]; _} ->
            Some (Read_replay.walk ~control ~quotation ~term:(term extended) ~node:(node extended)
                    ~unequal:(fun _ _ -> None) (current fuel (index array)) (current fuel (index at)) t')
        | _ -> None in
      Hashtbl.replace rewritten t t';
      equation) steps

(* [⊢ u = u'] for [u] rewritten bottom up by the equations of read steps
   ([read_equations]). *)
let read_rewriting ~control equations term =
  let rewrite term =
    let reads equation = alpha_equal (Syntax.left_side (conclusion equation)) term in
    match List.find_opt reads equations with
    | Some equation -> equation
    | None -> Refusal.refuse "no read step" in
  Conversion.try_conversion (Conversion.depth_conversion ~control rewrite) term

(* Falsity from the clause [¬r ∨ r'] of a rewriting lemma by the steps of
   its certificate, bottom up: for each step from [t] to [t'], [t] with its
   rewritten arguments, as the table denotes a node ([Smt_terms.denote]),
   by congruence from their equations ([congruent]), and that to [t'] by
   the step's rule: a propositional tautology ([tautology]), or a rewrite
   of the simplification of arithmetic closed by the [environment]'s laws
   ([arithmetic_step]), which a comparison takes at once, and an equation
   when it is no tautology; so [⊢ r = r'], against the clause's hypotheses
   [r] and [¬r'], or, given the [target] [r'], [r'] from [r] when no step is
   classical. A node rewritten again is followed to its last rewrite. The
   excluded middles on which classical steps rest are discharged from the
   refutation ([Propositional_chaining.discharge_excluded]). A step of
   a term that is neither a formula nor of an arithmetic sort, a
   conditional, a rewrite of arithmetic without the [environment], a step
   of an arithmetic sort that is no such rewrite, or a formula's step whose
   rule is neither, is refused with the rewrite it names, and the lemma is
   replayed as a whole instead. *)
(* The most nodes [conditional_values] visits below a step's nodes. *)
let conditional_reach = 256

(* The values of the conditions of the conditionals among at most
   [conditional_reach] nodes below the positions given, each once, in the
   order found, with their instances: the value [v] of each conditional
   whose condition is the tester at [v] that quotation writes
   ([conditional_condition]). *)
let conditional_values quotation extended positions =
  let seen = Hashtbl.create 16 and values = ref [] in
  let rec visit budget = function
    | [] -> ()
    | _ :: _ when budget = 0 -> ()
    | at :: rest when Hashtbl.mem seen at -> visit budget rest
    | at :: rest ->
        Hashtbl.replace seen at ();
        let reached = node extended at in
        (match[@warning "-4"] reached with
         | {Table.operator = Operator.IfThenElse; arguments = [condition; _; _]; _} ->
             (match conditional_tester quotation (Some (node extended (index condition))) with
              | Some (instance, value) when not (List.mem_assoc value !values) ->
                  values := (value, instance) :: !values
              | Some _ | None -> ())
         | _ -> ());
        visit (budget - 1) (List.map index reached.Table.arguments @ rest) in
  visit conditional_reach positions;
  List.rev !values

(* The most values whose cases [by_conditions] splits on. *)
let conditional_split_limit = 4

(* [⊢ left = right] by the cases of the values [values] of the conditions
   of conditionals ([conditional_values]), each by its instance's cases law:
   under each assignment of constructors to them, each side with each value
   replaced by its constructor and each case analysis at a constructor of
   their instances reduced by the eliminator's equation ([eliminate]),
   bottom up, so that a conditional is the branch its condition selects,
   and the reduced sides related by [rule], which also gives the formulas
   [q] of the hypotheses [q ∨ ¬q] it rests on; the cases are discharged at
   grade I. *)
let by_conditions ~control ~avoid values rule left right =
  if List.length values > conditional_split_limit then
    refuse (Printf.sprintf "a rewrite splits on the conditions of more than %d conditionals"
              conditional_split_limit);
  let statement = Syntax.make_equation (left, right) and excluded = ref [] in
  let rec split cases = function
    | (value, instance) :: rest ->
        by_cases ~avoid ~target:(Some statement) instance value (fun _ _ case ->
            split ((case, instance) :: cases) rest)
    | [] ->
        let reduction term =
          match List.find_opt (fun (case, _) -> alpha_equal (Syntax.left_side (conclusion case)) term) cases with
          | Some (case, _) -> case
          | None ->
              let reduced = match List.rev (snd (Syntax.strip_applications term)) with
                | last :: _ ->
                    List.find_map (fun (_, (instance : Smt_terms.instance)) ->
                        if Array.exists (fun (constructor, _) -> alpha_equal constructor last) instance.constructors
                        then eliminate instance.datatype term else None) cases
                | [] -> None in
              match reduced with
              | Some law -> law
              | None -> Refusal.refuse "no case analysis at a constructor" in
        let reduce term = Conversion.try_conversion (Conversion.depth_conversion ~control reduction) term in
        let left' = reduce left and right' = reduce right in
        let l = Syntax.right_side (conclusion left') and r = Syntax.right_side (conclusion right') in
        let ruled, classical = if alpha_equal l r then Conversion.reflexive l, [] else rule l r in
        excluded := classical @ !excluded;
        transitivity left' (transitivity ruled (Conversion.sym right')) in
  let proof = split [] values in
  proof, !excluded

let stepwise ?environment ~control ~context ~bound ~target quotation extended clause r r' steps =
  let rewritten = Hashtbl.create 64 and excluded = ref [] in
  let fuel = List.length steps in
  (* The last rewrite of a node, and its equation, by at most [fuel] steps. *)
  let rec last fuel a =
    match Hashtbl.find_opt rewritten a with
    | Some (a', proof) when a' <> a && fuel > 0 ->
        (match last (fuel - 1) a' with
         | Some (a'', further) -> Some (a'', transitivity proof further)
         | None -> Some (a', proof))
    | Some _ | None -> None in
  let step (SMT.Preprocess.Certificate.Step (t, t', _)) =
    let t = index t and t' = index t' in
    let source = term extended t and result = term extended t' in
    let node = node extended t in
    let formula = type_equal (type_of source) prop_type in
    let arguments = List.map (fun a -> let a = index a in a, last fuel a) node.Table.arguments in
    let position (a, rewrite) = match rewrite with Some (a', _) -> a' | None -> a in
    (* The node as the step rewrites it, its arguments rewritten first:
       bottom-up rewriting folds [1 + 1 + 1 = 0] to [3 = 0] and only then
       decides an equation between numerals. *)
    let reread = {node with Table.arguments = List.map (fun a -> natural (position a)) arguments} in
    let rewrite = arithmetic_rewrite extended reread in
    let named = Option.value rewrite ~default:"a rewrite" in
    (* The conditionals that the step rewrites, as the node or one of its
       arguments, and those below it, whose conditions' values a rule that
       does not relate the sides as they stand splits on. *)
    let conditional at = match[@warning "-4"] extended_node extended at with
      | {Table.operator = Operator.IfThenElse; _} -> true
      | _ -> false in
    let operands = List.map position arguments in
    let direct = conditional t || conditional t' || List.exists conditional operands in
    let values = List.map (fun (value, instance) -> term extended value, instance)
        (conditional_values quotation extended (t :: t' :: operands)) in
    if not formula && not (numeric (Some node)) && not direct then
      refuse (named ^ " rewrites a term that is neither a formula nor of an arithmetic sort");
    let equations = List.filter_map (fun (a, rewrite) ->
        Option.map (fun (a', proof) -> term extended a, term extended a', proof) rewrite) arguments in
    let moved =
      if List.is_empty equations then Conversion.reflexive source
      else congruent equations source (Smt_terms.denote quotation (term extended) reread) in
    let rebuilt = Syntax.right_side (conclusion moved) in
    let by_arithmetic what left right = match environment with
      | Some environment -> arithmetic_step ~environment ~context ~bound what left right, []
      | None -> refuse (what ^ " needs the goal's arithmetic laws") in
    let rule left right = match[@warning "-4"] rewrite, node.Table.operator with
      | _ when alpha_equal left right -> Conversion.reflexive left, []
      | Some what, Operator.Equal when formula ->
          (match tautology ~control ~context ~bound left right with
           | ruled -> ruled
           | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> by_arithmetic what left right)
      | Some what, _ when formula || numeric (Some node) -> by_arithmetic what left right
      | Some what, _ -> refuse (what ^ " rewrites a term that is neither a formula nor of an arithmetic sort")
      | None, _ when not formula ->
          refuse "a rewrite of a term of an arithmetic sort that is no simplification of arithmetic is not replayed"
      | None, _ -> tautology ~control ~context ~bound left right in
    (* In each case of the conditions, a formula may have become a
       comparison or an equation of numerals, which the arithmetic laws
       decide, beside connectives of truth and falsity: each side is then
       proved [⊤] or [⊥] by a tautology or by those laws, and the two
       values agree. *)
    let valued side =
      let attempts = [(fun () -> tautology ~control ~context ~bound side Syntax.truth_term);
                      (fun () -> tautology ~control ~context ~bound side Syntax.falsity_term)]
                     @ if Option.is_some environment then
                       [(fun () -> by_arithmetic named side Syntax.truth_term);
                        (fun () -> by_arithmetic named side Syntax.falsity_term)]
                     else [] in
      List.find_map (fun attempt ->
          match attempt () with
          | proved -> Some proved
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) attempts in
    let case left right = match rule left right with
      | ruled -> ruled
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _ as refusal) when formula ->
          match valued left, valued right with
          | Some (l, excluded), Some (r, excluded')
            when alpha_equal (Syntax.right_side (conclusion l)) (Syntax.right_side (conclusion r)) ->
              transitivity l (Conversion.sym r), excluded @ excluded'
          | _ -> raise refusal in
    let split () =
      by_conditions ~control ~avoid:(context @ free_variables rebuilt @ free_variables result) values case
        rebuilt result in
    let ruled, classical =
      if direct && not (List.is_empty values) then split ()
      else match rule rebuilt result with
        | ruled -> ruled
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) when not (List.is_empty values) -> split () in
    excluded := classical @ !excluded;
    Hashtbl.replace rewritten t (t', transitivity moved ruled) in
  List.iter step steps;
  let r = index r and r' = index r' in
  let equation = match last fuel r with
    | Some (final, proof) when final = r' -> proof
    | Some _ | None when r = r' -> Conversion.reflexive (term extended r)
    | Some _ | None -> refuse "a rewriting lemma's steps do not rewrite its formula to its result" in
  match given clause (term extended r), target with
  | Some premise, Some _ when List.is_empty !excluded ->
      contradict ~target "a rewriting lemma" clause (equality_modus_ponens equation premise)
  | Some premise, (Some _ | None) ->
      Propositional_chaining.discharge_excluded !excluded
        (contradict ~target:None "a rewriting lemma" clause (equality_modus_ponens equation premise))
  | None, (Some _ | None) -> refuse "a rewriting lemma's formula is not a hypothesis of its clause"

(* Whether a divisor node is a positive integer numeral, the only divisor by
   which the engine axiomatises a quotient or remainder by its bounds
   ([Logic.SMT.Linear.Terms.numeral_divisor]). *)
let positive_numeral = function[@warning "-4"]
  | Some {Table.operator = Operator.Numeral k; arguments = []; sort = Sort.Integer} ->
      Z.sign (Graded_rational.numerator k) > 0
  | Some _ | None -> false

(* The body of the existential [statement] at [witness], opened as
   [Clausal_refutation] opens the evidence of a declared fresh variable. *)
let open_existential statement witness =
  match Syntax.as_exists statement with
  | Some (bound, body) ->
      Syntax.right_side (conclusion (Conversion.beta_conversion
                                       (make_application (make_abstraction (bound, body), witness))))
  | None -> refuse "an instance names more witnesses than its fact binds"

(* [q ⊢ ∃y. ψ] for the fact [q] specialised at the [terms] and opened at
   the first [place] witnesses: [q] itself specialised at the terms first,
   and then the assumption that each witness so far meets its existential
   (its declared assumption), opened at it. *)
let witness_evidence fact terms witnesses place =
  let rec opened evidence = function
    | [] -> evidence
    | witness :: rest ->
        opened (Conversion.assumption (open_existential (conclusion evidence) witness)) rest in
  opened (Logic.specialise_list terms (Conversion.assumption fact)) (List.filteri (fun j _ -> j < place) witnesses)

(* The Skolem witnesses of a refutation, by position: each fresh constant
   of a lemma [Skolem k ws], whose clause is [q ∨ ¬b] for the atom [q] of
   the fact numbered [k] and its matrix's instance [b] at [ws], with the
   fact's number, the witnesses and its place among them. A constant
   chosen twice is refused. *)
let skolem_witnesses proof =
  let chosen = Hashtbl.create 4 in
  List.iter (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Skolem (k, witnesses)) ->
          List.iteri (fun place w ->
              let w = index w in
              if Hashtbl.mem chosen w then refuse "a fresh constant is a Skolem witness twice";
              Hashtbl.add chosen w (index k, witnesses, place)) witnesses
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> ()) proof;
  chosen

(* The choice [∃w̄. q ∨ ¬b] of the Skolem witnesses [witnesses] of the
   fact [q], whose matrix's instance at them is [b]: the hypothesis whose
   witnesses the refutation opens, and which [close_skolem] discharges. *)
let skolem_choice fact witnesses matrix =
  List.fold_right (fun w body -> Syntax.make_exists (w, body)) witnesses
    (Syntax.make_disjunction (fact, Syntax.make_negation matrix))

(* [⊢ ∃w̄. q ∨ ¬b] under the choice itself, opened at the first [place]
   witnesses, as [witness_evidence] opens an instance's. *)
let skolem_evidence choice witnesses place =
  let rec opened evidence = function
    | [] -> evidence
    | witness :: rest -> opened (Conversion.assumption (open_existential (conclusion evidence) witness)) rest in
  opened (Conversion.assumption choice) (List.filteri (fun j _ -> j < place) witnesses)

(* Falsity from the hypotheses of a Skolem clause [q ∨ ¬b], [¬q] and [b],
   and the declared assumption of its last witness, which is that clause
   itself; or [q] when it is the [target]. The node [b] must be the fact's
   matrix at the witnesses. *)
let skolem ~target extended literals witnesses =
  match[@warning "-4"] literals with
  | [Engine.Positive a; Engine.Negative b] ->
      let fact = term extended (index a) and matrix = term extended (index b) in
      let witnesses = List.map (fun at -> term extended (index at)) witnesses in
      if not (alpha_equal (conclusion (Logic.specialise_list witnesses (Conversion.assumption fact))) matrix) then
        refuse "a Skolem clause's matrix is not its fact's at its witnesses";
      let chosen = Conversion.assumption (Syntax.make_disjunction (fact, Syntax.make_negation matrix)) in
      let denied part = Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation part)))
          (Conversion.assumption part) in
      let unmet = Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation matrix)))
          (Conversion.assumption matrix) in
      (match target with
       | Some statement when alpha_equal statement fact ->
           Logic.disj_cases chosen (Conversion.assumption fact) (Logic.contradiction fact unmet)
       | Some _ | None ->
           Logic.disj_cases chosen (denied fact) unmet)
  | _ -> refuse "a Skolem clause is not its fact's atom true or its matrix false at its witnesses"

(* [⊢ p ∨ ¬p] for [p] that the checker's decision test accepts: a
   propositional combination of atoms that [decide] decides, by cases on
   its parts' decisions, each case closed intuitionistically; nothing
   otherwise. *)
let rec decided ~decide ~control ~context p =
  let parts = match Syntax.connective p with
    | Truth | Falsity -> Some []
    | Neg a -> Some [a]
    | Conj (a, b) | Disj (a, b) | Imp (a, b) -> Some [a; b]
    | Eq (a, b) when type_equal (type_of a) prop_type -> Some [a; b]
    | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None in
  match parts with
  | None -> decide p
  | Some parts ->
      let excluded = Syntax.make_disjunction (p, Syntax.make_negation p) in
      let closed assumed =
        let goal = {(Tactics.mk_goal ~bound:World.intuitionistic ~ctx:(context @ free_variables p) excluded) with
                    asl = List.map (fun part -> "", Conversion.assumption part) assumed} in
        match Iprover.iprover ~depth:propositional_depth ~control [] goal with
        | [], justify -> Some (justify [])
        | _ :: _, _ -> None in
      let rec split assumed = function
        | [] -> closed assumed
        | part :: rest ->
            Option.bind (decided ~decide ~control ~context part) (fun decision ->
                Option.bind (split (part :: assumed) rest) (fun positive ->
                    Option.map (Logic.disj_cases decision positive)
                      (split (Syntax.make_negation part :: assumed) rest))) in
      split [] parts

(* [¬¬p ⊢ p] by the shape of [p] ({!Schemas.stable}), which covers the
   checker's stability test, with the propositions that [decided] decides;
   nothing otherwise. *)
let stable ~decide ~control ~context p = Schemas.stable ~decided:(decided ~decide ~control ~context) p

(* A quoted term of a type, outside every binder. *)
let inhabitant quotation ty =
  let rec find position =
    if position >= Smt_terms.size quotation then
      raise (Lacking_laws "a Skolem witness's type has no term among the assertions to stand for it")
    else if not (Smt_terms.under_binder quotation position)
         && type_equal (type_of (Smt_terms.term quotation position)) ty then Smt_terms.term quotation position
    else find (position + 1) in
  find 0

(* Falsity without the choice [∃w̄. q ∨ ¬b] of a Skolem lemma, from falsity
   under it: the choice failing gives [¬¬b] at every [w̄], so [b] where its
   matrix is stable ([stable]), or by reductio where the bound admits C;
   so the fact [q], which with any quoted terms of the witnesses' types
   makes the choice hold. *)
let close_skolem ~decide ~control ~context ~bound quotation theorem (choice, fact, witnesses, matrix) =
  if not (List.exists (alpha_equal choice) (hypotheses theorem)) then theorem
  else
    let instance terms = conclusion (Logic.specialise_list terms (Conversion.assumption fact)) in
    let unchosen = Logic.not_elim (Logic.not_intro (Logic.discharge choice theorem)) in
    let denied = Syntax.make_negation matrix in
    let doubly = Logic.not_intro (Logic.discharge denied (Logic.modus_ponens unchosen
        (Logic.exists_chain choice witnesses (Logic.right_disjunction fact (Conversion.assumption denied))))) in
    let restored = match stable ~decide ~control ~context matrix with
      | Some restored -> restored
      | None when World.leq World.classical bound ->
          Schemas.reductio matrix (Logic.modus_ponens (Logic.not_elim (Conversion.assumption (conclusion doubly)))
                                     (Conversion.assumption denied))
      | None ->
          raise (Lacking_laws "a Skolem witness needs its fact's matrix stable under double negation, \
                               which no law decides at the goal's grade, or grade C") in
    let held = Logic.modus_ponens (Logic.discharge (conclusion doubly) restored) doubly in
    let universal = Logic.generalise_list witnesses held in
    let terms = List.map (fun w -> inhabitant quotation (type_of w)) witnesses in
    Logic.modus_ponens unchosen
      (Logic.exists_chain choice terms
         (Logic.left_disjunction universal (Syntax.make_negation (instance terms))))

(* Falsity from the hypotheses of an instance clause [¬q ∨ i]: the fact [q],
   the closed universal that its atom stands for, and the denial of [i], by
   ∀-elimination of [q] at the terms of the instance's nodes, in binder
   order, and ¬-elimination, or that instance itself when it is the
   [target]. The checker has matched the node of [i]
   against the fact's matrix with each bound variable replaced by its
   term's node; [i]'s term must be the specialised fact itself. No term of
   a node under a binder is read, so each term's free variables are those
   of the quoted ones.

   A fact [∀x̄. ∃ȳ. φ] with witness variables is specialised at the terms
   and opened at the terms of the instance's witnesses, fresh variables
   declared with [witness_evidence] ([instance_witnesses]): [i] is then the
   declared assumption of the last witness, which ∃-elimination discharges
   once the refutation is complete. *)
let instance ~target extended literals terms witnesses =
  match[@warning "-4"] literals with
  | [Engine.Negative fact; Engine.Positive instance] ->
      let fact = term extended (index fact) and instance = term extended (index instance) in
      let specialised = Logic.specialise_list (List.map (fun at -> term extended (index at)) terms)
          (Conversion.assumption fact) in
      let witnesses = List.map (fun at -> term extended (index at)) witnesses in
      let proved = match witnesses with
        | [] ->
            if not (alpha_equal (conclusion specialised) instance) then
              refuse "an instance is not its fact specialised at its terms";
            specialised
        | _ :: _ ->
            if not (alpha_equal (List.fold_left open_existential (conclusion specialised) witnesses) instance)
            then refuse "an instance is not its fact specialised at its terms and opened at its witnesses";
            Conversion.assumption instance in
      (match target with
       | Some statement when alpha_equal statement instance -> proved
       | Some _ | None ->
           Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation instance))) proved)
  | _ -> refuse "an instance clause is not its fact's atom false or its instance true"

(* Why an acyclicity lemma over the cycle [path] is a gap in replay, read
   from the nodes alone, as [acyclic] would refuse it: a read step that
   does not follow the field step to the array it reads, a cycle through
   the constructions of several datatype instances that are not the sorts
   of one group at one instance ([cycle_group]) or the segments of a cycle
   through a nested datatype ([nested_segments]), through a nested
   container whose membership has no equation at a step's constructor
   ([membership_at]), or through the constructions of an instance whose
   datatype records no subterm relation and belongs to no such group. A
   step at a node that is no construction of a quoted instance, or a cycle
   without a field step, is not a shape the engine emits, and is left to
   replay, which refuses it. *)
let acyclicity_gap quotation node path =
  let is_field = function Engine.Field _ -> true | Engine.Read _ -> false in
  let rec ordered = function
    | [] -> true
    | Engine.Field _ :: Engine.Read _ :: rest -> ordered rest
    | Engine.Field _ :: rest -> ordered rest
    | Engine.Read _ :: _ -> false in
  let located = function
    | Engine.Field (m, k) ->
        (match[@warning "-4"] node m with
         | Some {Table.operator = Operator.Constructor c; _} ->
             Option.map (fun (instance, place) -> instance, place, index k) (Smt_terms.constructor quotation (index c))
         | _ -> None)
    | Engine.Read _ -> None in
  let instance_of step = Option.map (fun (instance, _, _) -> instance) (located step) in
  (* Whether each step through a nested container has its membership
     equation at its constructor ([membership_at]). *)
  let membered (_, segments) = List.for_all (fun (_, inner) -> match inner with
      | None -> true
      | Some (nesting, inner) -> List.for_all (fun ((instance : Smt_terms.instance), place, _) ->
          Option.is_some (membership_at nesting (fst instance.constructors.(place)))) inner) segments in
  match List.find_index is_field path with
  | None -> None
  | Some first ->
      let rotated = List.filteri (fun at _ -> at >= first) path @ List.filteri (fun at _ -> at < first) path in
      if not (ordered rotated) then Some Read_out_of_order
      else match List.filter_map instance_of path with
        | [] -> None
        | (instance : Smt_terms.instance) :: others as instances ->
            let single = List.for_all (fun (other : Smt_terms.instance) -> other.first = instance.first) others in
            if single && Option.is_some instance.subterm then None
            else if List.for_all is_field path && Option.is_some (cycle_group instances) then None
            else
              let steps = List.filter_map located path in
              match if List.for_all is_field path && List.length steps = List.length path
                then nested_segments Fun.id steps else None with
              | Some nested -> if membered nested then None else Some Cycle_without_membership_equations
              | None -> if single then Some Cycle_without_subterm_relation else Some Cycle_across_instances

(* How replay meets a leaf: [Ok] its replayer, which proves falsity from
   the hypotheses of the leaf's clause given the clause's kernel literals
   and node literals, or [Error] the refusal, by its class. The early gate
   ([unsupported]) and replay share this one classification, whose matches
   over leaves and the operators of definitional clauses name every
   constructor. [node] reads the node at a position of
   the extended table, as [lookup], of [quotation] extended by the
   certificate's nodes; [arithmetic] holds the goal's arithmetic laws and
   limits, when given.

   A definitional clause is replayed by the kind of its node:
   - a connective or a proxy, by propositional search;
   - an equation between arithmetic terms, split into its two comparisons,
     by the carrier's order laws ([equation_split]);
   - an integer quotient or remainder by a positive numeral, an integer
     absolute value, and a clause of an equation's split of another shape,
     by the arithmetic method under the carrier's laws, in a span of its
     own;
   - an integer quotient or remainder by any other divisor, a term, zero or
     a negative number (which quotation reads as a negation), whose clauses
     are guarded by the divisor's sign and cite the product of the divisor
     and the quotient, by the same method and span from the laws of
     division at its dividend and divisor
     ([Linear_arithmetic.division_laws]).
   A conditional on the tester that quotation writes for a type of two
   constructors without fields is replayed by the cases of the tested value
   ([conditional_definition]). The clauses of an exclusive or, of any other
   conditional or of a distinctness, and those of a real quotient or an
   integer part, are gaps; a definitional clause of an absent node, of an equation between
   terms that are not arithmetic or of a node without definitional
   clauses is malformed.

   An instance of a quantified fact is replayed by ∀-elimination of the
   fact at its terms ([instance]), and a datatype lemma by the laws of its
   instance ([datatype_lemma]), apart from the acyclicity lemmas that
   [acyclicity_gap] names.

   An unfolding of a membership, or of its denial, is replayed by the
   membership laws of the strings interface ([String_replay]), apart from
   the clauses that [String_replay.refusal] names, a loop by the laws of
   words that meet themselves again, the nonnegativity of a length and the
   length of a concatenation by the carrier's laws from the instances of
   the laws of lengths, the length of a literal and the empty word's by
   those laws, an evaluation by computation, apart from those that
   [String_replay.evaluation_refusal] names, a cycle by the carrier's laws
   from the lengths of its word's components, an association by
   computation and the associativity of appends, and a unification, an
   endpoint, a letter conflict and a split from the front of a comparison
   by the laws of agreeing factors, unless [strings] or
   [String_replay.split_refusal] names why the lemma does not replay; a
   reduction of a slice, a character or a first difference by the laws of
   slices, of first differences and of the length's carrier
   ([String_reduction_replay]), apart from those that
   [String_reduction_replay.refusal] names, a disequality by the laws
   of first differences, and a combination of memberships with no common
   word by the laws of common languages and the search that finds none,
   apart from those that [String_replay.no_common_word_refusal] names. A
   clause that one of those predicates names is refused before any
   interface it would read is asked for, since no registration would
   replay it: as malformed when it has a shape that the engine never sends,
   and for its context when it holds only of words over SMT-LIB's
   alphabet and no asserted membership puts its word there; [strings]
   names an interface that the lemma's replay lacks.

   A bit-blasting lemma, a gate or a link of the telescope, is replayed at
   the source words of the machine-words interface ([Word_replay]), and the
   unit clause of an equation of words that linear forms decide
   propositionally over the hypothesis rewritten by that decision
   ([Word_replay.decided_equation]), unless [words] names the interface
   they lack. *)
let replayer ?arithmetic ?(strings = fun _ -> Some "a string lemma needs the strings interface")
    ?(words = Some "a lemma on machine words needs the words of the bit-vector theory's interface")
    ?asserted quotation node leaf =
  let with_laws what replay = match arithmetic with
    | Some (environment, limits) -> Ok (replay environment limits)
    | None -> Error (Laws (what ^ " needs the goal's arithmetic laws")) in
  (* A string lemma: the refusal that its kind's predicate names, read from
     the nodes, then the interface its replay lacks, then its replayer. *)
  let string_leaf lemma refusal replay = match refusal, strings lemma with
    | Some refusal, _ -> Error refusal
    | None, Some reason -> Error (Interface reason)
    | None, None -> replay () in
  let malformed = Option.map (fun reason -> Malformed reason) in
  let excluded = Option.map (function
      | String_replay.Shape reason -> Malformed reason
      | String_replay.Alphabet reason -> Context reason) in
  (* The arithmetic method, run on a definitional clause that its laws do
     not close by instantiation, is a span of its own, named [span], so
     that a trace counts where it runs. *)
  let search ?facts ~span what environment s clause =
    Proof_trace.span Proof_trace.Engine span (fun () ->
        arithmetic_refutation ?facts ~what ~arithmetic:environment ~context:s.context ~bound:s.bound clause) in
  let definition =
    let what = "an arithmetic definition" in
    with_laws what (fun environment _ s clause _ ->
        search ~span:"smt arithmetic definition" what environment s clause) in
  (* The clauses of a quotient by a divisor term are guarded by the
     divisor's sign, so the laws of division at the quotient's dividend and
     divisor, each under the sign it needs, are given as facts. A clause
     that they do not refute while its carrier lacks one of them, such as
     the laws of a negative divisor, is a gap in the goal's laws. *)
  let divided at =
    let what = "an arithmetic definition by a divisor term" in
    with_laws what (fun environment _ s clause _ ->
        let facts, lacking = Linear_arithmetic.division_laws environment ~context:s.context ~bound:s.bound
            [term s.extended (index at)] in
        match search ~facts ~span:"smt arithmetic definition" what environment s clause with
        | proof -> proof
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) when not (List.is_empty lacking) ->
            raise (Lacking_laws (what ^ " needs laws of division that its carrier lacks: "
                                 ^ String.concat "; " lacking))) in
  (* The clauses of a divisibility test [k ∣ x] relate it to [x mod k = 0],
     by the law that reads the relation as the carrier's divisibility
     ([Linear_arithmetic.divisibility_law]), given as its two implications,
     with which the arithmetic method reads the remainder. *)
  let tested at =
    let what = "the definition of a divisibility test" in
    with_laws what (fun environment _ s clause _ ->
        let test = term s.extended (index at) in
        match Linear_arithmetic.divisibility_law environment ~context:s.context ~bound:s.bound test with
        | None -> raise (Lacking_laws (what ^ " needs a law d ∣ n ⇔ n mod d = 0 at the carrier of its divisor"))
        | Some law ->
            let held = Syntax.left_side (conclusion law) and remainder = Syntax.right_side (conclusion law) in
            let implied premise equation =
              Logic.discharge premise (equality_modus_ponens equation (Conversion.assumption premise)) in
            let facts = [implied held law; implied remainder (Conversion.sym law)] in
            search ~facts ~span:"smt arithmetic definition" what environment s clause) in
  (* The clauses of an integer part [f x], [x - c (f x) ≥ 0] and
     [x - c (f x) < 1] for the integer cast [c], follow from the floor law
     that reads [f] as the floor of the carrier of [x]
     ([Linear_arithmetic.floor_law]), [c (f x) ≤ x ∧ x < c (f x + 1)], given
     as its conjuncts with the cast of [f x + 1] distributed
     ([Linear_arithmetic.distributed_cast]), together with any [extra]
     facts. A clause that they do not refute while the cast's laws are not
     had is a gap in the goal's laws. *)
  let by_floor ~what ?(extra = []) environment s clause part =
    match Linear_arithmetic.floor_law environment ~context:s.context ~bound:s.bound part with
    | None -> raise (Lacking_laws (what ^ " needs a law c (f x) ≤ x ∧ x < c (f x + 1) at the carrier of its argument"))
    | Some law ->
        let below = Logic.left_conjunct law and above = Logic.right_conjunct law in
        let _, successor = Syntax.destruct_application (conclusion above) in
        let distributed = Linear_arithmetic.distributed_cast environment ~context:s.context ~bound:s.bound successor in
        match search ~facts:(extra @ below :: above :: Option.to_list distributed) ~span:"smt arithmetic definition"
                what environment s clause with
        | proof -> proof
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) when Option.is_none distributed ->
            raise (Lacking_laws (what ^ " needs the laws by which its integer cast distributes over a sum and one")) in
  let floored at =
    let what = "the definition of an integer part" in
    with_laws what (fun environment _ s clause _ -> by_floor ~what environment s clause (term s.extended (index at))) in
  (* The clauses of an integer test [P x], which the engine reads as
     [x = c (f x)] with the clauses of the integer part [f x], follow from
     the law that reads [P] as the integer test of the carrier of [x]
     ([Linear_arithmetic.integral_law]), [P x ⇔ c (f x) = x], given as its
     two implications, with the floor law at [f x]. *)
  let integral at =
    let what = "the definition of an integer test" in
    with_laws what (fun environment _ s clause _ ->
        let test = term s.extended (index at) in
        match Linear_arithmetic.integral_law environment ~context:s.context ~bound:s.bound test with
        | None -> raise (Lacking_laws (what ^ " needs a law P x ⇔ c (f x) = x at the carrier of its argument"))
        | Some law ->
            let equation = Syntax.right_side (conclusion law) in
            let implied premise equivalence =
              Logic.discharge premise (equality_modus_ponens equivalence (Conversion.assumption premise)) in
            let extra = [implied test law; implied equation (Conversion.sym law)] in
            let _, part = Syntax.destruct_application (Syntax.left_side equation) in
            by_floor ~what ~extra environment s clause part) in
  let split =
    let what = "the split of an arithmetic equation" in
    with_laws what (fun environment _ s clause _ ->
        match equation_split ~target:s.target ~orders:s.orders clause with
        | Some proof -> proof
        | None -> search ~span:"smt arithmetic equation split" what environment s clause) in
  (* A string lemma that [replay] replays by the laws of slices, of first
     differences and of the length's carrier, the last by [arithmetic]. *)
  let by_reduction what replay = with_laws what (fun environment _ setting clause _ ->
      match setting.strings with
      | Some strings ->
          let arithmetic statement facts =
            arithmetic_proof ~facts ~what ~arithmetic:environment ~context:setting.context ~bound:setting.bound
              statement clause in
          replay ~target:setting.target (Lazy.force strings) ~arithmetic ~term:(term setting.extended)
            ~node:(extended_node setting.extended) clause
      | None -> refuse (what ^ " has no string replay")) in
  match leaf with
  | Basic.Congruence steps ->
      Ok (fun s _ literals ->
          congruence ~control:s.control ~arithmetic:(Option.map fst arithmetic) ~context:s.context
            ~bound:s.bound ~target:s.target s.quotation s.extended literals steps)
  | Basic.Rewrite (SMT.Preprocess.Certificate.Equivalent (r, r', steps)) ->
      Ok (fun s clause _ ->
          (* The word steps, and the reads among them, replay at the
             quotation's words; reads without words by their walks down the
             stores; and the rest step by step, where each is a tautology
             over its shared subterms or a step of the simplification of
             arithmetic, and otherwise propositionally over the rewritten
             hypotheses as a whole. *)
          let node = extended_node s.extended in
          let rewrite = match s.words with
            | Some replay when List.exists (Word_replay.word_step ~node) steps ->
                Some (Word_replay.rewriting replay (Word_replay.equations replay ~node steps))
            | Some _ | None when List.exists (read_step s.extended) steps ->
                Some (read_rewriting ~control:s.control
                        (read_equations ~control:s.control s.quotation s.extended steps))
            | Some _ | None -> None in
          let whole () =
            propositional ?rewrite ~control:s.control ~context:s.context ~bound:s.bound ~target:s.target
              "a rewriting lemma" clause in
          match rewrite with
          | None ->
              (match stepwise ?environment:(Option.map fst arithmetic) ~control:s.control
                       ~context:s.context ~bound:s.bound ~target:s.target s.quotation s.extended clause r r'
                       steps with
               | proof -> proof
               | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) ->
                   (match whole () with
                    | proof -> proof
                    | exception (Failure whole_reason | Kernel.Refused whole_reason | Refusal.Refused whole_reason) -> Refusal.refuse (reason ^ "; as a whole, " ^ whole_reason)))
          | Some _ -> whole ())
  | Basic.Rewrite (SMT.Preprocess.Certificate.Definition (at, _)) ->
      (match node at with
       | None -> Error (Malformed "a definitional clause names an absent node")
       | Some {Table.operator; arguments; _} ->
           match operator, List.map node arguments with
           | (Operator.Truth | Operator.Falsity | Operator.Not | Operator.And | Operator.Or | Operator.Implies
             | Operator.Iff | Operator.Proxy), _ ->
               Ok (fun s clause _ ->
                   definitional ~control:s.control ~context:s.context ~bound:s.bound ~target:s.target
                     (List.map (fun a -> term s.extended (index a)) arguments) clause)
           | (Operator.IntegerDivide | Operator.Modulo), [_; divisor] when positive_numeral divisor -> definition
           | (Operator.IntegerDivide | Operator.Modulo), [_; _] -> divided at
           | Operator.Absolute, _ -> definition
           | Operator.Equal, [x; y] when numeric x && numeric y -> split
           | Operator.Equal, _ ->
               Error (Malformed "a definitional clause names an equation between terms that are not arithmetic")
           | Operator.Xor, _ -> Error (Gap Exclusive_or_definition)
           | Operator.IfThenElse, [condition; _; _] when conditional_condition quotation condition ->
               Ok (fun s clause _ ->
                   conditional_definition ~control:s.control ~context:s.context ~bound:s.bound ~target:s.target
                     s.quotation s.extended (index at) clause)
           | Operator.IfThenElse, _ -> Error (Gap Conditional_definition)
           | Operator.Distinct, _ -> Error (Gap Distinctness_definition)
           | Operator.Divide, _ -> Error (Gap Quotient_definition)
           | Operator.ToInteger, [_] -> floored at
           | Operator.ToInteger, _ ->
               Error (Malformed "a definitional clause names an integer part of other than one term")
           | Operator.IsInteger, [_] -> integral at
           | Operator.IsInteger, _ ->
               Error (Malformed "a definitional clause names an integer test of other than one term")
           | Operator.Divisible _, [_] -> tested at
           | Operator.Divisible _, _ ->
               Error (Malformed "a definitional clause names a divisibility test of other than one term")
           | (Operator.IntegerDivide | Operator.Modulo | Operator.Constant _ | Operator.Function _
             | Operator.Numeral _ | Operator.Add | Operator.Negate | Operator.Subtract | Operator.Multiply
             | Operator.LessEqual | Operator.Less | Operator.GreaterEqual | Operator.Greater | Operator.ToReal
             | Operator.Select | Operator.Store | Operator.ConstantArray _ | Operator.Constructor _
             | Operator.Selector _ | Operator.Tester _ | Operator.Bits _ | Operator.Text _ | Operator.Bound _
             | Operator.Quantifier _), _ ->
               Error (Malformed "a definitional clause names a node that has no definitional clauses"))
  | Basic.Farkas weighted ->
      with_laws "an arithmetic lemma" (fun environment limits s clause _ ->
          farkas ~arithmetic:environment ~context:s.context ~bound:s.bound ~limits ~target:s.target
            s.quotation s.extended clause weighted)
  | Basic.Integer tree ->
      with_laws "an arithmetic lemma" (fun environment limits s clause literals ->
          integer ~arithmetic:environment ~context:s.context ~bound:s.bound ~limits ~control:s.control
            s.quotation s.extended clause literals tree)
  | Basic.Instance (_, terms, witnesses) ->
      Ok (fun s _ literals -> instance ~target:s.target s.extended literals terms witnesses)
  | Basic.Skolem (_, witnesses) -> Ok (fun s _ literals -> skolem ~target:s.target s.extended literals witnesses)
  | Basic.Product {Nonlinear.leaf_certificate = certificate; _} ->
      with_laws "an arithmetic lemma" (fun environment limits s clause literals ->
          product ~arithmetic:environment ~context:s.context ~bound:s.bound ~limits s.quotation s.extended
            clause literals certificate)
  | Basic.Array lemma ->
      Ok (fun s clause literals ->
          array_lemma ~control:s.control ~target:s.target s.quotation s.extended literals clause lemma)
  | Basic.Datatype lemma ->
      let gap = match lemma with
        | SMT.Datatypes.Certificate.Acyclic path -> acyclicity_gap quotation node path
        | SMT.Datatypes.Certificate.Injective _ | SMT.Datatypes.Certificate.Clash _
        | SMT.Datatypes.Certificate.Exhaustive _ | SMT.Datatypes.Certificate.Test _
        | SMT.Datatypes.Certificate.Project _ | SMT.Datatypes.Certificate.Projected _
        | SMT.Datatypes.Certificate.Eta _ | SMT.Datatypes.Certificate.Expand _ -> None in
      (match gap with
       | Some gap -> Error (Gap gap)
       | None ->
           Ok (fun s clause literals ->
               let avoid = s.context @ List.concat_map (fun literal -> free_variables (Clause.hypothesis literal)) clause in
               datatype_lemma ~signature:s.signature ~avoid ~target:s.target s.quotation s.extended literals clause
                 lemma))
  | Basic.Blast lemma ->
      (match words with
       | Some reason -> Error (Interface reason)
       | None ->
           Ok (fun s clause _ -> match s.words with
               | Some replay -> Word_replay.lemma replay ~link_atom:s.atom lemma clause
               | None -> refuse "a bit-blasting lemma has no bit-blasting replay"))
  | Basic.WordEquation ->
      (match words with
       | Some reason -> Error (Interface reason)
       | None ->
           Ok (fun s clause literals -> match[@warning "-4"] s.words, literals with
               | Some replay, [Engine.Positive at | Engine.Negative at] ->
                   let decided =
                     Word_replay.decided_equation replay
                       ~node:(extended_node s.extended) (index at) in
                   propositional ~rewrite:(Word_replay.rewriting replay [decided])
                     ~control:s.control ~context:s.context ~bound:s.bound ~target:s.target
                     "a word equation" clause
               | Some _, _ -> refuse "a word equation lemma is not a unit clause"
               | None, _ -> refuse "a word equation has no bit-blasting replay"))
  | Basic.String (Strings.Unfold (m, k) | Strings.UnfoldNegated (m, k) as lemma) ->
      let truth = match[@warning "-4"] lemma with Strings.UnfoldNegated _ -> false | _ -> true in
      string_leaf lemma (excluded (String_replay.refusal ~node ?asserted ~truth m k)) (fun () ->
          Ok (fun s clause _ -> match s.strings with
              | Some replay ->
                  String_replay.unfold (Lazy.force replay) ~term:(term s.extended) ~node:(extended_node s.extended)
                    ~memberships:s.memberships ~truth m k clause
              | None -> refuse "an unfolding has no string replay"))
  | Basic.String (Strings.Loop (direction, s, u, i, j) as lemma) ->
      string_leaf lemma None (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.loop (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) ~constructors:(Smt_terms.constructors setting.quotation)
                    direction s u i j clause
              | None -> refuse "a loop has no string replay"))
  | Basic.String ((Strings.LengthNonnegative _ | Strings.LengthConcatenation _ | Strings.Cycle _) as lemma) ->
      string_leaf lemma None (fun () ->
          let what = "a length lemma" in
          with_laws what (fun environment _ setting clause _ -> match setting.strings with
              | Some replay ->
                  let facts = String_replay.length_facts (Lazy.force replay) ~arithmetic:environment
                      ~term:(term setting.extended) ~node:(extended_node setting.extended) lemma clause in
                  arithmetic_refutation ~facts ~what ~arithmetic:environment ~context:setting.context
                    ~bound:setting.bound clause
              | None -> refuse "a length lemma has no string replay"))
  | Basic.String ((Strings.LengthLiteral _ | Strings.EmptyLength _) as lemma) ->
      string_leaf lemma None (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.length ?target:setting.target (Lazy.force replay) ~term:(term setting.extended)
                    lemma clause
              | None -> refuse "a length lemma has no string replay"))
  | Basic.String (Strings.Evaluate (u, _) as lemma) ->
      string_leaf lemma (malformed (String_replay.evaluation_refusal ~node u)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay -> String_replay.evaluate ?target:setting.target (Lazy.force replay) clause
              | None -> refuse "an evaluation has no string replay"))
  | Basic.String ((Strings.Associate _ | Strings.Unify _ | Strings.EndpointEmpty _ | Strings.EndpointConflict _
                    | Strings.LetterConflict _ | Strings.AtomSplit _ | Strings.LetterSplit _) as lemma) ->
      string_leaf lemma (malformed (String_replay.split_refusal lemma)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.compare ?target:setting.target (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) lemma clause
              | None -> refuse "a comparison has no string replay"))
  | Basic.String (Strings.Reduction (u, k) as lemma) ->
      string_leaf lemma (malformed (String_reduction_replay.refusal ~node u k)) (fun () ->
          by_reduction "a reduction" (fun ~target replay ~arithmetic ~term ~node clause ->
              String_reduction_replay.reduce ?target replay ~arithmetic ~term ~node u k clause))
  | Basic.String (Strings.Disequality (x, y) as lemma) ->
      string_leaf lemma None (fun () ->
          by_reduction "a disequality" (fun ~target replay ~arithmetic ~term ~node:_ clause ->
              String_reduction_replay.disequality ?target replay ~arithmetic ~term x y clause))
  | Basic.String (Strings.StarSlice (m, s) as lemma) ->
      string_leaf lemma (malformed (String_replay.star_slice_refusal ~node m s)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.star_slice (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) m s clause
              | None -> refuse "a slice of a star has no string replay"))
  | Basic.String (Strings.StarAppend m as lemma) ->
      string_leaf lemma (malformed (String_replay.star_append_refusal ~node m)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.star_append (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) m clause
              | None -> refuse "an append in a star has no string replay"))
  | Basic.String (Strings.StarFactor (m, y, k) as lemma) ->
      string_leaf lemma (malformed (String_replay.star_factor_refusal ~node m y)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.star_factor (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) m y k clause
              | None -> refuse "a factor of a star has no string replay"))
  | Basic.String ((Strings.Derive m | Strings.DeriveNegated m) as lemma) ->
      string_leaf lemma (malformed (String_replay.derivation_refusal ~node m)) (fun () ->
          Ok (fun setting clause _ -> match setting.strings with
              | Some replay ->
                  String_replay.derive (Lazy.force replay) ~term:(term setting.extended)
                    ~node:(extended_node setting.extended) m clause
              | None -> refuse "a derivation has no string replay"))
  | Basic.String (Strings.NoCommonWord (x, ms, fuel) as lemma) ->
      string_leaf lemma (excluded (String_replay.no_common_word_refusal ~node ?asserted x ms)) (fun () ->
          Ok (fun s clause _ -> match s.strings with
              | Some replay ->
                  String_replay.no_common_word (Lazy.force replay) ~term:(term s.extended)
                    ~node:(extended_node s.extended) ~memberships:s.memberships x ms fuel clause
              | None -> refuse "a combination of memberships has no string replay"))

module Check = SMT.Certificate.Check

(* A branch of a constructor split, as the checker reads it
   ([Check.check_branches]): the fresh field constants of its constructor
   after the problem's nodes, then their construction and the equation of
   the split node with it ([Check.branch_nodes]), which the problem its
   certificate refutes asserts last ([Check.branch_problem]). *)
type branch = {
  constructor : int;
  appended : Table.node list;
  fields : int list;
  equation : int;
  problem : Check.problem;
  inner : certificate;
}

(* The branches of a split at the node [k] of a problem, for the successive
   constructors of its datatype from the first; none when the node is not of
   a datatype, a certificate that the checker refuses. *)
let branches_of quotation (problem : Check.problem) k branches =
  Smt_terms.generated quotation @@ fun () ->
  let table = problem.terms in
  let size = index (Table.size table) in
  match[@warning "-4"] (Table.node_at table k).Table.sort with
  | Sort.Datatype d ->
      let rec walk c = function
        | Basic.Covered -> []
        | Basic.Branch (ms, inner, rest) ->
            let e = size + List.length ms in
            {constructor = index c;
             appended = Check.branch_nodes problem.datatypes table k d c ms;
             fields = List.init (List.length ms) (fun j -> size + j);
             equation = e + 1;
             problem = Check.branch_problem problem k d c ms;
             inner} :: walk (natural (index c + 1)) rest in
      walk (SMT.Datatypes.Signature.first_constructor problem.datatypes d) branches
  | _ -> []

(* The route's search never breaks a symmetry ([Smt_route.engine]), so a
   refutation that breaks one did not come from it: replaying one would need
   the breaking clauses discharged by the exchange of constants that each
   step admits, which no proposal of the route ever asks for. A split's
   refusal is its first branch's, over the nodes and assertions that the
   branches so far add, read from the [problem] the checker reads, and only
   when a split is met. *)
let rec unsupported_at ?arithmetic ?bound ?computation ~asserted ~prefix ~problem quotation = function
  | Basic.Cases (k, branches) ->
      List.find_map (fun branch ->
          unsupported_at ?arithmetic ?bound ?computation ~asserted:(asserted @ [branch.equation])
            ~prefix:(prefix @ branch.appended) ~problem:(lazy branch.problem) quotation branch.inner)
        (branches_of quotation (Lazy.force problem) k branches)
  | Basic.Symmetric _ ->
      Some (Malformed "the certificate breaks a symmetry of the assertions, which the route's search never does")
  | Basic.Refutation (added, atoms, _, proof) ->
      let words = blast_replay ?computation quotation in
      if List.exists Option.is_none atoms && Option.is_some words then
        Option.map (fun reason -> Interface reason) words
      else if Option.fold ~none:false ~some:(fun bound -> not (World.leq World.classical bound)) bound
              && List.exists (function[@warning "-4"]
                  | LRAT.Lemma (_, _, Basic.Array (Engine.Extensional _)) -> true
                  | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> false) proof
      then Some (Grade {what = "an array extensionality lemma is classical"; world = World.classical})
      else
        let node = lookup quotation (prefix @ added) in
        List.find_map (function
            | LRAT.Lemma (_, _, leaf) ->
                Result.fold ~ok:(fun _ -> None) ~error:Option.some
                  (replayer ?arithmetic ~strings:(string_replay ?computation quotation ~node) ~words
                     ~asserted:(List.map Graded_rational.natural_of_small asserted) quotation node leaf)
            | LRAT.Add _ | LRAT.Delete _ -> None) proof

let unsupported ?arithmetic ?bound ?computation ?(asserted = []) quotation certificate =
  unsupported_at ?arithmetic ?bound ?computation ~asserted ~prefix:[]
    ~problem:(lazy (Smt_terms.problem quotation asserted)) quotation certificate

let extensional_pairs quotation = function
  | Basic.Cases _ | Basic.Symmetric _ -> []
  | Basic.Refutation (added, _, _, proof) ->
      let lemmas = List.filter_map (function[@warning "-4"]
          | LRAT.Lemma (_, _, Basic.Array (Engine.Extensional (a, b, _, _))) -> Some (index a, index b)
          | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> None) proof in
      if List.is_empty lemmas then []
      else match extend quotation added with
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> []
        | extended ->
            List.fold_left (fun pairs (a, b) ->
                match term extended a, term extended b with
                | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> pairs
                | a, b ->
                    if List.exists (fun (a', b') -> alpha_equal a a' && alpha_equal b b') pairs then pairs
                    else pairs @ [a, b]) [] lemmas

(* A flat refutation prepared for replay. *)
type leaf = {
  setting : setting;
  laws : (Algebra_laws.environment * Linear_weights.limits) option;
  missing : Strings.string_lemma -> string option;
  words : string option;
  assertions : (int * thm) list;
  lookup : Graded_rational.natural -> Table.node option;
  variables : int array;
  fresh : (term * thm) list Lazy.t;
  skolems : (term * term * term list * term) list Lazy.t;
  proof : Basic.leaf LRAT.step list;
}

(* The theorems of the asserted memberships, whose words replay puts over
   the alphabet. *)
let memberships quotation assertions =
  List.filter_map (fun (position, theorem) ->
      if position >= Smt_terms.size quotation then None else
      match[@warning "-4"] (Smt_terms.node quotation position).Table.operator with
      | Operator.Text SMT.Strings.Theory.Operator.Member -> Some theorem
      | _ -> None) assertions

(* The order laws of each carrier at the goal's arithmetic laws, proved
   at the first clause that reads them and kept for the session's others. *)
let orders ?arithmetic ~context ~bound () =
  match arithmetic with
  | None -> fun _ -> None
  | Some (environment, _) ->
      let known = ref [] in
      fun ty ->
        match List.find_opt (fun (carrier, _) -> type_equal carrier ty) !known with
        | Some (_, laws) -> laws
        | None ->
            let laws = Linear_arithmetic.order_laws environment ~context ~bound ty in
            known := (ty, laws) :: !known;
            laws

(* A session: a flat refutation, or a constructor split prepared for
   replay, with its node's term and datatype instance, the variables its
   fields avoid, and for each branch, by its constructor's place, its
   session at the fields' variables and the case's equation. *)
type session =
  | Refuting of leaf
  | Splitting of split

and split = {
  value : term;
  instance : Smt_terms.instance;
  avoid : term list;
  arms : (int * (term list -> thm -> session)) list;
}

(* The free variables of the quoted terms, which the variables that replay
   chooses avoid. *)
let quoted_variables quotation =
  List.concat_map (fun position ->
      if Smt_terms.under_binder quotation position then []
      else free_variables (Smt_terms.term quotation position)) (List.init (Smt_terms.size quotation) Fun.id)

(* The terms of the chosen variables of a split's fields at their
   positions, for [extend]. *)
let choosing chosen position = Option.map (fun variable _ -> variable) (List.assoc_opt position chosen)

(* The session of a flat refutation of the problem whose table a split's
   branches extended by the nodes [prefix], with the variables [chosen] for
   their fields by position, in a context that holds them. *)
let leaf ~control ~signature ~context ~bound ?arithmetic ?computation quotation ~assertions ~prefix ~chosen
    (added, atoms, blast, proof) =
  let added = prefix @ added in
  let words = blast_replay ?computation quotation in
  let lookup = lookup quotation added in
  let strings = string_replay ?computation quotation ~node:lookup in
  (* Each index witness of an extensionality lemma, and each witness of
     an instance of a fact with witness variables, is a fresh variable,
     named apart from the context, every quoted term and each other,
     and declared in position order, with its evidence. *)
  let indices = extensional_witnesses proof in
  let instances = instance_witnesses proof in
  let skolems = skolem_witnesses proof in
  let avoid = ref (context @ quoted_variables quotation) in
  let declared = ref [] in
  let expansion = witnesses quotation added proof in
  let extended = ref None in
  let extended_term position = match !extended with
    | Some extended -> term extended position
    | None -> Internal_error.violated "replay read a witness's evidence before extending the table" in
  (* The choice of a Skolem lemma's witnesses, with its fact, the
     witnesses and its matrix's instance at them. *)
  let skolem_parts k witnesses =
    let fact = extended_term (fact_atom quotation k) in
    let witnesses = List.map (fun at -> extended_term (index at)) witnesses in
    let matrix = conclusion (Logic.specialise_list witnesses (Conversion.assumption fact)) in
    skolem_choice fact witnesses matrix, fact, witnesses, matrix in
  let witness position =
    if List.mem_assoc position chosen then choosing chosen position else
    match Hashtbl.find_opt skolems position with
    | Some (k, witnesses, place) ->
        Some (fun term ->
            let typed =
              let rec binder n statement = match Syntax.as_forall statement with
                | Some (bound, _) when n = 0 -> type_of bound
                | Some (_, body) -> binder (n - 1) body
                | None -> refuse "a Skolem lemma names more witnesses than its fact binds" in
              binder place (term (fact_atom quotation k)) in
            let variable = variant !avoid (make_variable ("witness", typed)) in
            avoid := variable :: !avoid;
            declared := (variable, fun () ->
                let choice, _, witnessed, _ = skolem_parts k witnesses in
                skolem_evidence choice witnessed place) :: !declared;
            variable)
    | None ->
    match Hashtbl.find_opt indices position, Hashtbl.find_opt instances position with
    | None, None -> expansion position
    | Some (a, b, w), None ->
        Some (fun term ->
            let index, _ = Syntax.destruct_function_type (type_of (term a)) in
            let variable = variant !avoid (make_variable ("index", index)) in
            avoid := variable :: !avoid;
            declared := (variable, fun () ->
                extensionality ~avoid:!avoid (extended_term a) (extended_term b) (extended_term w)) :: !declared;
            variable)
    | None, Some (k, terms, witnesses, place) ->
        Some (fun term ->
            let atom = fact_atom quotation k in
            let typed = witness_type (term atom) (List.length terms) place in
            let variable = variant !avoid (make_variable ("witness", typed)) in
            avoid := variable :: !avoid;
            declared := (variable, fun () ->
                witness_evidence (extended_term atom) (List.map (fun at -> extended_term (index at)) terms)
                  (List.map (fun at -> extended_term (index at)) witnesses) place) :: !declared;
            variable)
    | Some _, Some _ -> refuse "a fresh constant is the witness of an extensionality lemma and an instance" in
  let extended = let built = extend ~witness quotation added in extended := Some built; built in
  (* A variable of the refutation is the position of its atom's node, or
     [-1] for a wire of the bit-blasting telescope. *)
  let variables = Array.of_list (List.map fst assertions @ List.map (function
      | Some at -> index at
      | None -> -1) atoms) in
  (* The telescope's replay, when a lemma blasts, rewrites or decides
     words: its assignment of the wires is a fresh variable, named apart
     from every term so far. *)
  let blasting = List.exists (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Blast _) -> true
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> false) proof in
  let rewriting = List.exists (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Rewrite (SMT.Preprocess.Certificate.Equivalent (_, _, steps))) ->
          List.exists (Word_replay.word_step ~node:(extended_node extended)) steps
      | LRAT.Lemma (_, _, Basic.WordEquation) -> true
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> false) proof in
  let word_replay = match computation, words with
    | Some computation, None when blasting || rewriting || Array.exists (fun at -> at < 0) variables ->
        Some (Word_replay.create ~control ~computation ~context ~bound ~avoid:!avoid quotation
                ~term:(term extended) blast)
    | _ -> None in
  (* The atom of a variable: its node's term, or the atom of a wire. *)
  let atom_of at =
    if at < 0 || at >= Array.length variables then refuse "a literal names an absent variable";
    match variables.(at), word_replay with
    | position, _ when position >= 0 -> term extended position
    | _, Some replay -> Word_replay.wire replay at
    | _, None -> Internal_error.violated "replay reached a wire of a bit-blasting telescope" in
  let fresh = lazy (List.rev_map (fun (variable, evidence) -> variable, evidence ()) !declared
      @ match word_replay with
      | Some replay when blasting -> [Word_replay.fresh replay]
      | Some _ | None -> []) in
  let string_replay = match computation, Smt_terms.strings quotation with
    | Some computation, Some interface ->
        Some (lazy (String_replay.create ~control ~computation ~context ~bound interface))
    | _ -> None in
  {setting = {control; signature; context; bound; quotation; extended; strings = string_replay; target = None;
              words = word_replay; atom = atom_of; memberships = memberships quotation assertions;
              orders = orders ?arithmetic ~context ~bound ()};
   laws = arithmetic; missing = strings; words; assertions; lookup; variables; fresh;
   skolems = lazy (List.filter_map (function[@warning "-4"]
       | LRAT.Lemma (_, _, Basic.Skolem (k, witnesses)) -> Some (skolem_parts (index k) witnesses)
       | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> None) proof);
   proof}

let prepare ~control ~signature ~context ~bound ?arithmetic ?computation quotation ~assertions certificate =
  let asserted = List.map fst assertions in
  let problem = Smt_terms.problem quotation asserted in
  Option.iter (fun refusal -> refuse (reason refusal))
    (unsupported_at ?arithmetic ~bound ?computation ~asserted ~prefix:[] ~problem:(Lazy.from_val problem)
       quotation certificate);
  Search_control.step control;
  if not (Solver_control.with_charge ~charge:(Search_control.charge control)
            (fun () -> SMT.Certificate.Check.check problem certificate)) then
    refuse "the generated checker refuses the certificate";
  (* The problem asserts the definitions after the assertions. *)
  let defined = List.map (fun (position, kind) ->
      position, match kind with
      | Smt_terms.Case instance -> case_definition ~signature ~context quotation instance position
      | Smt_terms.Unfolding -> unfolding_definition ~signature quotation position
      | Smt_terms.Equations {instance; column} -> equations_definition ~context quotation instance column position
      | Smt_terms.Cited {fact; witnesses} -> cited_definition assertions quotation ~fact ~witnesses position)
      (Smt_terms.definitions quotation) in
  let assertions = assertions @ defined in
  let quoted = quoted_variables quotation in
  (* A split's node and its datatype's instance are read over the nodes the
     branches so far append; each branch is opened at its fields' variables,
     which avoid the context, every quoted term and the earlier fields, and
     its case's equation, which its equation node must state. *)
  let rec session_at ~context ~assertions ~prefix ~chosen problem = function
    | Basic.Refutation (added, atoms, blast, proof) ->
        Refuting (leaf ~control ~signature ~context ~bound ?arithmetic ?computation quotation ~assertions
                    ~prefix ~chosen (added, atoms, blast, proof))
    | Basic.Symmetric _ -> Internal_error.violated "replay reached a refutation that breaks a symmetry"
    | Basic.Cases (k, branches) ->
        let extended = extend ~witness:(choosing chosen) quotation prefix in
        let instance = match[@warning "-4"] (node extended (index k)).Table.sort with
          | Sort.Datatype d ->
              (match Smt_terms.datatype quotation (index d) with
               | Some instance -> instance
               | None -> refuse "a split's datatype is not quoted")
          | _ -> Internal_error.violated "a checked split's node is not of a datatype" in
        let arm branch =
          let place = match Smt_terms.constructor quotation branch.constructor with
            | Some (_, place) -> place
            | None -> refuse "a split's constructor belongs to no quoted datatype" in
          place, fun variables case ->
            Search_control.step control;
            if List.compare_lengths variables branch.fields <> 0 then
              refuse "a split's branch has not one field for each of its constructor's";
            let chosen = chosen @ List.combine branch.fields variables in
            let prefix = prefix @ branch.appended in
            if not (alpha_equal (term (extend ~witness:(choosing chosen) quotation prefix) branch.equation)
                      (conclusion case)) then
              refuse "a split's equation node does not state its case";
            session_at ~context:(context @ variables) ~assertions:(assertions @ [branch.equation, case])
              ~prefix ~chosen branch.problem branch.inner in
        Splitting {value = term extended (index k); instance; avoid = context @ quoted;
                   arms = List.map arm (branches_of quotation problem k branches)} in
  session_at ~context ~assertions ~prefix:[] ~chosen:[] problem certificate

(* The asserted Boolean nodes of a session. *)
let asserted session = List.map (fun (position, _) -> Graded_rational.natural_of_small position) session.assertions

(* The position of a certificate variable in the extended table; a wire,
   which has none, keeps its number, since only a bit-blasting lemma names
   one and its replay reads the clause's atoms. *)
let variable session at =
  let at = index at in
  if at >= Array.length session.variables then refuse "a literal names an absent variable";
  if session.variables.(at) >= 0 then session.variables.(at) else at

(* A certificate literal over its variable's position. *)
let node_literal session = function
  | Engine.Positive at -> Engine.Positive (natural (variable session at))
  | Engine.Negative at -> Engine.Negative (natural (variable session at))

(* A certificate literal over its kernel atom. *)
let kernel_literal session = function
  | Engine.Positive at -> {Clause.sign = true; atom = session.setting.atom (index at)}
  | Engine.Negative at -> {Clause.sign = false; atom = session.setting.atom (index at)}

let leaf_atoms session =
  List.filter_map (function
      | LRAT.Lemma (_, literals, _) ->
          Some (List.map (fun literal -> (kernel_literal session literal).Clause.atom) literals)
      | LRAT.Add _ | LRAT.Delete _ -> None) session.proof

let refute_leaf session =
  let {control; signature; context; bound; quotation = _; extended; strings = _; target = _; words = _; atom} =
    session.setting in
  let assertions = session.assertions and proof = session.proof in
  let variables = session.variables in
  let inputs = List.length assertions in
  let clauses = List.map (fun (position, theorem) -> unit_clause (term extended position) theorem)
      assertions in
  (* The atoms of the variables beyond the inputs that a clause of the
     proof mentions, reserved for its search. An unmentioned variable's
     atom is never read, so a node of an unowned sort that only it names
     ([extended]) is refused only where a clause reads it. *)
  let mentioned = Hashtbl.create 64 in
  List.iter (function
      | LRAT.Add (_, literals, _) | LRAT.Lemma (_, literals, _) ->
          List.iter (fun (Engine.Positive at | Engine.Negative at) ->
              Hashtbl.replace mentioned (index at) ()) literals
      | LRAT.Delete _ -> ()) proof;
  let reserved = List.filter_map (fun offset ->
      if Hashtbl.mem mentioned (inputs + offset) then Some (atom (inputs + offset)) else None)
      (List.init (Array.length variables - inputs) Fun.id) in
  let prepared = Clausal_refutation.prepare ~atoms:reserved ~operation:"smt" ~control clauses in
  let numbers = List.fold_left (fun numbers position ->
      match Clausal_refutation.atom prepared position with
      | Some atom -> Atoms.add atom position numbers
      | None -> numbers) Atoms.empty (List.init (Clausal_refutation.atom_count prepared) Fun.id) in
  let number at = match Atoms.find_opt (atom (index at)) numbers with
    | Some number -> number
    | None -> Internal_error.violated "a certificate atom was not numbered" in
  let literal = function
    | Engine.Positive at -> Engine.Positive (natural (number at))
    | Engine.Negative at -> Engine.Negative (natural (number at)) in
  (* A clause over the kernel atoms, as its atoms and signs. *)
  let over_atoms literals = List.sort_uniq compare (List.map (function
      | Engine.Positive at -> number at, true
      | Engine.Negative at -> number at, false) literals) in
  (* The live clauses over the kernel atoms, by identifier: each
     assertion's unit, then each addition and lemma until it is deleted. *)
  let held = Hashtbl.create (inputs + List.length proof) in
  List.iter (fun at -> Hashtbl.replace held at [number (natural at), true]) (List.init inputs Fun.id);
  (* The hints of an addition that still propagate over the kernel atoms.
     Distinct nodes may denote one kernel atom, so a hint that set one
     node's variable may find the atom already set: that hint is
     satisfied and propagates nothing, and is dropped, as are the hints
     after a conflict. The clausal checker judges every kept hint. *)
  let propagating literals hints =
    let denied = over_atoms literals in
    if List.exists (fun (atom, sign) -> List.mem (atom, not sign) denied) denied then hints else
      let value = Hashtbl.create 16 in
      List.iter (fun (atom, sign) -> Hashtbl.replace value atom (not sign)) denied;
      let rec keep kept = function
        | [] -> List.rev kept
        | hint :: rest as hints ->
            Search_control.step control;
            match Hashtbl.find_opt held (index hint) with
            | None -> List.rev_append kept hints
            | Some clause when List.exists (fun (atom, sign) -> Hashtbl.find_opt value atom = Some sign) clause ->
                keep kept rest
            | Some clause ->
                match List.filter (fun (atom, _) -> not (Hashtbl.mem value atom)) clause with
                | [] -> List.rev (hint :: kept)
                | [atom, sign] -> Hashtbl.replace value atom sign; keep (hint :: kept) rest
                | _ :: _ :: _ -> List.rev_append kept hints in
      keep [] hints in
  let step = function
    | LRAT.Add (identifier, literals, hints) ->
        let hints = propagating literals hints in
        Hashtbl.replace held (index identifier) (over_atoms literals);
        LRAT.Add (identifier, List.map literal literals, hints)
    | LRAT.Lemma (identifier, literals, leaf) ->
        Hashtbl.replace held (index identifier) (over_atoms literals);
        (match replayer ?arithmetic:session.laws ~strings:session.missing ~words:session.words
                 ~asserted:(asserted session) session.setting.quotation session.lookup
                 leaf with
         | Ok replay ->
             LRAT.Lemma (identifier, List.map literal literals,
                              (List.map (node_literal session) literals, replay))
         | Error _ -> Internal_error.violated "replay reached a leaf that the gate refuses")
    | LRAT.Delete identifiers ->
        List.iter (fun identifier -> Hashtbl.remove held (index identifier)) identifiers;
        LRAT.Delete identifiers in
  let prove clause (literals, replay) = replay session.setting clause literals in
  let theory = {Clausal_refutation.signature; context; bound; prove} in
  (* The steps are read in proof order, since each reads the clauses
     of those before it. The engine trims its refutation, but a hint
     dropped above can leave an addition unused, so the trace is sliced. *)
  let steps = List.rev (List.fold_left (fun steps entry -> step entry :: steps) [] proof) in
  (* A lemma that puts a denied membership's word over the alphabet rests
     on the hypotheses of the asserted memberships it reads, which are
     input clauses' hypotheses as well. *)
  let premises = List.concat_map hypotheses session.setting.memberships in
  let refuted = Clausal_refutation.reconstruct ~theory ~fresh:(Lazy.force session.fresh) ~premises ~control prepared
      (Clausal_refutation.Untrimmed steps) in
  (* Each Skolem lemma's choice of witnesses is a hypothesis of the
     refutation until its fact's stability discharges it. *)
  let decide p = Option.bind session.laws (fun (environment, _) ->
      Linear_arithmetic.decide_atom environment ~context ~bound p) in
  List.fold_left (close_skolem ~decide ~control ~context ~bound session.setting.quotation) refuted (Lazy.force session.skolems)

(* The conclusion of a split, by the datatype's cases at its node
   ([by_cases]): [prove] concludes each branch's session, at fresh fields
   and under its case, falsity or else [target]. *)
let cases ~target prove {value; instance; avoid; arms} =
  by_cases ~avoid ~target instance value (fun place fields case ->
      match List.assoc_opt place arms with
      | Some opened -> prove (opened fields case)
      | None -> refuse "a split has no branch for a case of its datatype")

let rec refutation = function
  | Refuting leaf -> refute_leaf leaf
  | Splitting split -> cases ~target:None refutation split

let words = function
  | Refuting leaf -> leaf.setting.words
  | Splitting _ -> None

let lemma_atoms = function
  | Refuting leaf -> leaf_atoms leaf
  | Splitting _ -> []

let replay ~control ~signature ~context ~bound ?arithmetic ?computation quotation ~assertions certificate =
  refutation (prepare ~control ~signature ~context ~bound ?arithmetic ?computation quotation ~assertions certificate)

(* How a lemma reads in words, for the reason chaining stops at it. *)
let connective_name = function[@warning "-4"]
  | Operator.Truth -> "truth"
  | Operator.Falsity -> "falsity"
  | Operator.Not -> "a negation"
  | Operator.And -> "a conjunction"
  | Operator.Or -> "a disjunction"
  | Operator.Implies -> "an implication"
  | Operator.Iff -> "an equivalence"
  | Operator.Proxy -> "a proxy"
  | _ -> "a term"

let describe session = function
  | Basic.Congruence _ -> "a congruence lemma"
  | Basic.Farkas _ | Basic.Integer _ | Basic.Product _ -> "an arithmetic lemma"
  | Basic.Array _ -> "an array lemma"
  | Basic.Datatype _ -> "a datatype lemma"
  | Basic.Blast _ | Basic.WordEquation -> "a bit-vector lemma"
  | Basic.String _ -> "a string lemma"
  | Basic.Instance _ -> "an instance of a quantified fact"
  | Basic.Skolem _ -> "a Skolem witness of a quantified fact"
  | Basic.Rewrite (SMT.Preprocess.Certificate.Equivalent _) -> "a rewriting lemma"
  | Basic.Rewrite (SMT.Preprocess.Certificate.Definition (at, _)) ->
      match session.lookup at with
      | Some {Table.operator; _} when connective operator -> "a definitional clause of " ^ connective_name operator
      | Some _ | None -> "a definitional clause"

(* The message of a replayer's refusal, without its method's prefix. *)
let refusal message =
  let prefix = "smt: " in
  if String.starts_with ~prefix message then
    String.sub message (String.length prefix) (String.length message - String.length prefix)
  else message

(* A lemma as chaining reads it: its clause over kernel atoms, its literals
   over positions, its replayer and how it reads in words. *)
type lemma = {
  clause : Clause.literal list;
  literals : Graded_rational.natural Engine.literal list;
  replay : setting -> Clause.literal list -> Graded_rational.natural Engine.literal list -> thm;
  leaf : Basic.leaf;
  mutable replays : (term option * (thm, string) result) list;
      (* Its replays so far, by target: the cases of splits and the turns
         of the dilemma fire a lemma again and again. *)
}

(* What a lemma gives once fired: a known atom, true or false, or falsity. *)
type fired =
  | Known of term * bool * thm
  | Absurd of thm

(* Why a lemma does not fire under the known atoms: a literal holds, or
   several are open, with the open literals and how many literals are
   falsified, or its replay cannot fire it. *)
type held =
  | Satisfied
  | Open of {unknown : Clause.literal list; falsified : int}
  | Blocked of string

(* The known atoms: whether each holds, with the theorem of it or of its
   negation. *)
type known = (bool * thm) Atoms.t

(* The equation reversed. *)
let reversed atom =
  if Syntax.is_equation atom then
    let x, y = Syntax.destruct_equation atom in Some (Syntax.make_equation (y, x))
  else None

(* Whether an equation within the term has its right side before its left
   in the term order, which [ordered_equation] reverses. *)
let rec out_of_order term =
  (Syntax.is_equation term && let x, y = Syntax.destruct_equation term in alpha_compare x y > 0)
  || match term with
  | Application (f, x, _) -> out_of_order f || out_of_order x
  | Abstraction (_, body, _) -> out_of_order body
  | Variable _ | Constant _ -> false

(* The lemmas of a session as chaining reads them, in proof order, the
   lemmas that mention each atom, in either orientation and in the term
   order, each fresh variable [v] of the refutation with its evidence
   [⊢ ∃x. P x] and the assumption [P v] that a lemma's replay may rest on,
   as the replay of the wires rests on their telescope's realization, the
   term order of each statement met ([order]), and the hypotheses of the
   asserted memberships other than the goal's denial, on which the replay
   of a denied membership's first clause rests when it puts its word over
   the alphabet ([String_replay.unfold]). *)
type network = {
  lemmas : lemma array;
  watching : int list Atoms.t;
  declared : (term * thm * term) list Lazy.t;
  control : Search_control.t;
  orders : thm Atoms.t ref;
  reversals : term option Atoms.t ref;
  premises : term list;
  clauses : Clause.literal array array;
  keys : term list array array;
  watched : (int * int) array;
  watchers : int list Atoms.t ref;
}

(* [⊢ s = s'] for [s'] the statement [s] with every equation within it in
   the term order ([ordered_equation]), converted once for each
   statement. *)
let order network statement =
  match Atoms.find_opt statement !(network.orders) with
  | Some equation -> equation
  | None ->
      let equation = Conversion.depth_conversion ~control:network.control ordered_equation statement in
      network.orders := Atoms.add statement equation !(network.orders);
      equation

(* The atom other than an equation with every equation within it in the
   term order, when that differs from it. An equation is read in either
   orientation instead ([reversed]). *)
let in_term_order network atom =
  if Syntax.is_equation atom || not (out_of_order atom) then None
  else
    let ordered = Syntax.right_side (conclusion (order network atom)) in
    if alpha_equal ordered atom then None else Some ordered

(* [reversed], each equation reversed once: building a term costs more
   than looking it up, and chaining asks after the same atoms again and
   again. *)
let reversed_once network atom =
  match Atoms.find_opt atom !(network.reversals) with
  | Some reversal -> reversal
  | None ->
      let reversal = reversed atom in
      network.reversals := Atoms.add atom reversal !(network.reversals);
      reversal

(* Whether an atom holds, with its theorem: an equation in either
   orientation, and any other atom up to the orientation of the equations
   within it, since a rewrite orders the arguments of equations anywhere
   within a formula, through the atom in the term order that propagation
   records beside each atom it learns. *)
let find network known atom =
  match Atoms.find_opt atom known with
  | Some _ as found -> found
  | None ->
      match reversed_once network atom with
      | Some other ->
          Option.bind (Atoms.find_opt other known) (fun (holds, theorem) ->
              Option.map (fun theorem -> holds, theorem) (symmetric theorem))
      | None ->
          Option.bind (in_term_order network atom) (fun ordered ->
              Option.map (fun (holds, theorem) ->
                  let statement = if holds then atom else Syntax.make_negation atom in
                  holds, equality_modus_ponens (Conversion.sym (order network statement)) theorem)
                (Atoms.find_opt ordered known))

(* Whether an atom holds, as [find] reads it, without the theorem, whose
   conversion is a kernel inference that a lemma short of firing never
   uses. *)
let holds network known atom =
  match Atoms.find_opt atom known with
  | Some (holds, _) -> Some holds
  | None ->
      let other = match reversed_once network atom with
        | Some _ as reversal -> reversal
        | None -> in_term_order network atom in
      Option.bind other (fun other -> Option.map fst (Atoms.find_opt other known))

(* Two literals of each lemma are watched ([watched]): while neither is
   falsified, a lemma open on several literals stays open, and learning an
   atom wakes only the lemmas that watch a literal it decides
   ([watchers]). A watch moves only to a literal not falsified, which no
   smaller set of known atoms falsifies either, so the watches serve every
   case of a split as well as the fixpoint it splits. *)
let watch_literal network at index =
  List.iter (fun key ->
      network.watchers := Atoms.update key (fun held ->
          let held = Option.value ~default:[] held in
          Some (if List.mem at held then held else at :: held)) !(network.watchers))
    network.keys.(at).(index)

let network session =
  let lemmas = Array.of_list (List.filter_map (function
      | LRAT.Lemma (_, literals, leaf) ->
          (match replayer ?arithmetic:session.laws ~strings:session.missing ~words:session.words
                 ~asserted:(asserted session) session.setting.quotation session.lookup
                 leaf with
           | Ok replay ->
               Some {clause = List.map (kernel_literal session) literals;
                     literals = List.map (node_literal session) literals; replay; leaf; replays = []}
           | Error _ -> Internal_error.violated "chaining reached a leaf that the gate refuses")
      | LRAT.Add _ | LRAT.Delete _ -> None) session.proof) in
  let declared = lazy (List.map (fun (variable, existence) ->
      let bound, body = Syntax.destruct_exists (conclusion existence) in
      let opened = Conversion.beta_conversion (make_application (make_abstraction (bound, body), variable)) in
      variable, existence, Syntax.right_side (conclusion opened)) (Lazy.force session.fresh)) in
  let clauses = Array.map (fun lemma -> Array.of_list lemma.clause) lemmas in
  let network =
    {lemmas; watching = Atoms.empty; declared; control = session.setting.control; orders = ref Atoms.empty;
     reversals = ref Atoms.empty; premises = []; clauses; keys = [||];
     watched = Array.map (fun clause -> 0, min 1 (Array.length clause - 1)) clauses;
     watchers = ref Atoms.empty} in
  let keys = Array.map (Array.map (fun (literal : Clause.literal) ->
      literal.atom :: List.filter_map Fun.id [reversed literal.atom; in_term_order network literal.atom]))
      clauses in
  let watch at watching atom =
    Atoms.update atom (fun held -> Some (at :: Option.value ~default:[] held)) watching in
  let watching = Array.fold_left (fun (at, watching) keys ->
      at + 1, Array.fold_left (List.fold_left (watch at)) watching keys) (0, Atoms.empty) keys |> snd in
  let network = {network with watching; keys} in
  Array.iteri (fun at (first, second) -> if Array.length clauses.(at) > 0 then begin
      watch_literal network at first; watch_literal network at second end) network.watched;
  network

(* Discharge the assumptions of the fresh variables that a theorem rests on
   by ∃-elimination, the latest first, since a later evidence may mention an
   earlier variable. A theorem rests on one only once a check of a lemma's
   hypotheses has read them. *)
let discharge_declared network theorem =
  if not (Lazy.is_val network.declared) then theorem
  else List.fold_left (fun theorem (variable, existence, assumption) ->
      if List.exists (alpha_equal assumption) (hypotheses theorem) then Logic.choose variable existence theorem
      else theorem) theorem (List.rev (Lazy.force network.declared))

(* What chaining from known atoms ends at: the goal, or a fixpoint, with the
   atoms then known and each lemma's state. *)
type chained =
  | Reached of thm
  | Stuck of known * held option array

exception Concluded of thm

(* Unit propagation over a session's lemmas towards [goal], from the known
   atoms and then the [seeds] learnt, each an atom, whether it holds and the
   theorem of it or of its negation ([chain]). The lemmas' states at a
   fixpoint of [known], when given ([settled]), are carried forward. *)
let propagate ?settled ~decide session network goal known seeds =
  let s = session.setting in
  let control = s.control and lemmas = network.lemmas in
  let known = ref known in
  (* At a fixpoint of [known] ([settled]), a lemma's state changes only
     once an atom it mentions is learnt, which wakes it: only those are
     tried, so that a case of a split costs what its seeds reach. *)
  let pending = Queue.create () and queued = Array.make (Array.length lemmas) (Option.is_none settled) in
  if Option.is_none settled then Array.iteri (fun at _ -> Queue.add at pending) lemmas;
  let wake atom =
    match Atoms.find_opt atom !(network.watchers) with
    | None -> ()
    | Some held ->
        (* Drop the lemmas whose watches have moved off the atom. *)
        let watching at =
          let first, second = network.watched.(at) in
          List.exists (alpha_equal atom) network.keys.(at).(first)
          || List.exists (alpha_equal atom) network.keys.(at).(second) in
        let held = List.filter watching held in
        network.watchers := Atoms.add atom held !(network.watchers);
        List.iter (fun at -> if not queued.(at) then (queued.(at) <- true; Queue.add at pending)) held in
  (* The theorem of a proposition known true, or of a conjunction whose
     conjuncts each are. *)
  let rec reached goal =
    match find network !known goal with
    | Some (true, proof) -> Some proof
    | Some (false, _) -> None
    | None when Syntax.is_conjunction goal ->
        let a, b = Syntax.destruct_conjunction goal in
        Option.bind (reached a) (fun left -> Option.map (Logic.conj left) (reached b))
    | None -> None in
  (* Record an atom, beside it the atom in the term order, and through a
     negation its body: [⊢ ¬b] makes [b] false, and [⊢ ¬a] makes the atom
     [¬a] true. The goal or falsity known true ends chaining, and so do the
     conjuncts of a conjunctive goal each known true, and an atom learnt
     with the truth value opposite to the one known, as the case of a split
     contradicts an assertion: a theorem of the atom and one of its
     negation give falsity. *)
  let rec learn atom holds theorem =
    match find network !known atom with
    | Some (known_holds, known_theorem) when known_holds <> holds ->
        let positive, negative = if holds then theorem, known_theorem else known_theorem, theorem in
        let denied = conclusion negative in
        if Syntax.is_negation denied && alpha_equal (Syntax.destruct_negation denied) (conclusion positive) then
          raise (Concluded (Logic.contradiction goal (Logic.modus_ponens (Logic.not_elim negative) positive)))
    | Some _ -> ()
    | None -> begin
      known := Atoms.add atom (holds, theorem) !known;
      Option.iter (fun ordered ->
          if not (Atoms.mem ordered !known) then begin
            let converted = equality_modus_ponens (order network (conclusion theorem)) theorem in
            known := Atoms.add ordered (holds, converted) !known;
            wake ordered
          end) (in_term_order network atom);
      if holds then Option.iter (fun proof -> raise (Concluded proof)) (reached goal);
      if holds && alpha_equal atom Syntax.falsity_term then raise (Concluded (Logic.contradiction goal theorem));
      wake atom;
      if holds && Syntax.is_negation atom then learn (Syntax.destruct_negation atom) false theorem
      else if not holds then learn (Syntax.make_negation atom) true theorem
    end in
  (* A lemma's theorem rests on no hypothesis but those of its allowed
     literals, the assumptions of the fresh variables and the hypotheses of
     the asserted memberships other than the goal's denial. *)
  let rests_on allowed theorem =
    List.for_all (fun hypothesis ->
        List.exists (fun (literal : Clause.literal) -> alpha_equal (Clause.hypothesis literal) hypothesis) allowed
        || List.exists (fun (_, _, assumption) -> alpha_equal assumption hypothesis) (Lazy.force network.declared)
        || List.exists (alpha_equal hypothesis) network.premises)
      (hypotheses theorem) in
  (* Discharge the hypotheses of a lemma's falsified literals by the known
     theorems of them. *)
  let discharge falsified theorem =
    List.fold_left (fun theorem known -> Conversion.cut_hypothesis known theorem) theorem falsified in
  (* Fire a lemma under the known atoms: falsity when every literal is
     falsified, the negation of a sole open negative literal's atom, and the
     atom of a sole open positive literal, proved by the replayer with that
     atom as its target, or by cases on it where [decide] decides
     it. *)
  let fire ~prior lemma =
    (* The literals still open, each once, and how many are falsified, up
       to the first satisfied. Known atoms only grow, so a lemma open
       before ([prior]) is read again only at the literals then open. *)
    let rec scan unknown falsified = function
      | [] -> Some (List.rev unknown, falsified)
      | (literal : Clause.literal) :: literals ->
          match holds network !known literal.atom with
          | Some holds when holds = literal.sign -> None
          | Some _ -> scan unknown (falsified + 1) literals
          | None ->
              let seen = List.exists (fun (other : Clause.literal) ->
                  other.sign = literal.sign && alpha_equal other.atom literal.atom) unknown in
              scan (if seen then unknown else literal :: unknown) falsified literals in
    let scanned = match prior with
      | Some (Open {unknown; falsified}) -> scan [] falsified unknown
      | Some (Satisfied | Blocked _) | None -> scan [] 0 lemma.clause in
    match scanned with
    | None -> Error Satisfied
    | Some (unknown, count) ->
      (* The theorems of the falsified literals, built only to fire. *)
      let falsified = lazy (List.filter_map (fun (literal : Clause.literal) ->
          Option.map snd (find network !known literal.atom)) lemma.clause) in
      let discharge falsified theorem = discharge (Lazy.force falsified) theorem in
      let replayed target =
        let outcome = match List.find_opt (fun (seen, _) -> Option.equal alpha_equal seen target) lemma.replays with
          | Some (_, outcome) -> outcome
          | None ->
              let outcome = match lemma.replay {s with target} lemma.clause lemma.literals with
                | theorem -> Ok theorem
                | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> Error (refusal message) in
              lemma.replays <- (target, outcome) :: lemma.replays;
              outcome in
        Result.map_error (fun message -> Blocked message) outcome in
      let bottom theorem = alpha_equal (conclusion theorem) Syntax.falsity_term in
      let checked allowed theorem =
        if rests_on allowed theorem then Ok theorem
        else Error (Blocked "its replay rests on more than its clause") in
      match unknown with
      | [] ->
          Result.bind (replayed None) (fun theorem ->
              if bottom theorem then
                Result.map (fun t -> Absurd (discharge falsified t)) (checked lemma.clause theorem)
              else Error (Blocked "its replay does not conclude falsity"))
      | [{Clause.sign = false; atom}] ->
          Result.bind (replayed None) (fun theorem ->
              if bottom theorem then
                Result.map (fun t ->
                    Known (atom, false, Logic.not_intro (Logic.discharge atom (discharge falsified t))))
                  (checked lemma.clause theorem)
              else Error (Blocked "its replay does not conclude falsity"))
      | [{Clause.sign = true; atom}] ->
          let others = besides atom lemma.clause in
          Result.bind (replayed (Some atom)) (fun theorem ->
              if alpha_equal (conclusion theorem) atom then
                Result.map (fun t -> Known (atom, true, discharge falsified t)) (checked others theorem)
              else if bottom theorem && rests_on others theorem then Ok (Absurd (discharge falsified theorem))
              else if bottom theorem then
                (match decide atom with
                 | Some cases ->
                     Result.map (fun t ->
                         let proved = Logic.disj_cases cases (Conversion.assumption atom) (Logic.contradiction atom t) in
                         Known (atom, true, discharge falsified proved))
                       (checked lemma.clause theorem)
                 | None -> Error (Blocked "no law decides its atom at the goal's grade"))
              else Error (Blocked "its replay concludes neither its atom nor falsity"))
      | _ :: _ :: _ -> Error (Open {unknown; falsified = count}) in
  let falsified_at at index =
    let literal = network.clauses.(at).(index) in
    match holds network !known literal.atom with
    | Some holds -> holds <> literal.sign
    | None -> false in
  (* Watch two of a lemma's open literals, or one that holds. *)
  let rewatch at state =
    let clause = network.clauses.(at) in
    let index literal =
      let rec find index = if clause.(index) == literal then index else find (index + 1) in
      find 0 in
    let watches = match state with
      | Open {unknown = first :: second :: _; _} -> Some (index first, index second)
      | Satisfied ->
          let rec holding index =
            if index = Array.length clause then None
            else
              let literal = clause.(index) in
              match holds network !known literal.atom with
              | Some holds when holds = literal.sign -> Some (index, snd network.watched.(at))
              | Some _ | None -> holding (index + 1) in
          holding 0
      | Open _ | Blocked _ -> None in
    Option.iter (fun (first, second) ->
        network.watched.(at) <- (first, second);
        watch_literal network at first; watch_literal network at second) watches in
  let states = match settled with
    | Some states -> Array.copy states
    | None -> Array.make (Array.length lemmas) None in
  let fired = Array.make (Array.length lemmas) false in
  match
    List.iter (fun (atom, holds, theorem) -> learn atom holds theorem) seeds;
    while not (Queue.is_empty pending) do
      let at = Queue.pop pending in
      queued.(at) <- false;
      (* Known atoms only grow, so a lemma that held still holds, and one
         open with neither watched literal falsified is as it was. *)
      let unchanged = match states.(at) with
        | Some Satisfied -> true
        | Some (Open _) ->
            let first, second = network.watched.(at) in
            not (falsified_at at first) && not (falsified_at at second)
        | Some (Blocked _) | None -> false in
      if not fired.(at) && not unchanged then begin
        Search_control.step control;
        match fire ~prior:states.(at) lemmas.(at) with
        | Ok (Known (atom, holds, theorem)) -> fired.(at) <- true; states.(at) <- None; learn atom holds theorem
        | Ok (Absurd theorem) -> raise (Concluded (Logic.contradiction goal theorem))
        | Error state -> states.(at) <- Some state; rewatch at state
      end
    done
  with
  | () -> Stuck (!known, states)
  | exception Concluded theorem -> Reached theorem

(* Where chaining stopped at a fixpoint: the first lemma in proof order that
   a replay blocked; or else that splits into cases on several open positive
   literals, one with a falsified literal first, since chaining reached it;
   or else that has several open literals; or else none, every lemma having
   fired or holding. *)
let stopped session network states =
  let first predicate = Array.find_mapi (fun at state ->
      Option.bind state (predicate (describe session network.lemmas.(at).leaf))) states in
  let blocked lemma = function
    | Blocked reason -> Some (Printf.sprintf "%s cannot fire: %s" lemma reason)
    | Satisfied | Open _ -> None in
  let split ~reached lemma = function
    | Open {unknown; falsified} ->
        let positive = List.length (List.filter (fun (literal : Clause.literal) -> literal.sign) unknown) in
        if positive >= 2 && (falsified > 0 || not reached) then
          Some (Printf.sprintf "%s splits into cases on %d atoms that no derived fact decides" lemma positive)
        else None
    | Satisfied | Blocked _ -> None in
  let open_ lemma = function
    | Open {unknown; _} ->
        Some (Printf.sprintf "%s has %d literals that no derived fact decides" lemma (List.length unknown))
    | Satisfied | Blocked _ -> None in
  Option.value ~default:"every lemma has fired or holds without concluding the goal"
    (List.find_map first [blocked; split ~reached:true; split ~reached:false; open_])

(* The equations known true as a graph on their sides, each edge with the
   theorem of its equation read from its source. *)
let equation_graph known =
  let edge source target theorem graph =
    Atoms.update source (fun edges -> Some ((target, theorem) :: Option.value ~default:[] edges)) graph in
  Atoms.fold (fun atom (holds, theorem) graph ->
      if holds && Syntax.is_equation atom then
        let x, y = Syntax.destruct_equation atom in
        if alpha_equal x y then graph else edge x y theorem (edge y x (Conversion.sym theorem) graph)
      else graph) known Atoms.empty

(* The classes of the terms that the equations of a graph join: each term
   with the root of its class and, but for the root, the term it was
   reached from breadth first with the theorem of that edge. *)
let equation_classes graph =
  let classes = ref Atoms.empty in
  Atoms.iter (fun root _ ->
      if not (Atoms.mem root !classes) then begin
        classes := Atoms.add root (root, None) !classes;
        let queue = Queue.create () in
        Queue.add root queue;
        while not (Queue.is_empty queue) do
          let source = Queue.pop queue in
          List.iter (fun (target, theorem) ->
              if not (Atoms.mem target !classes) then begin
                classes := Atoms.add target (root, Some (source, theorem)) !classes;
                Queue.add target queue
              end) (Option.value ~default:[] (Atoms.find_opt source graph))
        done
      end) graph;
  !classes

(* The terms that a formula speaks about: its subterms that are neither
   functions nor propositions, such as the variables and the applications
   that its equations relate, each read up to the known equations: as the
   root of its class ([equation_classes]) once its arguments are, so that
   [f x] and [f a] are one term where [x = a] is known. *)
let individuals classes formula =
  let individual term =
    let ty = type_of term in
    not (Option.is_some (Syntax.as_function_type ty) || type_equal ty prop_type) in
  let root term = match Atoms.find_opt term classes with Some (root, _) -> root | None -> term in
  let rec walk found term =
    match term with
    | Abstraction _ -> term, found
    | Variable _ | Constant _ -> let term = root term in term, if individual term then Atoms.add term () found else found
    | Application (f, x, _) ->
        let f', found = walk found f in
        let x', found = walk found x in
        let term = root (if f' == f && x' == x then term else make_application (f', x')) in
        term, if individual term then Atoms.add term () found else found in
  snd (walk Atoms.empty formula)

(* The known disjunction to split on among [candidates], each with its
   individuals ([individuals]): the one that shares the most specific
   individual with the [focus], the atoms that the cases so far assumed,
   latest first, and the goal's, where an individual is the more specific
   the fewer candidates speak about it, and the earlier in the focus it
   occurs; the first candidate when none shares one. So the cases of a
   goal about [f x y] split on the values of [x] and [y] rather than on a
   variable that the goal does not mention, and the case [x = a] that
   leaves [f a y] open splits next on [y], not on the other variables of
   the value [a]. *)
let most_relevant ~classes ~focus candidates =
  let speakers = List.fold_left (fun speakers (_, individuals) ->
      Atoms.fold (fun term () speakers ->
          Atoms.update term (fun n -> Some (1 + Option.value ~default:0 n)) speakers) individuals speakers)
      Atoms.empty candidates in
  let place = List.fold_left (fun (index, place) atom ->
      index + 1, Atoms.fold (fun term () place ->
          if Atoms.mem term place then place else Atoms.add term index place) (individuals classes atom) place)
      (0, Atoms.empty) focus |> snd in
  (* Fewer speakers first, then earlier in the focus. *)
  let before (count, index) (count', index') = count < count' || (count = count' && index < index') in
  let score individuals =
    Atoms.fold (fun term () best ->
        match Atoms.find_opt term place, Atoms.find_opt term speakers with
        | Some index, Some count ->
            (match best with
             | Some best when not (before (count, index) best) -> Some best
             | Some _ | None -> Some (count, index))
        | (Some _ | None), _ -> best) individuals None in
  let best = List.fold_left (fun best (candidate, individuals) ->
      match score individuals, best with
      | None, _ -> best
      | Some key, Some (best_key, _) when not (before key best_key) -> best
      | Some key, (Some _ | None) -> Some (key, candidate)) None candidates in
  match best, candidates with
  | Some (_, candidate), _ -> Some candidate
  | None, (candidate, _) :: _ -> Some candidate
  | None, [] -> None

(* A case split that the known atoms justify at a fixpoint, with what it
   splits on, its theorem [⊢ a ∨ b] and the seeds of its two cases: a known
   disjunction whose disjuncts are both unknown, each a disjunct assumed
   true, when a lemma mentions one or one is the goal, a disjunction or
   falsity, the most relevant to the [focus] ([most_relevant]); or else
   an open atom [q] of the first lemma in proof order with several open
   literals that [decide] decides, [q ∨ ¬q], [q] assumed true and then
   false. *)
let split ~decide ~focus network goal known states =
  let useful atom =
    Atoms.mem atom network.watching
    || Option.exists (fun ordered -> Atoms.mem ordered network.watching) (in_term_order network atom)
    || Option.is_some (orient goal (Conversion.assumption atom))
    || Syntax.is_disjunction atom || alpha_equal atom Syntax.falsity_term in
  let assumed atom = atom, true, Conversion.assumption atom in
  let classes = equation_classes (equation_graph known) in
  let candidates = Atoms.fold (fun atom (holds, theorem) candidates ->
      if holds && Syntax.is_disjunction atom then
        let a, b = Syntax.destruct_disjunction atom in
        let unknown atom = Option.is_none (find network known atom) in
        if unknown a && unknown b && (useful a || useful b) then
          (("a known disjunction", theorem, [assumed a], [assumed b]), individuals classes atom) :: candidates
        else candidates
      else candidates) known [] in
  match most_relevant ~classes ~focus (List.rev candidates) with
  | Some _ as disjunction -> disjunction
  | None ->
      (* A state read at its watches alone may name a literal since
         decided. *)
      Array.find_map (function
          | Some (Open {unknown; _}) ->
              List.find_map (fun (literal : Clause.literal) ->
                  if Option.is_some (find network known literal.atom) then None
                  else Option.map (fun cases ->
                      let denial = Syntax.make_negation literal.atom in
                      "an atom that a law decides", cases, [assumed literal.atom],
                      [literal.atom, false, Conversion.assumption denial])
                    (decide literal.atom))
                unknown
          | Some (Satisfied | Blocked _) | None -> None) states

(* The depth of nested case splits that chaining makes. The cases of a
   known disjunction that the dilemma joins ([close]) nest no deeper, so a
   chain of disjunctions is not bounded by it, and the disjuncts of one
   split disjunction are its cases at one depth. *)
let split_depth = 8

(* [⊢ c ∨ ¬c] for a tester [c] at a value [v] of a quoted instance, its
   eliminator at [prop] applied to a branch for each constructor and to
   [v]: by the cases law at [v], with witnesses that avoid the goal's
   context and [c], [c] reduces to [⊤] or [⊥] in each case, at grade I;
   none for any other atom, or one whose branches do not reduce so. *)
let tester_decision session atom =
  let quotation = session.setting.quotation in
  let head, arguments = Syntax.strip_applications atom in
  let rec instances k = match Smt_terms.datatype quotation k with
    | Some instance -> instance :: instances (k + 1)
    | None -> [] in
  match List.rev arguments with
  | [] -> None
  | value :: _ ->
      Option.bind (List.find_opt (fun (instance : Smt_terms.instance) ->
          Option.equal alpha_equal (Some head) instance.tester
          && List.length arguments = Array.length instance.constructors + 1) (instances 0)) (fun instance ->
          let denial = Syntax.make_negation atom in
          match by_cases ~avoid:(session.setting.context @ free_variables atom)
                  ~target:(Some (Syntax.make_disjunction (atom, denial))) instance value (fun _ _ case ->
                      let tested = evaluate_test instance atom case in
                      let value = Syntax.right_side (conclusion tested) in
                      if alpha_equal value Syntax.truth_term then
                        Logic.left_disjunction (Logic.from_equals_truth tested) denial
                      else if alpha_equal value Syntax.falsity_term then
                        Logic.right_disjunction atom (Logic.from_equals_falsity tested)
                      else refuse "a tester's branch reduces to neither truth nor falsity") with
          | decided -> Some decided
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None)

(* The equations of the reads that the proof's rewriting lemmas rewrite
   through stores ([read_equations]), as known atoms: a read that rewriting
   replaces by a stored value leaves no lemma that concludes its equation,
   which chaining may need for the goal. A lemma whose reads do not walk
   gives none. *)
let read_seeds session =
  let setting = session.setting in
  List.concat_map (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Rewrite (SMT.Preprocess.Certificate.Equivalent (_, _, steps)))
        when List.exists (read_step setting.extended) steps ->
          (match read_equations ~control:setting.control setting.quotation setting.extended steps with
           | equations -> List.map (fun equation -> conclusion equation, true, equation) equations
           | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> [])
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> []) session.proof

(* [⊢ g = g'] for the goal [g] with its reads rewritten bottom up by the
   equations of the rewritten reads ([read_seeds], [read_rewriting]): the
   goal whose atoms the engine refuted after preprocessing; none when no
   read of the goal is rewritten. *)
let read_goal session goal =
  match List.map (fun (_, _, equation) -> equation) (read_seeds session) with
  | [] -> None
  | equations ->
      let rewritten = read_rewriting ~control:session.setting.control equations goal in
      if alpha_equal (Syntax.right_side (conclusion rewritten)) goal then None else Some rewritten

(* [⊢ x = y] where [x] and [y] are in one class, along the edges that
   reached each from the root. *)
let class_equation classes x y =
  let rec from_root term = match Atoms.find_opt term classes with
    | Some (_, Some (source, theorem)) -> transitivity (from_root source) theorem
    | Some (root, None) -> Conversion.reflexive root
    | None -> Internal_error.violated "a term of a class has no path from its root" in
  match Atoms.find_opt x classes, Atoms.find_opt y classes with
  | Some (root, _), Some (root', _) when alpha_equal root root' ->
      Some (transitivity (Conversion.sym (from_root x)) (from_root y))
  | (Some _ | None), _ -> None

(* The equations that lemmas mention, or that are the goal or a conjunct of
   it, that the known equations prove by symmetry and transitivity and
   that are not known true, each with its theorem: an equation known
   false is among them, and learning it refutes the case. *)
let closed_equations network goal known =
  let graph = equation_graph known in
  if Atoms.is_empty graph then [] else
  let classes = equation_classes graph in
  let rec conjuncts goal =
    if Syntax.is_conjunction goal then let a, b = Syntax.destruct_conjunction goal in conjuncts a @ conjuncts b
    else [goal] in
  let closed atom =
    if not (Syntax.is_equation atom) then None
    else
      let x, y = Syntax.destruct_equation atom in
      match Atoms.find_opt x classes, Atoms.find_opt y classes with
      | Some (root, _), Some (root', _) when alpha_equal root root' && not (alpha_equal x y) -> (
          match find network known atom with
          | Some (true, _) -> None
          | Some (false, _) | None -> Option.map (fun theorem -> atom, true, theorem) (class_equation classes x y))
      | (Some _ | None), _ -> None in
  let goals = List.filter (fun atom -> not (Atoms.mem atom network.watching)) (conjuncts goal) in
  List.filter_map closed goals
  @ Atoms.fold (fun atom _ learnt -> match closed atom with Some found -> found :: learnt | None -> learnt) network.watching []

(* The equations that two cases' known equations each prove and the outer
   known equations do not, as pairs of their theorems in the two cases:
   within each meet of a class of one case and a class of the other, the
   equation of its first term with each other term that the outer classes
   keep apart. *)
let joined_equations ~outer left right =
  let left = equation_classes (equation_graph left) and right = equation_classes (equation_graph right) in
  let outer = equation_classes (equation_graph outer) in
  let meets = Atoms.fold (fun term (left_root, _) meets ->
      match Atoms.find_opt term right with
      | Some (right_root, _) ->
          let key = Syntax.make_equation (left_root, right_root) in
          Atoms.update key (fun terms -> Some (term :: Option.value ~default:[] terms)) meets
      | None -> meets) left Atoms.empty in
  Atoms.fold (fun _ terms joined ->
      match List.rev terms with
      | [] | [_] -> joined
      | first :: others ->
          List.fold_left (fun joined term ->
              if Option.is_some (class_equation outer first term) then joined
              else match class_equation left first term, class_equation right first term with
                | Some l, Some r -> (l, r) :: joined
                | (Some _ | None), _ -> joined) joined others) meets []

(* Propagation from the assertions other than [denial], by default the
   goal's, and from the equations of rewritten reads ([read_seeds]),
   joining the cases of a known disjunction at each fixpoint ([join]) and,
   failing that, splitting into cases that a split justifies ([split]),
   each case closed in turn, at most [split_depth] deep and with at most
   four cases for each lemma in all, and as many joins. After the first
   fixpoint, propagation is settled: only lemmas that watch a literal a
   newly learnt atom decides are woken. *)
let close ~decide ?denial session goal =
  let denial = Option.value denial ~default:(Syntax.make_negation goal) in
  let network = {(network session) with premises = List.concat_map (fun (position, theorem) ->
      if List.memq theorem session.setting.memberships
         && not (alpha_equal (term session.setting.extended position) denial)
      then hypotheses theorem else []) session.assertions} in
  let seeds = List.filter_map (fun (position, theorem) ->
      let atom = term session.setting.extended position in
      if alpha_equal atom denial then None else Some (atom, true, theorem)) session.assertions
              @ read_seeds session in
  let cases = ref (4 * Array.length network.lemmas) in
  (* The decision of each atom asked, once: a tester's by its cases
     ([tester_decision]), and any other atom's by [decide]. *)
  let decisions = ref Atoms.empty in
  let decide atom = match Atoms.find_opt atom !decisions with
    | Some decided -> decided
    | None ->
        let decided = match tester_decision session atom with
          | Some _ as decided -> decided
          | None -> decide atom in
        decisions := Atoms.add atom decided !decisions;
        decided in
  (* The dilemma at a fixpoint: each case of a known disjunction whose
     disjuncts are both unknown is propagated alone, to its own fixpoint
     ([saturate]), and whatever both cases come to know is known by cases
     on the disjunction, at the disjunction's grade: an atom known alike
     in both, and an equation between terms that the known equations of
     each case join ([joined_equations]). So a chain of disjunctions, as
     a chain of diamonds of equations, is split one disjunction after
     another, rather than each within the cases of the one before. Both
     cases reaching the goal reach it. The disjunctions are tried in turn
     until one teaches something; propagated cases cost the joins, four
     for each lemma in all. *)
  let joins = ref (4 * Array.length network.lemmas) in
  let rec saturate ?settled goal known seeds =
    match propagate ?settled ~decide session network goal known seeds with
    | Reached _ as reached -> reached
    | Stuck (known, states) as stuck ->
        match closed_equations network goal known with
        | [] -> stuck
        | learnt -> saturate ~settled:states goal known learnt in
  (* The disjunctions to try, in turn: each one tried goes to the back, so
     that a join starts after the disjunction that last taught something,
     and gives up once it has tried each. A disjunction is tried in one
     orientation of the equations within it. *)
  let turns = Queue.create () and queued = ref Atoms.empty in
  let join goal known states =
    Atoms.iter (fun atom (holds, _) ->
        if holds && Syntax.is_disjunction atom then begin
          let atom = Option.value ~default:atom (in_term_order network atom) in
          if not (Atoms.mem atom !queued) then (queued := Atoms.add atom () !queued; Queue.add atom turns)
        end) known;
    let assumed atom = [atom, true, Conversion.assumption atom] in
    (* A case read without the lemmas: its disjunct and the disjunct's
       conjuncts, known true. *)
    let read atom =
      List.fold_left (fun known theorem -> Atoms.add (conclusion theorem) (true, theorem) known)
        known (Logic.conjuncts (Conversion.assumption atom)) in
    let learnt disjunction known left right =
      let alike = Atoms.fold (fun atom (holds, theorem) learnt ->
          if Atoms.mem atom known then learnt
          else match Atoms.find_opt atom right with
            | Some (holds', theorem') when holds = holds'
                                         && alpha_equal (conclusion theorem) (conclusion theorem') ->
                (atom, holds, Logic.disj_cases disjunction theorem theorem') :: learnt
            | Some _ | None -> learnt) left [] in
      alike @ List.map (fun (left, right) -> conclusion left, true, Logic.disj_cases disjunction left right)
          (joined_equations ~outer:known left right) in
    (* Read first ([light]), each disjunction's cases cost what its
       equations do; propagated, what its lemmas do. *)
    let rec try_ ~light remaining =
      if remaining = 0 || (not light && !joins < 1) then None
      else
        let atom = Queue.pop turns in
        Queue.add atom turns;
        let a, b = Syntax.destruct_disjunction atom in
        let unknown atom = Option.is_none (find network known atom) in
        match find network known atom with
        | Some (true, disjunction) when unknown a && unknown b ->
            Search_control.step session.setting.control;
            if light then
              match learnt disjunction known (read a) (read b) with
              | [] -> try_ ~light (remaining - 1)
              | learnt -> Some (`Learnt learnt)
            else begin
              decr joins;
              match saturate ~settled:states goal known (assumed a), saturate ~settled:states goal known (assumed b) with
              | Reached left, Reached right -> Some (`Reached (Logic.disj_cases disjunction left right))
              | Reached _, Stuck _ | Stuck _, Reached _ -> try_ ~light (remaining - 1)
              | Stuck (left, _), Stuck (right, _) ->
                  match learnt disjunction known left right with
                  | [] -> try_ ~light (remaining - 1)
                  | learnt -> Some (`Learnt learnt)
            end
        | Some _ | None -> try_ ~light (remaining - 1) in
    match try_ ~light:true (Queue.length turns) with
    | Some _ as joined -> joined
    | None -> try_ ~light:false (Queue.length turns) in
  (* A goal's proof from the known atoms, or why chaining stops short of it.
     A conjunctive goal stuck at a fixpoint is closed conjunct by conjunct,
     so that the cases one conjunct needs do not nest within those of
     another. A split on a known disjunction of several disjuncts,
     [a ∨ (b ∨ c)], makes a case of each disjunct at one depth: its
     disjuncts are its cases, as the values of a variable of a finite
     domain are. The atoms the cases so far assumed, latest first, are the
     [path] that, with the goal, directs the choice of the split. *)
  let rec close ?settled ~path depth goal known seeds =
    match saturate ?settled goal known seeds with
    | Reached theorem -> Ok theorem
    | Stuck (known, states) ->
        match join goal known states with
        | Some (`Reached theorem) -> Ok theorem
        | Some (`Learnt seeds) -> close ~settled:states ~path depth goal known seeds
        | None when Syntax.is_conjunction goal ->
            let conjunct goal = match find network known goal with
              | Some (true, theorem) -> Ok theorem
              | Some (false, _) | None -> close ~settled:states ~path depth goal known [] in
            let a, b = Syntax.destruct_conjunction goal in
            Result.bind (conjunct a) (fun left -> Result.map (Logic.conj left) (conjunct b))
        | None ->
        let focus = path @ [goal] in
        match if depth = 0 || !cases < 2 then None else split ~decide ~focus network goal known states with
        | None -> Error (stopped session network states)
        | Some (what, disjunction, left, right) ->
            let case seeds =
              let path = List.map (fun (atom, _, _) -> atom) seeds @ path in
              match close ~settled:states ~path (depth - 1) goal known seeds with
              | Ok _ as closed -> closed
              | Error reason when String.starts_with ~prefix:"a case split" reason -> Error reason
              | Error reason -> Error (Printf.sprintf "a case split on %s leaves a case where %s" what reason) in
            (* The cases of [⊢ l ∨ r], [r] split again at this depth while
               it is a disjunction of unknown disjuncts. Each case also
               knows the disjunctions [rests] it lies within, assumed, so
               that it does not split them again. *)
            let rec cases_of rests disjunction left right =
              cases := !cases - 2;
              Search_control.step session.setting.control;
              let further = match right with
                | [(atom, holds, assumption)] when holds && Syntax.is_disjunction atom ->
                    let a, b = Syntax.destruct_disjunction atom in
                    let unknown atom = Option.is_none (find network known atom) in
                    if unknown a && unknown b && !cases >= 2 then Some (atom, assumption, a, b) else None
                | [] | [_] | _ :: _ :: _ -> None in
              Result.bind (case (left @ rests)) (fun first ->
                  Result.map (fun second -> Logic.disj_cases disjunction first second)
                    (match further with
                     | Some (atom, assumption, a, b) ->
                         let assumed atom = [atom, true, Conversion.assumption atom] in
                         cases_of ((atom, true, assumption) :: rests) assumption (assumed a) (assumed b)
                     | None -> case (right @ rests))) in
            cases_of [] disjunction left right in
  Result.map (discharge_declared network) (close ~path:[] split_depth goal Atoms.empty seeds)

let chain_leaf ~decide ?denial session goal =
  if List.exists (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Array (Engine.Extensional _)) -> true
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> false) session.proof
  then Error "an array extensionality lemma chooses its witness classically"
  else if List.exists (function[@warning "-4"]
      | LRAT.Lemma (_, _, Basic.Skolem _) -> true
      | LRAT.Lemma _ | LRAT.Add _ | LRAT.Delete _ -> false) session.proof
  then Error "a Skolem lemma's witnesses are chosen only under the refutation's conclusion of falsity"
  else
    (* A goal whose reads preprocessing rewrote is chained, failing that,
       in its rewritten form, among whose atoms the lemmas lie, and the
       proof carried back by the reads' equations ([read_goal]). *)
    match close ~decide ?denial session goal with
    | Ok _ as closed -> closed
    | Error reason ->
        match read_goal session goal with
        | None -> Error reason
        | Some rewritten ->
            let denial = Option.value denial ~default:(Syntax.make_negation goal) in
            match close ~decide ~denial session (Syntax.right_side (conclusion rewritten)) with
            | Ok theorem -> Ok (equality_modus_ponens (Conversion.sym rewritten) theorem)
            | Error _ -> Error reason

let rec chain ~decide ?denial session goal =
  match session with
  | Refuting leaf -> chain_leaf ~decide ?denial leaf goal
  | Splitting split ->
      let exception Stopped of string in
      match cases ~target:(Some goal) (fun inner ->
          match chain ~decide ?denial inner goal with
          | Ok theorem -> theorem
          | Error reason -> raise (Stopped reason)) split with
      | theorem -> Ok theorem
      | exception Stopped reason -> Error reason
