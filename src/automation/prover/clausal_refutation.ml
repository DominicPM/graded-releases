[@@@warning "+4"]

(** Shared clausal certificate replay: only kernel cuts prove falsity. *)
open Kernel

module Engine = Graded_solvers.Smt_engine
module Engine_problem = Engine.Logic.Propositional.SAT.Problem
module Engine_step = Engine.Logic.Propositional.CNF.Proof.LRAT
module Atoms = Map.Make (struct type t = term let compare = Kernel.alpha_compare end)

let refuse operation message = Refusal.refuse (operation ^ ": " ^ message)
let require operation condition message = if not condition then refuse operation message

type 'a theory = {
  signature : signature;
  context : term list;
  bound : World.t;
  prove : Clause.literal list -> 'a -> thm;
}

type prepared = {
  operation : string;
  input_atoms : int;
  positions : int Atoms.t;
  numbered : term Dynarray.t;
  clauses : Clause.t list;
  problem : Engine_problem.problem_problem;
}

type checked_clause = {
  literals : Clause.literal list;
  theorem : thm;
}

(* Discharge a contradicted atom via its checked equivalence to falsity,
   without constructing the intermediate general implication. *)
let negate_hypothesis atom proof =
  let impossible = Logic.contradiction atom (Conversion.assumption Syntax.falsity_term) in
  Logic.from_equals_falsity (deduction_antisymmetry impossible proof)

(* Eliminate one falsified literal with a proved opposite unit. The direction
   of the cut keeps resolution intuitionistic even for positive units. *)
let resolve_refutation unit_proof sign atom proof =
  if sign then
    Conversion.cut_hypothesis
      (negate_hypothesis atom unit_proof) proof
  else
    Conversion.cut_hypothesis
      (negate_hypothesis atom proof) unit_proof

let prepare ?(atoms = []) ~operation ~control clauses =
  let additional = atoms in
  let require = require operation in
  Search_control.observe control @@ fun () ->
  let atoms = ref Atoms.empty and numbered = Dynarray.create () in
  let number atom =
    Search_control.step control;
    match Atoms.find_opt atom !atoms with
    | Some index -> index
    | None ->
        let index = Dynarray.length numbered in
        require (index < max_int / 2) "the propositional dimension exceeds the native watch range";
        Dynarray.add_last numbered atom;
        atoms := Atoms.add atom index !atoms;
        index in
  let native_literal (literal : Clause.literal) =
    let index = Graded_rational.natural_of_small (number literal.atom) in
    if literal.sign then Engine.Positive index else Engine.Negative index in
  let native_clauses = List.map (fun clause ->
      Search_control.step control;
      List.map native_literal (Clause.literals clause)) clauses in
  let input_atoms = Dynarray.length numbered in
  List.iter (fun atom -> ignore (number atom)) additional;
  let problem = {Engine_problem.variable_count =
                   Graded_rational.natural_of_small (Dynarray.length numbered);
                 clause_list = native_clauses} in
  {operation; input_atoms; positions = !atoms; numbered; clauses; problem}

let append_checked ~signature ~context ~bound ~control prepared checked =
  let require = require prepared.operation in
  Search_control.observe control @@ fun () ->
  let input_atoms = ref prepared.input_atoms in
  let check {literals; theorem} =
    Search_control.step control;
    let clause = Clause.make [] [] literals (Lazy.from_val theorem) in
    let literals = Clause.literals clause in
    let native_literals = List.map (fun (literal : Clause.literal) ->
        Search_control.step control;
        let position = match Atoms.find_opt literal.atom prepared.positions with
          | Some position -> position
          | None -> refuse prepared.operation "a checked initial clause contains an unknown atom" in
        input_atoms := max !input_atoms (position + 1);
        let position = Graded_rational.natural_of_small position in
        if literal.sign then Engine.Positive position else Engine.Negative position) literals in
    require (Kernel.alpha_equal (conclusion theorem) Syntax.falsity_term)
      "a checked initial clause does not prove falsity";
    let expected = List.map Clause.hypothesis literals in
    require (List.for_all (fun hypothesis ->
        Search_control.step control;
        List.exists (Kernel.alpha_equal hypothesis) expected) (hypotheses theorem))
      "a checked initial clause has an unexpected hypothesis";
    let theorem = List.fold_left (fun theorem hypothesis ->
        Search_control.step control;
        if List.exists (Kernel.alpha_equal hypothesis) (hypotheses theorem) then theorem
        else Logic.add_assum hypothesis theorem) theorem expected in
    let assume = Kernel.assume ~context:(Context.of_terms context) in
    let assumptions = List.map (fun hypothesis ->
        Search_control.step control;
        "", assume hypothesis) expected in
    let goal = {Tactics.ctx = context; asl = assumptions; ambient = [];
                w = Syntax.falsity_term; bound} in
    let theorem = Proof_state.certify signature goal
        ~operation:(prepared.operation ^ " checked initial clause") theorem in
    Clause.make [] [] literals (Lazy.from_val theorem), native_literals in
  let checked = List.map check checked in
  let new_clauses, new_native = List.fold_right (fun (clause, native) (clauses, natives) ->
      Search_control.step control;
      clause :: clauses, native :: natives) checked ([], []) in
  let append existing added = List.fold_right (fun value rest ->
      Search_control.step control;
      value :: rest) existing added in
  let clauses = append prepared.clauses new_clauses in
  let clause_list = append prepared.problem.Engine_problem.clause_list new_native in
  let problem = {prepared.problem with Engine_problem.clause_list = clause_list} in
  {prepared with input_atoms = !input_atoms; clauses; problem}

let problem prepared = prepared.problem
let input_atom_count prepared = prepared.input_atoms
let atom_count prepared = Dynarray.length prepared.numbered
let atom prepared index =
  if index < 0 || index >= atom_count prepared then None
  else Some (Dynarray.get prepared.numbered index)

type evidence = Source of int * Clause.t | Derived of thm

type replay_clause = {literals : Graded_rational.natural Engine.literal list; evidence : evidence}

(** A fact proves the signed atom itself; a refutation proves falsity under
    its opposite. Only negative refutations can become facts at grade I.
    Both representations are local to one RUP candidate and cleared together. *)
type unit_evidence = Fact of thm | Refutation of thm
type assigned_unit = {sign : bool; mutable evidence : unit_evidence}

(* A refusal of the untrusted certificate or of a theory lemma's evidence
   during replay. It is kept apart from a kernel rule refusing a step that
   replay builds from input it has checked, which only a defect of replay
   can make ({!Search.reconstruct}), and reported as {!Refusal.Refused} once
   replay has stopped. *)
exception Refused of string

(* The input clauses a refutation rests on, conjoined into one hypothesis.
   Every inference of replay joins the hypotheses of its premises, so a
   clause derived from input clauses each assumed apart carries all of those
   it rests on, and each of its cuts costs work in their number. Derived
   from their conjunction instead, a clause carries that one hypothesis
   besides its literals', and a cut costs work in its literals alone.

   An input clause's theorem proves falsity from its literals' hypotheses
   and its own. Its conjunct is that theorem with the literals' hypotheses
   discharged, in their order, so that the conjunct rests on the clause's
   own hypotheses alone, which the conjunction, proved from the conjuncts
   at the end, brings back. The conjunction is a balanced tree, its nodes
   in heap order, node [k] above nodes [2k + 1] and [2k + 2], and each
   node's conclusion is proved from it once, when a clause beneath it is
   first used.

   Input clauses that all rest on one hypothesis, such as the clauses
   projected from one assumed normal form, gain nothing from it: a clause
   derived from them carries that hypothesis alone besides its literals',
   as it would carry the conjunction, and the conjuncts' discharges and the
   members' openings would be spent for nothing. They are replayed from
   their own theorems. *)
type bundle = {
  formula : term;
  (* The discharged theorem of each member, by its position. *)
  conjuncts : thm array;
  (* The members' indices among the input clauses, increasing. *)
  members : int array;
  (* Each input clause's leaf, if it is a member. *)
  leaf : int option array;
  proved : thm option array;
  (* Each member's theorem proved from the conjunction, by its index. *)
  opened : thm option array;
}

let literal_hypotheses clause = List.map Clause.hypothesis (Clause.literals clause)

(* Whether the members rest on more than one hypothesis besides their
   literals'. *)
let rest_on_several ~control inputs members =
  let shared = ref None in
  Array.exists (fun index ->
      let clause = inputs.(index) in
      let literals = literal_hypotheses clause in
      List.exists (fun hypothesis ->
          Search_control.step control;
          if List.exists (Kernel.alpha_equal hypothesis) literals then false
          else match !shared with
            | None -> shared := Some hypothesis; false
            | Some shared -> not (Kernel.alpha_equal shared hypothesis))
        (hypotheses (Clause.theorem clause))) members

let make_bundle ~control inputs members =
  if not (rest_on_several ~control inputs members) then None else
  let count = Array.length members in
  let size = 2 * count - 1 in
  let conjuncts = Array.map (fun index ->
      Search_control.step control;
      let clause = inputs.(index) in
      List.fold_right (fun hypothesis theorem ->
          Search_control.step control;
          Logic.discharge hypothesis theorem) (literal_hypotheses clause) (Clause.theorem clause)) members in
  let nodes = Array.make size Syntax.truth_term and leaf = Array.make (Array.length inputs) None in
  Array.iteri (fun position index ->
      nodes.(count - 1 + position) <- conclusion conjuncts.(position);
      leaf.(index) <- Some (count - 1 + position)) members;
  for node = count - 2 downto 0 do
    Search_control.step control;
    nodes.(node) <- Syntax.make_conjunction (nodes.(2 * node + 1), nodes.(2 * node + 2))
  done;
  Some {formula = nodes.(0); conjuncts; members; leaf; proved = Array.make size None;
        opened = Array.make (Array.length inputs) None}

let rec node_theorem control bundle node =
  match bundle.proved.(node) with
  | Some theorem -> theorem
  | None ->
      Search_control.step control;
      let theorem =
        if node = 0 then Conversion.assumption bundle.formula
        else
          let parent = node_theorem control bundle ((node - 1) / 2) in
          if node mod 2 = 1 then Logic.left_conjunct parent else Logic.right_conjunct parent in
      bundle.proved.(node) <- Some theorem;
      theorem

(* A member's theorem from the conjunction: its conjunct with the
   literals' hypotheses assumed again, one for each that was discharged. *)
let bundled_theorem control bundle inputs index node =
  match bundle.opened.(index) with
  | Some theorem -> theorem
  | None ->
      let theorem = List.fold_left (fun theorem _ ->
          Search_control.step control;
          Logic.undischarge theorem) (node_theorem control bundle node) (literal_hypotheses inputs.(index)) in
      bundle.opened.(index) <- Some theorem;
      theorem

(* The conjunction from the members' discharged theorems, joined from the
   leaves up. *)
let prove_bundle control bundle =
  let count = Array.length bundle.members in
  let proofs = Array.make (2 * count - 1) None in
  Array.iteri (fun position conjunct -> proofs.(count - 1 + position) <- Some conjunct) bundle.conjuncts;
  let get node = match proofs.(node) with Some proof -> proof | None -> Internal_error.violated "a bundle node is unproved" in
  for node = count - 2 downto 0 do
    Search_control.step control;
    proofs.(node) <- Some (Logic.conj (get (2 * node + 1)) (get (2 * node + 2)))
  done;
  get 0

let replay_certificate ?theory ~fresh ~premises ?learned ?bundled ~control prepared next_step =
  let {operation; input_atoms = _; numbered; clauses; problem} = prepared in
  let refuse message = raise (Refused (operation ^ ": " ^ message)) in
  let require condition message = if not condition then refuse message in
  (* Each declared fresh variable [v], with its evidence [⊢ ∃x. P x], and
     the assumption [P v] that theory lemmas may rest on. *)
  let declared = List.map (fun (variable, existence) ->
      Search_control.step control;
      require (Option.is_some theory) "a fresh variable is declared without a theory";
      require (Kernel.is_variable variable) "a declared fresh witness is not a variable";
      let statement = conclusion existence in
      require (Syntax.is_exists statement) "a declared fresh witness's evidence is not an existence";
      let bound, body = Syntax.destruct_exists statement in
      require (type_equal (type_of bound) (type_of variable))
        "a declared fresh witness's evidence is at another type";
      require (not (is_free_in variable statement || List.exists (is_free_in variable) (hypotheses existence)))
        "a declared fresh witness occurs in its own evidence";
      let opened = Conversion.beta_conversion (make_application (make_abstraction (bound, body), variable)) in
      variable, existence, Syntax.right_side (conclusion opened)) fresh in
  let rec distinct = function
    | [] -> ()
    | (variable, _, _) :: rest ->
        require (not (List.exists (fun (other, _, _) -> alpha_equal variable other) rest))
          "a fresh witness is declared twice";
        distinct rest in
  distinct declared;
  Option.iter (fun {context; _} ->
      require (not (List.exists (fun (variable, _, _) -> List.exists (alpha_equal variable) context) declared))
        "a declared fresh witness is a variable of the context") theory;
  (* Identifiers remain consecutive, but deletion should release storage:
     an append-only array would retain a slot for every historical addition. *)
  let store = Hashtbl.create 32 and next = ref 0 in
  List.iter2 (fun clause literals ->
      Search_control.step control;
      Hashtbl.add store !next {literals; evidence = Source (!next, clause)};
      incr next) clauses problem.Engine_problem.clause_list;
  let inputs = Array.of_list clauses in
  let bundle = match bundled with
    | Some members when Array.length members >= 2 && Option.is_none learned ->
        make_bundle ~control inputs members
    | Some _ | None -> None in
  let index value =
    Search_control.step control;
    match Graded_rational.natural_index value with
    | Some value when value >= 0 -> value
    | _ -> refuse "a certificate index is outside the machine range" in
  let position = function Engine.Positive value | Engine.Negative value ->
    let at = index value in
    require (at < Dynarray.length numbered) "a certificate literal is outside the problem";
    at in
  let positive = function Engine.Positive _ -> true | Engine.Negative _ -> false in
  let atom literal = Dynarray.get numbered (position literal) in
  let hypothesis literal =
    let atom = atom literal in
    if positive literal then Syntax.make_negation atom else atom in
  let get identifier =
    let identifier = index identifier in
    require (identifier < !next) "a hint names a forward or absent clause";
    match Hashtbl.find_opt store identifier with
    | Some clause -> clause
    | None -> refuse "a hint names a deleted clause" in
  let theorem = function
    | Source (index, clause) ->
        (match bundle with
         | Some bundle -> (match bundle.leaf.(index) with
             | Some node -> bundled_theorem control bundle inputs index node
             | None -> Clause.theorem clause)
         | None -> Clause.theorem clause)
    | Derived theorem -> theorem in
  let add_assumption hypothesis proof =
    (* Most candidate literals already occur after propagation. Weakening an
       existing hypothesis would rebuild discharge/modus-ponens proofs without
       changing this judgement. Missing candidate hypotheses still need that
       checked construction, including literals unused by an early conflict. *)
    if List.exists (fun present -> Work_budget.step (); Kernel.alpha_equal hypothesis present)
        (hypotheses proof) then proof
    else Logic.add_assum hypothesis proof in
  (* Reuse one assignment array: clearing only touched entries keeps replay
     proportional to certificate work rather than variables times steps.
     Units need only their checked theorem, not a sorted Clause.t wrapper. *)
  let assignment = Array.make (Dynarray.length numbered) None in
  let resolve_unit unit sign atom proof =
    match unit.evidence with
    | Fact fact -> Conversion.cut_hypothesis fact proof
    | Refutation refutation when not unit.sign ->
        let fact = negate_hypothesis atom refutation in
        unit.evidence <- Fact fact;
        Conversion.cut_hypothesis fact proof
    (* A refutation under [¬a] does not constructively prove [a]. Keep the
       original direction of the cut for these propagated positive units. *)
    | Refutation refutation -> resolve_refutation refutation sign atom proof in
  let prove literals hints =
    let touched = ref [] in
    let assign at value =
      if assignment.(at) = None then touched := at :: !touched;
      assignment.(at) <- Some value in
    let conflict = ref None in
    List.iter (fun literal ->
        Search_control.step control;
        let at = position literal and sign = not (positive literal) in
        match assignment.(at) with
        | Some previous when previous.sign = sign -> ()
        | previous ->
            let atom = Dynarray.get numbered at in
            let assumed = Conversion.assumption (if sign then atom else Syntax.make_negation atom) in
            (match previous with
             | Some {evidence = Fact opposite; _} ->
                 let asserted, denied = if sign then assumed, opposite else opposite, assumed in
                 conflict := Some (Logic.modus_ponens (Logic.not_elim denied) asserted)
             | Some {evidence = Refutation _; _} -> Internal_error.violated "a clause's own literal is refuted before it is assumed"
             | None -> assign at {sign; evidence = Fact assumed})) literals;
    let rec propagate = function
      | _ when Option.is_some !conflict ->
          (match !conflict with Some contradiction -> contradiction | None -> Internal_error.violated "a conflict vanished")
      | [] -> refuse "RUP hints do not reach a contradiction"
      | hint :: rest ->
          Search_control.step control;
          let clause = get hint in
          let open_literal = ref None in
          (* Validate the whole hint before forcing its proof. A second scan
             makes the cuts without allocating/reversing a list of every
             falsified literal of a wide clause. *)
          List.iter (fun literal ->
              Search_control.step control;
              match assignment.(position literal) with
              | None ->
                  require (Option.is_none !open_literal) "a propagation hint has more than one open literal";
                  open_literal := Some literal
              | Some unit ->
                  require (unit.sign <> positive literal) "a propagation hint is already satisfied") clause.literals;
          let proof = List.fold_left (fun proof literal ->
              Search_control.step control;
              let at = position literal in
              match assignment.(at) with
              | None -> proof
              | Some unit -> resolve_unit unit (positive literal) (Dynarray.get numbered at) proof)
              (theorem clause.evidence) clause.literals in
          (match !open_literal with
           | None -> proof
           | Some literal ->
               assign (position literal) {sign = positive literal; evidence = Refutation proof};
               propagate rest) in
    let proof = propagate hints in
    List.iter (fun at -> Search_control.step control; assignment.(at) <- None) !touched;
    (* Unused candidate assumptions are harmless weakening, and ensure every
       advertised literal remains available to later exact resolution cuts. *)
    List.fold_left (fun proof literal ->
        Search_control.step control;
        add_assumption (hypothesis literal) proof) proof literals in
  let canonical identifier literals =
    require (index identifier = !next) "an addition has a nonconsecutive identifier";
    List.iter (fun literal -> ignore (position literal)) literals;
    let compare left right =
      Search_control.step control;
      let order = Int.compare (position left) (position right) in
      if order = 0 then Bool.compare (positive left) (positive right) else order in
    List.sort_uniq compare literals in
  let save literals proof =
    require (!next < max_int) "the certificate exhausts the identifier range";
    Hashtbl.add store !next {literals; evidence = Derived proof};
    (match learned with None -> () | Some observe -> observe !next proof);
    incr next in
  let theory_proof literals certificate =
    match theory with
    | None -> refuse "the propositional certificate contains a theory lemma"
    | Some {signature; context; bound; prove} ->
        let literals = List.map (fun literal ->
            Search_control.step control;
            {Clause.sign = positive literal; atom = atom literal}) literals in
        (* A lemma may rest on the declared assumptions, with their fresh
           variables in its context, and on the admitted premises. *)
        let context = context @ List.map (fun (variable, _, _) -> variable) declared in
        let assume = Kernel.assume ~context:(Context.of_terms context) in
        let assumptions = List.map (fun literal ->
            Search_control.step control;
            let hypothesis = Clause.hypothesis literal in
            "", assume hypothesis) literals
          @ List.map (fun (_, _, assumption) -> "", assume assumption) declared
          @ List.map (fun premise -> "", assume premise) premises in
        let goal = {Tactics.ctx = context; asl = assumptions; ambient = [];
                    w = Syntax.falsity_term; bound} in
        (* The callback proposes evidence, never authority. In particular a
           theorem with extra hypotheses, a foreign signature, an escaping
           context or an excessive grade cannot become a stored clause. *)
        let proof = match prove literals certificate with
          | proof -> proof
          | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> refuse ("a theory lemma is not proved: " ^ reason) in
        let proof = List.fold_left (fun proof literal ->
            Search_control.step control;
            add_assumption (Clause.hypothesis literal) proof) proof literals in
        match Proof_state.certify signature goal ~operation:(operation ^ " theory lemma") proof with
        | theorem -> theorem
        | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> raise (Refused reason) in
  let rec replay () =
    match next_step () with
    | None -> refuse "the certificate contains no empty-clause derivation"
    | Some step ->
        Search_control.step control;
        (match step with
         | Engine_step.Lemma (identifier, literals, certificate) ->
             let stored = canonical identifier literals in
             (* A theory certificate may index its hypotheses in the original
                literal order. Canonicalise storage, never its callback input. *)
             let proof = theory_proof literals certificate in
             if List.is_empty stored then proof
             else (save stored proof; replay ())
         | Engine_step.Delete identifiers ->
             List.iter (fun identifier ->
                 let identifier = index identifier in
                 require (identifier < !next) "a deletion names a forward clause";
                 Hashtbl.remove store identifier) identifiers;
             replay ()
         | Engine_step.Add (identifier, literals, hints) ->
             let literals = canonical identifier literals in
             let proof = prove literals hints in
             if List.is_empty literals then proof
             else (save literals proof; replay ())) in
  let theorem = replay () in
  require (Kernel.alpha_equal (conclusion theorem) Syntax.falsity_term)
    "certificate replay did not derive falsity";
  (* The conjunction gives way to the input clauses' own theorems. *)
  let theorem = match bundle with
    | Some bundle when List.exists (Kernel.alpha_equal bundle.formula) (hypotheses theorem) ->
        Conversion.cut_hypothesis (prove_bundle control bundle) theorem
    | Some _ | None -> theorem in
  (* Discharge the declared assumptions by ∃-elimination, the latest first,
     since a later evidence may mention an earlier variable. *)
  List.fold_left (fun theorem (variable, existence, _) ->
      Search_control.step control;
      match Logic.choose variable existence theorem with
      | discharged -> discharged
      | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> refuse ("a declared fresh witness is not discharged: " ^ message))
    theorem (List.rev declared)

let reconstruct_next_with ?theory ?(fresh = []) ?(premises = []) ?learned ?bundled ~control prepared next_step =
  match
    Search_control.reconstruct control @@ fun () ->
    Search_control.observe control @@ fun () ->
    Search.reconstruct (prepared.operation ^ " certificate") @@ fun () ->
    replay_certificate ?theory ~fresh ~premises ?learned ?bundled ~control prepared next_step
  with
  | theorem -> theorem
  | exception Refused reason -> Refusal.refuse reason

let reconstruct_next ?theory ?fresh ?premises ~control prepared next_step =
  reconstruct_next_with ?theory ?fresh ?premises ~control prepared next_step

module For_test = struct
  let reconstruct_next ?theory ~learned ~control prepared next_step =
    Callback_guard.scoped @@ fun guard ->
    let observe = guard.wrap (fun (identifier, proof) -> learned identifier proof) in
    reconstruct_next_with ?theory ~learned:(fun identifier proof -> observe (identifier, proof))
      ~control prepared next_step
end


type 'certificate certificate =
  | Trimmed of 'certificate Engine_step.step list
  | Untrimmed of 'certificate Engine_step.step list

let slice ~theory ~control prepared steps =
  let input_clauses = List.fold_left (fun count _ -> Search_control.step control; count + 1) 0 prepared.clauses in
  let steps, statistics = Lrat_slice.slice ~operation:prepared.operation ~control
      ~input_clauses ~atoms:(atom_count prepared) ~allow_theory:theory steps in
  if Search_control.tracing control then Search_control.report control ~engine:prepared.operation
      (Printf.sprintf "certificate slice: %d of %d additions retained; %d replay steps from %d source steps; %d learned entries retired at last use"
         statistics.retained_additions statistics.scanned_additions
         statistics.replay_steps statistics.scanned_steps statistics.retired_additions);
  steps

(* The input clauses that the first empty clause of [steps] rests on, in
   increasing order: those that its derivation reads, through the additions
   it depends on. An addition reads its hints up to the one that its
   literals' negations falsify, as replay does ({!replay_certificate}),
   which is found here by propagating the signs alone. Replay proves those
   input clauses from their conjunction, so that its theorem rests on
   exactly the input clauses that it uses, as a replay assuming each apart
   does. A malformed trace yields some set: replay checks every step
   whatever it is, and assumes an input clause outside the set apart. *)
let rested_on ~control prepared steps =
  let inputs = List.length prepared.clauses in
  let index value = match Graded_rational.natural_index value with Some value when value >= 0 -> Some value | _ -> None in
  let literal = function
    | Engine.Positive value -> Option.map (fun at -> at, true) (index value)
    | Engine.Negative value -> Option.map (fun at -> at, false) (index value) in
  let clauses = Hashtbl.create 64 and reads = Hashtbl.create 64 in
  List.iteri (fun identifier literals -> Hashtbl.replace clauses identifier (List.filter_map literal literals))
    prepared.problem.Engine_problem.clause_list;
  (* The hints an addition reads before its literals' negations, with the
     units the hints before force, falsify one. *)
  let read literals hints =
    let assignment = Hashtbl.create 16 in
    let conflict = ref false in
    List.iter (fun (at, sign) ->
        match Hashtbl.find_opt assignment at with
        | Some value when value = sign -> conflict := true
        | Some _ | None -> Hashtbl.replace assignment at (not sign)) literals;
    let rec go acc = function
      | _ when !conflict -> List.rev acc
      | [] -> List.rev acc
      | hint :: rest ->
          Search_control.step control;
          let acc = hint :: acc in
          match Hashtbl.find_opt clauses hint with
          | None -> List.rev acc
          | Some hint_literals ->
              let open_literals = List.filter (fun (at, sign) ->
                  Hashtbl.find_opt assignment at <> Some (not sign)) hint_literals in
              match open_literals with
              | [] -> List.rev acc
              | [(at, sign)] when not (Hashtbl.mem assignment at) -> Hashtbl.replace assignment at sign; go acc rest
              | _ -> List.rev acc in
    go [] hints in
  let rec first_empty = function
    | [] -> None
    | step :: rest ->
        Search_control.step control;
        (match step with
         | Engine_step.Add (identifier, literals, hints) ->
             let literals = List.filter_map literal literals in
             Option.iter (fun identifier ->
                 Hashtbl.replace clauses identifier literals;
                 Hashtbl.replace reads identifier (read literals (List.filter_map index hints))) (index identifier);
             if List.is_empty literals then index identifier else first_empty rest
         | Engine_step.Lemma (identifier, literals, _) ->
             if List.is_empty literals then None
             else begin
               Option.iter (fun identifier -> Hashtbl.replace clauses identifier (List.filter_map literal literals))
                 (index identifier);
               first_empty rest
             end
         | Engine_step.Delete _ -> first_empty rest) in
  let used = Array.make inputs false and visited = Hashtbl.create 64 in
  let rec visit = function
    | [] -> ()
    | identifier :: rest ->
        Search_control.step control;
        if identifier < inputs then (used.(identifier) <- true; visit rest)
        else if Hashtbl.mem visited identifier then visit rest
        else begin
          Hashtbl.add visited identifier ();
          visit (List.rev_append (Option.value ~default:[] (Hashtbl.find_opt reads identifier)) rest)
        end in
  Option.iter (fun empty -> visit [empty]) (first_empty steps);
  let members = ref [] in
  for index = inputs - 1 downto 0 do if used.(index) then members := index :: !members done;
  Array.of_list !members

let reconstruct ?theory ?fresh ?premises ~control prepared certificate =
  (* A trimmed trace already holds only the empty clause's dependencies, with
     each entry deleted after its last use, so slicing it would retain every
     addition and only add work. *)
  let steps = match certificate with
    | Trimmed steps -> steps
    | Untrimmed steps -> slice ~theory:(Option.is_some theory) ~control prepared steps in
  let bundled = rested_on ~control prepared steps in
  (* Retain only the cursor so callers may release consumed trace prefixes. *)
  let remaining = ref steps in
  reconstruct_next_with ?theory ?fresh ?premises ~bundled ~control prepared (fun () ->
      match !remaining with
      | [] -> None
      | step :: rest -> remaining := rest; Some step)
