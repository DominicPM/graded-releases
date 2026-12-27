[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module SMT = Graded_solvers.Smt_engine.Logic.SMT

type unrefuted =
  | Satisfied
  | Undecided of string

type explored = (SMT.Core.Model.model, SMT.Terms.Table.node) SMT.Certificate.Basic.outcome

type search = {
  propose : SMT.Certificate.Check.problem -> (Certificate_replay.certificate, unrefuted) result;
  remaining : SMT.Certificate.Check.problem -> (Certificate_replay.certificate, unrefuted) result;
  explore : SMT.Certificate.Check.problem -> (explored, string) result;
  refusals : unit -> int;
}

type outcome =
  | Proved of thm
  | Classical of thm
  | Refused of string
  | Defect of string

(* The allowances of the arithmetic leaves' replay, which bound the kernel
   work of one lemma whatever the engine proposes. Per lemma, 256 inputs and
   weights and 4096 terms, with coefficients and weights of 4096 bits, whose
   products, and the sums of two of those, in intermediate facts take at
   most 2 ⋅ 4096 + 1 bits. A lemma's unknowns are the terms of its own
   atoms, so the variable allowance only guards against a malformed
   certificate. *)
let replay_limits : Linear_weights.limits = {
  max_inputs = 256; max_variables = 100_000; max_terms = 4096; max_weights = 256;
  max_bits = 4096; max_intermediate_bits = 8193}

let default_work = 1_000_000

let engine ~control ?(work = default_work) () =
  (* The steps that every search of the request has spent, and the lemmas
     that its theories have withheld because the checker's test refused
     them. *)
  let spent = ref 0 and refused = ref 0 in
  let withheld count =
    let count = Option.value ~default:max_int (Graded_rational.natural_index count) in
    if count > 0 then begin
      refused := !refused + count;
      Proof_trace.event Proof_trace.Engine "smt engine refusals" (fun () ->
          Printf.sprintf "the engine's theories withheld %d lemmas that the checker's test refused" count)
    end in
  let search ~allowance problem =
    let limits = {SMT.Engine.defaults with steps = Graded_rational.natural_of_small allowance} in
    let charge = 1 + List.length problem.SMT.Certificate.Check.assertions in
    Proof_trace.span Proof_trace.Engine "smt engine search" (fun () ->
        Search_control.bounded_proposal ~spent:(fun steps -> spent := !spent + steps) ~allowance ~charge
          control (fun () ->
            let outcome, count = Solver_control.with_charge ~charge:Work_budget.charge (fun () ->
                SMT.Engine.search_problem_with_refusals problem limits) in
            withheld count;
            outcome)) in
  let run ~allowance ~exhausted problem =
    let number value = Z.to_string (Graded_rational.integer_of_natural value) in
    match search ~allowance problem with
    | None -> Error (Undecided exhausted)
    | Some (Refuted certificate) -> Ok certificate
    | Some (Model _) -> Error Satisfied
    | Some (Unknown (Budget k)) ->
        Error (Undecided (Printf.sprintf "the engine's search ran out of its budget %s" (number k)))
    | Some (Unknown (Unsupported k)) ->
        Error (Undecided (Printf.sprintf "no theory of the engine supports the problem's fragment %s" (number k)))
    | Some (Unknown Incomplete) -> Error (Undecided "a theory of the engine stopped without deciding its constraints") in
  let propose = run ~allowance:work
      ~exhausted:(Printf.sprintf "the engine's search spent its allowance of %d steps; raise smt (work n)" work) in
  let shared_exhausted = Printf.sprintf "the searches of the request spent its allowance of %d steps; raise smt (work n)"
      work in
  let remaining problem =
    let left = work - !spent in
    if left < 1 then Error (Undecided shared_exhausted) else run ~allowance:left ~exhausted:shared_exhausted problem in
  let explore problem =
    let left = work - !spent in
    if left < 1 then Error shared_exhausted
    else Option.to_result ~none:shared_exhausted (search ~allowance:left problem) in
  {propose; remaining; explore; refusals = (fun () -> !refused)}

(* How a branch of the route stops without a theorem. *)
exception Stopped of outcome

let refused reason = raise (Stopped (Refused reason))
let defect reason = raise (Stopped (Defect reason))

(* The shape of a goal: falsity needs no denial, a negation asserts its
   body, an implication assumes its antecedent, a conjunction is proved by
   its conjuncts, denied whole first when one of them would be denied, and
   any other goal is denied. *)
type shape =
  | Falsity
  | Negation of term
  | Implication of term * term
  | Conjunction
  | Denied of term

let shape goal =
  if alpha_equal goal Syntax.falsity_term then Falsity
  else if Syntax.is_negation goal then Negation (Syntax.destruct_negation goal)
  else if Syntax.is_implication goal then
    (let a, b = Syntax.destruct_implication goal in Implication (a, b))
  else if Syntax.is_conjunction goal then Conjunction
  else Denied goal

(* A premise asserted: a ground proposition as it stands, or a universal
   one as quantified facts. *)
type 'facts premise =
  | Ground of thm
  | Universal of 'facts

(* The premises, the first of each proposition in order. *)
let premises theorems =
  let _, kept = List.fold_left (fun (seen, kept) theorem ->
      let statement = conclusion theorem in
      if Term_map.mem statement seen then seen, kept
      else Term_map.add statement () seen,
           (if Syntax.is_forall statement then Universal theorem else Ground theorem) :: kept)
      (Term_map.empty, []) theorems in
  List.rev kept

(* Apply [f] once to each physically distinct subterm of the terms, a bound
   variable among them, charging the control a step for each. *)
let each_subterm ~control f terms =
  let seen = Term_nodes.create 32 in
  let rec walk = function
    | [] -> ()
    | term :: pending ->
        Search_control.step control;
        if Term_nodes.mem seen term then walk pending
        else begin
          Term_nodes.add seen term ();
          f term;
          match term with
          | Application (g, x, _) -> walk (g :: x :: pending)
          | Abstraction (binder, body, _) -> walk (var_term binder :: body :: pending)
          | Variable _ | Constant _ -> walk pending
        end in
  walk terms

module Types = Set.Make (struct type t = simple_type let compare = type_compare end)

(* The types of the assertions' subterms. *)
let types ~control theorems =
  let types = ref Types.empty in
  each_subterm ~control (fun term -> types := Types.add (type_of term) !types) (List.map conclusion theorems);
  !types

module Symbols = Map.Make (struct type t = constant symbol let compare = symbol_compare end)

(* The constants of terms other than the logical ones, each with the types
   at which the terms use it. *)
let constants ~control terms =
  let found = ref Symbols.empty in
  each_subterm ~control (function
      | Constant (symbol, ty) when not (Syntax.is_logical_symbol symbol) ->
          let types = Option.value ~default:[] (Symbols.find_opt symbol !found) in
          if not (List.exists (type_equal ty) types) then found := Symbols.add symbol (ty :: types) !found
      | Variable _ | Constant _ | Application _ | Abstraction _ -> ()) terms;
  !found

(* The instances of the law of [drop] of an SMT-LIB vocabulary
   ({!Smtlib_registration}), [lift (drop p) ⇔ p], at each condition [p]
   that the terms decide by the vocabulary's [drop], outside a binder, each
   once, in the order met, when the [bound] admits the law's grade. *)
let dropped ~control vocabulary ~bound terms =
  let law = Derivation_registry.fact vocabulary "drop" in
  if not (World.leq (Tactics.support law) bound) then []
  else
    let drop = Derivation_registry.term vocabulary "drop" in
    let conditions = ref [] in
    let rec walk = function
      | Application (head, p, _) when alpha_equal head drop ->
          if not (List.exists (alpha_equal p) !conditions) then conditions := p :: !conditions;
          walk p
      | Application (f, x, _) -> walk f; walk x
      | Variable _ | Constant _ | Abstraction _ -> () in
    List.iter (fun term -> Search_control.step control; walk term) terms;
    List.rev_map (fun p ->
        if Syntax.is_forall (conclusion law) then Logic.specialise_matching p law
        else Internal_error.violated "the registered law of drop binds no condition") !conditions

(* Each theorem restated with its dictionaries as the elaborator writes an
   instance's ([Rewrite.ground_dictionaries_conversion]). *)
let restated ~control (environment : Algebra_laws.environment) theorems =
  let canonical = Conversion.try_conversion (Rewrite.ground_dictionaries_conversion environment.dictionaries) in
  List.map (fun theorem ->
      Search_control.step control;
      let equation = canonical (conclusion theorem) in
      let left, right = Syntax.destruct_equation (conclusion equation) in
      if alpha_equal left right then theorem else equality_modus_ponens equation theorem) theorems

(* The instances of the laws deciding each Boolean test [r x y] of the
   terms outside a binder, as {!Evaluation.literal_comparison} reads them
   ({!Evaluation.boolean_test_laws}): [x < y ⇒ (x <? y) = True] and
   [y ≤ x ⇒ (x <? y) = False] at [x <? y], each premise with its
   dictionaries as the elaborator writes an instance's, as the assertions
   are, each test once, in the order met, where the [bound] admits the
   law's grade. Quotation reads the test as a term of its own, as in
   [if x <? y then x else y], which these relate to the comparisons. *)
let decided_tests ~control (environment : Algebra_laws.environment) ~bound terms =
  let laws =
    let read = Evaluation.boolean_test_laws environment.simplifier and known = Hashtbl.create 8 in
    fun name -> match Hashtbl.find_opt known name with
      | Some found -> found
      | None -> let found = read name in Hashtbl.add known name found; found in
  let consequent body = Syntax.left_side (snd (Syntax.destruct_implication body)) in
  let instance t law =
    match Rewrite.part_match consequent law t with
    | exception Refusal.Refused _ -> None
    | instance when World.leq (Tactics.support instance) bound && alpha_equal (consequent (conclusion instance)) t ->
        Some instance
    | _ -> None in
  let tests = ref [] and met = Algebra_terms.Alpha.create 32 and seen = Term_nodes.create 32 in
  let rec walk term =
    Search_control.step control;
    if not (Term_nodes.mem seen term) then begin
      Term_nodes.add seen term ();
      match term with
      | Application (Application (r, x, _), y, _) ->
          (match fst (Syntax.strip_applications r) with
           | Constant (symbol, _)
             when not (Syntax.is_logical_symbol symbol) && not (type_equal (type_of term) prop_type)
                  && not (type_equal (type_of x) prop_type)
                  && not (Algebra_terms.Alpha.mem met term) ->
               (match laws (fst (Syntax.destruct_constant (fst (Syntax.strip_applications r)))) with
                | [] -> ()
                | found -> Algebra_terms.Alpha.add met term (); tests := (term, found) :: !tests)
           | Variable _ | Constant _ | Application _ | Abstraction _ -> ());
          walk r; walk x; walk y
      | Application (f, x, _) -> walk f; walk x
      | Variable _ | Constant _ | Abstraction _ -> ()
    end in
  List.iter walk terms;
  restated ~control environment
    (List.concat_map (fun (t, found) -> List.filter_map (instance t) found) (List.rev !tests))

(* The type instances asserted of one universal premise, at most, and the
   ground applications that each defines when it defines a head
   ([Smt_terms.quote_fact]). *)
let instance_limit = 8

(* The partial instantiations kept while the constants of one universal
   premise are matched. *)
let partial_limit = 64

(* A type instantiation with each variable once, ordered by variable, so
   that equal instantiations are equal lists. *)
let normal instantiation =
  List.sort_uniq (fun (ty, (v : type_variable)) (other, (w : type_variable)) ->
      match type_compare (v :> simple_type) (w :> simple_type) with
      | 0 -> type_compare ty other
      | order -> order) instantiation

let distinct instantiations =
  let same = List.equal (fun (ty, (v : type_variable)) (other, (w : type_variable)) ->
      type_equal ty other && type_equal (v :> simple_type) (w :> simple_type)) in
  List.rev (List.fold_left (fun kept instantiation ->
      if List.exists (same instantiation) kept then kept else instantiation :: kept) [] instantiations)

let first n items = List.filteri (fun k _ -> k < n) items

(* The type instances of a universal theorem at which the ground
   assertions use its constants, as [used] records them. A type variable is
   the theorem's to instantiate unless its hypotheses, its context or the
   free variables of its conclusion use it, as [Proof_facts] judges them:
   instantiating one there would change what the theorem depends on or
   which variable it speaks of. Each constant of the conclusion at a type
   with such a variable is matched against each type at which the ground
   assertions use that constant, and the consistent matches that fix every
   such variable are the instances, at most [instance_limit]. Instantiating
   the types joins the support of the replacements into the grade, and the
   replacements are parts of the ground assertions' own types. *)
let instances ~control used theorem =
  let statement = conclusion theorem in
  let rigid = List.sort_uniq type_compare (List.concat_map term_type_variables
      (hypotheses theorem @ context theorem @ free_variables statement)) in
  let generic = List.filter (fun ty -> not (Syntax.type_member ty rigid)) (term_type_variables statement) in
  if generic = [] then Ok [theorem]
  else
    let patterns = ref [] in
    each_subterm ~control (function
        | Constant (symbol, ty) when not (Syntax.is_logical_symbol symbol)
                                    && List.exists (fun v -> Syntax.type_member v generic) (type_variables ty)
                                    && not (List.exists (fun (known, at) -> symbol_equal known symbol
                                                                          && type_equal at ty) !patterns) ->
            patterns := (symbol, ty) :: !patterns
        | Variable _ | Constant _ | Application _ | Abstraction _ -> ()) [statement];
    let extend partials (symbol, ty) =
      let targets = Option.value ~default:[] (Symbols.find_opt symbol used) in
      let matched = List.concat_map (fun partial -> List.filter_map (fun target ->
          Search_control.step control;
          Option.map normal (Syntax.type_match_opt ty target partial)) targets) partials in
      first partial_limit (distinct (matched @ partials)) in
    (* Each rigid variable is bound to itself, so that no match moves it. *)
    let rigidly = List.map (fun ty -> ty, to_type_variable ty) rigid in
    let fixes instantiation = List.for_all (fun v ->
        List.exists (fun (_, (w : type_variable)) -> type_equal v (w :> simple_type)) instantiation) generic in
    let found = List.fold_left extend [normal rigidly] (List.rev !patterns)
                |> List.filter fixes
                |> List.map (List.filter (fun (ty, (v : type_variable)) ->
                    not (type_equal ty (v :> simple_type))))
                |> distinct |> first instance_limit in
    match List.filter_map (fun instantiation ->
        match instantiate_type_variables instantiation theorem with
        | instance -> Some instance
        | exception Refusal.Refused _ -> None) found with
    | [] -> Error "no ground term fixes a type variable"
    | instances -> Ok instances

(* Whether a universal theorem binds a variable of a class's dictionary
   type: a law of the class, which holds at an instance's types only at the
   instance's dictionaries. *)
let binds_dictionary (environment : Algebra_laws.environment) theorem =
  let binders, _ = Syntax.strip_forall (conclusion theorem) in
  List.exists (fun binder -> environment.is_class (type_of binder)) binders

(* The type instances of a law of a class, as [instances] finds them, each
   at the dictionaries that class inference finds at its types among the
   goal's variables, as the elaborator would write them there, with the
   routes of coercions the goal's terms take
   ({!Algebra_laws.at_dictionaries}). An instance at which a dictionary
   does not resolve is not had, for the law need not hold there; the law is
   left out when none is had. *)
let class_instances ~control ~(goal : Tactics.goal) (environment : Algebra_laws.environment) used theorem =
  let scope = List.filter_map (function
      | Variable { var_name = name; var_ty = ty; _ } -> Some (name, ty)
      | Constant _ | Application _ | Abstraction _ -> None) goal.ctx in
  let settle instance =
    Search_control.step control;
    match Algebra_laws.at_dictionaries ~resolve:environment.resolve ~is_class:environment.is_class
            ~dictionaries:environment.dictionaries ~scope instance with
    | settled -> settled
    | exception Refusal.Refused _ -> None in
  match instances ~control used (Algebra_laws.dictionaries_first environment.is_class theorem) with
  | Error reason -> Error reason
  | Ok instances ->
      match List.filter_map settle instances with
      | [] -> Error "its classes have no instance at the types the assertions use"
      | settled -> Ok settled

(* The registered interface of a handler that a type's carrier matches. *)
let interface ~control interfaces handler ty =
  if Reflection_registry.reserved_bytes interfaces = 0 then None
  else Reflection_registry.select ~control interfaces ~handler ty

(* The arrays descriptors of the types that an arrays interface matches,
   instantiated at each type. A type is an array only where every dictionary
   its bound update leaves to a store resolves, as the elaborator would insert
   it ([resolve]): a function whose index type has no decidable equality, such
   as an observer of whole arrays, stays an uninterpreted function. *)
let arrays ~control ~signature ?resolve interfaces types =
  Types.fold (fun ty descriptors ->
      match interface ~control interfaces "arrays" ty with
      | Some (entry, instantiation) ->
          let descriptor = Array_solver.create ~instantiation ~control ~signature entry in
          let resolved dictionary = match resolve with
            | Some resolve -> Option.is_some (resolve dictionary)
            | None -> false in
          if List.for_all resolved (Array_solver.dictionaries descriptor) then descriptor :: descriptors
          else descriptors
      | None -> descriptors) types []

(* The machine words of the types that a bit-vector theory interface
   matches, at the goal's computation, which gives their dictionaries and
   widths; none without it, and none of a type whose width is no numeral. *)
let words ~control ~(goal : Tactics.goal) ?computation interfaces types =
  match computation with
  | None -> []
  | Some computation ->
      Types.fold (fun ty descriptors ->
          match interface ~control interfaces "bitvector_theory" ty with
          | Some (entry, instantiation) ->
              Option.to_list (Machine_words.create ~control ~computation ~context:goal.ctx ~bound:goal.bound
                                ~instantiation entry)
              @ descriptors
          | None -> descriptors) types []

let machine_words ~control ~goal ?computation ?(interfaces = Reflection_registry.empty) terms =
  let types = ref Types.empty in
  each_subterm ~control (fun term -> types := Types.add (type_of term) !types) terms;
  words ~control ~goal ?computation interfaces !types

(* The universal premises left out, by reason, in order of first sight. *)
let left_out left =
  String.concat "; " (List.map (fun (reason, n) ->
      Printf.sprintf "%d universal premise%s left out: %s" n (if n = 1 then " was" else "s were") reason) left)

(* Run a stage of replay in its trace span: a refusal by the checker or by
   a replayer is a defect, since every leaf has a replayer by then, and a
   certificate beyond replay's allowances, such as the size of its numbers,
   or an arithmetic lemma whose carrier lacks a law, visible to the goal,
   that reading its atoms needs, is refused. The request's own budgets and
   cancellation end the method. The clausal reconstruction reports a
   replayer's refusal as {!Refusal.Refused}, and the kernel refusing a proof its
   search found as {!Internal_error.Violated} ([Search.reconstruct]); both
   are the same defect here, as a mistake raising [Invalid_argument] is. *)
let replaying span stage =
  match Proof_trace.span Proof_trace.Engine span stage with
  | result -> result
  | exception (Refusal.Refused {reason; _} | Invalid_argument reason | Internal_error.Violated reason) -> defect reason
  | exception Certificate_replay.Lacking_laws reason -> refused reason
  | exception Linear_weights.Beyond_allowance reason ->
      refused ("the refutation exceeds the allowances of its replay: " ^ reason)

(* The terms that quotation reads as uninterpreted though an operation of
   an arithmetic carrier heads them, outside every binder, of which no
   asserted law [derived] speaks: a model may give such a term a value that
   its operation never takes. Each comes with why a fraction or an inverse
   of numerals is not read as its rational, where it is one, and why a
   negation or a subtraction is not read as the carrier's, where it is one. *)
let rec mentions term = function
  | u when alpha_equal term u -> true
  | Application (f, x, _) -> mentions term f || mentions term x
  | Abstraction (_, body, _) -> mentions term body
  | Variable _ | Constant _ -> false

let uninterpreted quotation read derived =
  List.filter_map (fun k ->
      match[@warning "-4"] (Smt_terms.node quotation k).SMT.Terms.Table.operator with
      | SMT.Terms.Operator.Function _ when not (Smt_terms.under_binder quotation k) ->
          let term = Smt_terms.term quotation k in
          (match fst (Syntax.strip_applications term), read (type_of term) with
           | (Constant _ as head), Some (c : Linear_arithmetic.ordered_carrier)
             when String.starts_with ~prefix:Algebra_laws.operations (fst (Syntax.destruct_constant head))
                  && not (List.exists (fun law -> mentions term (conclusion law)) derived) ->
               let name = fst (Syntax.destruct_constant head) in
               let fraction = Option.is_some (Algebra_terms.app2o c.fraction term)
                              || Option.is_some (Algebra_terms.app1o c.invert term) in
               let difference = List.mem name (List.map (( ^ ) Algebra_laws.operations) ["negate"; "subtract"]) in
               Some (term, if fraction then c.fractions else if difference then c.negations else None)
           | _ -> None)
      | _ -> None) (List.init (Smt_terms.size quotation) Fun.id)

(* At most three terms, shown, and how many more. *)
let shown_terms show terms =
  let rec first n = function
    | [] -> []
    | _ when n = 0 -> []
    | t :: rest -> show t :: first (n - 1) rest in
  let named = String.concat ", " (first 3 terms) in
  match List.length terms with
  | n when n > 3 -> Printf.sprintf "%s and %d more" named (n - 3)
  | _ -> named

(* A theorem with each closed natural written by its constructors, as
   [Zero] or [Suc 2], and each closed cast of a numeral between carriers, as
   the integer [of_nat 6], computed to its numeral, together with the
   largest closed comparison or operation around it: quotation reads only
   numerals as numbers, so that [(6 : ℕ) = Zero] would otherwise be an
   atom and [of_nat 6] an uninterpreted term. *)
let closed_numerals ~control numerals theorem =
  let successor = fst (Syntax.strip_applications (Syntax.make_successor Syntax.zero_term)) in
  let rec constructed term =
    alpha_equal term Syntax.zero_term || match term with
    | Application (f, x, _) -> alpha_equal f successor || constructed f || constructed x
    | Variable _ | Constant _ | Abstraction _ -> false in
  (* A cast's operand is itself a number of a carrier, unlike the binary
     digits that a numeral's own head is applied to. *)
  let cast term = match term with
    | Application (Constant _, x, _) ->
        not (type_equal (type_of x) (type_of term))
        && (Evaluation.numeral_literal numerals x || Evaluation.numeral_operation numerals x)
    | Application _ | Variable _ | Constant _ | Abstraction _ -> false in
  (* The evaluator writes the value one as the numeral of one, which
     quotation reads only as the carrier's own one. *)
  let one = Conversion.try_conversion (Conversion.once_depth_conversion ~control (fun term ->
      match Evaluation.numeral_one numerals term with
      | Some equation -> equation
      | None -> Refusal.refuse "another term")) in
  let evaluated term =
    if free_variables term <> [] || Evaluation.numeral_literal numerals term
       || not (Evaluation.numeral_operation numerals term) || not (constructed term || cast term)
    then Refusal.refuse "another term"
    else match Evaluation.numeral_value numerals term with
      | Some equation -> transitivity equation (one (Syntax.right_side (conclusion equation)))
      | None -> Refusal.refuse "no value" in
  let equation = Conversion.try_conversion (Conversion.once_depth_conversion ~control evaluated)
      (conclusion theorem) in
  let left, right = Syntax.destruct_equation (conclusion equation) in
  if alpha_equal left right then theorem else equality_modus_ponens equation theorem

(* The refutation the search proposes of the assertions, prepared for
   replay. The universal premises are asserted as quantified facts, each
   type instance on its own, a law of a class at the instance's
   dictionaries, quoted before the ground assertions so that a ground
   occurrence of a fact's proposition shares its atom; one that cannot be
   is left out, and named when the search proposes no refutation. A leaf
   without a replayer is refused before any kernel work. The arrays that an
   extensionality lemma of the refutation equates are proved equal by
   [extensional] under the theorems where it can, and those equations
   asserted with the theorems for a second search, so that no lemma need
   choose a witness. The second search runs without
   [extensional], so there is exactly one: an extensionality lemma it
   still proposes goes to the gate below. *)
let rec refute ?extensional ~control ~signature ~(goal : Tactics.goal) ?arithmetic ?computation ~interfaces
    ?datatypes ?vocabulary ~search theorems =
  let given = theorems in
  (* A law of a class instantiated at a carrier reaches the carrier's
     operations through the class's superclass coercions, as ℚ's order
     through its linear order, where the goal writes the instance's own.
     Each assertion is restated with its dictionaries as the elaborator
     writes an instance's, so that the two meet at one atom. *)
  let theorems = match arithmetic with
    | None -> theorems
    | Some environment -> restated ~control environment theorems in
  let theorems = match Option.bind arithmetic (fun environment -> Evaluation.numerals environment goal) with
    | None -> theorems
    | Some numerals -> List.map (closed_numerals ~control numerals) theorems in
  (* The instances of the laws that specify an operation by the cases of the
     order at its applications among the assertions, as [(0 ≤ t ⇒ |t| = t) ∧
     (t ≤ 0 ⇒ |t| = -t)] at [|t|], are checked theorems asserted with them. *)
  let specified = Option.fold ~none:[] arithmetic ~some:(fun environment ->
      (* Machine words are no ordered carrier, but their order is a linear
         order, as a specification such as [min]'s needs. Each instance is
         restated with the assertions' dictionaries. *)
      let admits ty = Option.is_some (interface ~control interfaces "bitvector_theory" ty) in
      restated ~control environment
        (Linear_arithmetic.specification_instances ~admits environment ~context:goal.ctx ~bound:goal.bound
           (List.map conclusion theorems))) in
  let tested = Option.fold ~none:[] arithmetic ~some:(fun environment ->
      decided_tests ~control environment ~bound:goal.bound (List.map conclusion (theorems @ specified))) in
  let premises = premises (theorems @ specified @ tested) in
  let ground = List.filter_map (function Ground theorem -> Some theorem | Universal _ -> None) premises in
  let used = constants ~control (List.map conclusion ground) in
  let left = ref [] in
  let leave reason =
    left := if List.mem_assoc reason !left
      then List.map (fun (known, n) -> known, if String.equal known reason then n + 1 else n) !left
      else !left @ [reason, 1] in
  let asserted = ref (List.fold_left (fun asserted theorem -> Term_map.add (conclusion theorem) () asserted)
                        Term_map.empty ground) in
  let fresh instance =
    let statement = conclusion instance in
    not (Term_map.mem statement !asserted) && (asserted := Term_map.add statement () !asserted; true) in
  (* An instance of a law of a class that binds only dictionaries is ground. *)
  let admitted = List.concat_map (function
      | Ground theorem -> [Ground theorem]
      | Universal theorem ->
          let instances = match arithmetic with
            | Some environment when binds_dictionary environment theorem ->
                class_instances ~control ~goal environment used theorem
            | Some _ | None -> instances ~control used theorem in
          match instances with
          | Ok instances ->
              let universal, ground = List.partition (fun instance -> Syntax.is_forall (conclusion instance))
                  (List.filter fresh instances) in
              Universal universal :: List.map (fun instance -> Ground instance) ground
          | Error reason -> leave reason; []) premises in
  let ground = List.filter_map (function Ground theorem -> Some theorem | Universal _ -> None) admitted in
  let facts = List.concat_map (function Universal instances -> instances | Ground _ -> []) admitted in
  (* Each type with comparisons that arithmetic cannot read, and why: its
     comparisons are then atoms, and a refusal names what it lacks. *)
  let unread = ref [] in
  let read = ref [] in
  let carrier = Option.map (fun environment ty ->
      match List.find_opt (fun (known, _) -> type_equal known ty) !read with
      | Some (_, found) -> found
      | None ->
          let found = match Linear_arithmetic.ordered_carrier environment ~context:goal.ctx ~bound:goal.bound ty with
            | Ok carrier -> Some carrier
            | Error why ->
                Option.iter (fun why -> if not (List.mem why !unread) then unread := !unread @ [why]) why;
                None in
          read := (ty, found) :: !read;
          found)
      arithmetic in
  let laws = Option.map (fun environment -> environment, replay_limits) arithmetic in
  let types = types ~control (ground @ facts) in
  let words = match words ~control ~goal ?computation interfaces types with
    | words -> words
    | exception Refusal.Refused {reason; _} -> refused reason in
  (* Machine words that only the interface of sat's word route registers
     would be uninterpreted: the engine would only find a model of their
     abstraction, at the cost of a search. *)
  if Types.exists (fun ty -> Option.is_some (interface ~control interfaces "bitvector" ty)
                             && not (List.exists (fun words -> type_equal (Machine_words.carrier words) ty) words))
      types then
    refused "the engine route reads machine words of a numeral width through the interface of \
             Logic.SMT.BitVector.Theory.Reflection";
  let resolve =
    let scope = List.map Syntax.destruct_variable goal.ctx in
    match arithmetic, computation with
    | Some (environment : Algebra_laws.environment), _ -> Some (environment.resolve ~scope)
    | None, Some (computation : Computation.environment) -> Some (computation.algebra.resolve ~scope)
    | None, None -> None in
  let arrays = arrays ~control ~signature ?resolve interfaces types in
  (* The words of a strings interface's carrier, through the first type
     of the assertions' terms that one matches. *)
  let strings = Types.fold (fun ty found -> match found with
      | Some _ -> found
      | None -> Option.map (fun (entry, _) -> Reflective_strings.create ~control signature entry)
                  (interface ~control interfaces "string" ty)) types None in
  (* A function's own equations are read wherever the function occurs, as
     computation reads them, whether or not the imports make them visible. *)
  let equations = Option.map (fun (computation : Computation.environment) name ->
      computation.definitions (name ^ ".simps")) computation in
  let quotation = Smt_terms.create ~control ~signature ?carrier ~arrays ?datatypes ?strings ~words
      ~propositions:(List.map conclusion (ground @ facts)) ?equations () in
  let avoid = goal.ctx @ free_variables_of_list
                (List.concat_map (fun theorem -> conclusion theorem :: hypotheses theorem) (ground @ facts)) in
  (* A matrix that quotation cannot read is so at every type instance. *)
  let rec quote_facts quoted = function
    | [] -> List.rev quoted
    | instance :: rest ->
        match Smt_terms.quote_fact quotation ~avoid ~instances:instance_limit (conclusion instance) with
        | Ok atom -> quote_facts ((atom, instance) :: quoted) rest
        | Error reason -> leave reason; [] in
  let quoted = List.map (function
      | Ground theorem -> Ground theorem
      | Universal instances -> Universal (quote_facts [] instances)) admitted in
  let positioned = List.concat_map (function
      | Ground theorem -> [Smt_terms.quote quotation (conclusion theorem), theorem]
      | Universal atoms -> atoms) quoted in
  (* Each theorem given, quoted, unless its atom is asserted already, after
     those asserted: each position is looked up once among the asserted. *)
  let asserted = Hashtbl.create 64 in
  List.iter (fun (k, _) -> Hashtbl.replace asserted k ()) positioned;
  let assert_new positioned theorems =
    positioned @ List.rev (List.fold_left (fun added theorem ->
        let k = Smt_terms.quote quotation (conclusion theorem) in
        if Hashtbl.mem asserted k then added else (Hashtbl.add asserted k (); (k, theorem) :: added)) [] theorems) in
  (* Quotation reads a reversal of words as an uninterpreted term, so the
     strings interface's reversal laws at each one, those that the goal's
     bound admits, are asserted with the ground assertions. *)
  let positioned = assert_new positioned (Option.fold ~none:[] strings ~some:(fun strings ->
      List.filter (fun law -> World.leq (Tactics.support law) goal.bound)
        (Reflective_strings.reversal_instances strings (List.map conclusion ground)))) in
  (* A condition [p] that a truth value decides as [drop p], whose test
     quotation reads as an atom of its own, is related to [p] by the
     instance [lift (drop p) ⇔ p] of the law of [drop] that the SMT-LIB
     vocabulary registers, where the goal's bound admits its grade. *)
  let positioned = assert_new positioned (Option.fold ~none:[] vocabulary ~some:(fun vocabulary ->
      dropped ~control vocabulary ~bound:goal.bound (List.map conclusion ground))) in
  (* The engine reads a natural carrier as the integers, so each term of
     one that is not a numeral, and not under a fact's binder, is asserted
     nonnegative, by the carrier's law, unless that is asserted already or
     the engine's linear arithmetic derives it from its parts', as it does
     for a sum and for a product with a numeral factor; and each truncated
     difference [x - y] of one, which it reads as an uninterpreted term, is
     asserted to be [0] when [x ≤ y] and to restore [x] when [y] is added
     otherwise. It reads a quotient [n / d] or an inverse [d⁻¹] of a field
     as an uninterpreted term too, which is asserted to give [n] when
     multiplied by a nonzero [d], and [0] at [d = 0]. A product with a
     negated factor is an uninterpreted term unrelated to the product of the
     factors without it, so each is asserted to be the negation of that
     product. *)
  let derived = match arithmetic, carrier with
    | Some environment, Some read_once ->
        let numeral argument = match Graded_rational.natural_index argument with
          | Some k -> (match[@warning "-4"] (Smt_terms.node quotation k).operator with
              | SMT.Terms.Operator.Numeral _ -> true
              | _ -> false)
          | None -> false in
        let derivable k = match[@warning "-4"] Smt_terms.node quotation k with
          | {SMT.Terms.Table.operator = SMT.Terms.Operator.Add; _} -> true
          | {SMT.Terms.Table.operator = SMT.Terms.Operator.Multiply; arguments = [x; y]; _} ->
              numeral x || numeral y
          | _ -> false in
        let terms = List.filter_map (fun k ->
            if Smt_terms.under_binder quotation k then None
            else
              let term = Smt_terms.term quotation k in
              match[@warning "-4"] (Smt_terms.node quotation k).operator with
              | SMT.Terms.Operator.Numeral _ -> None
              | _ -> Option.map (fun c -> c, k, term) (read_once (type_of term)))
            (List.init (Smt_terms.size quotation) Fun.id) in
        let at kind = List.filter_map (fun ((c : Linear_arithmetic.ordered_carrier), k, term) ->
            if kind c k then Some term else None) terms in
        let negated argument = match Graded_rational.natural_index argument with
          | Some k -> (match[@warning "-4"] (Smt_terms.node quotation k).operator with
              | SMT.Terms.Operator.Negate -> true
              | _ -> false)
          | None -> false in
        let signed (c : Linear_arithmetic.ordered_carrier) k = Option.is_some c.negate
          && match[@warning "-4"] Smt_terms.node quotation k with
          | {SMT.Terms.Table.operator = SMT.Terms.Operator.Multiply; arguments = [x; y]; _} ->
              negated x || negated y
          | _ -> false in
        let naturals = at (fun c _ -> c.natural)
        and fields = at (fun c _ -> Option.is_some c.invert)
        and underived = at (fun c k -> c.natural && not (derivable k))
        and signed = at signed in
        let context = goal.ctx and bound = goal.bound in
        Linear_arithmetic.nonnegative environment ~context ~bound underived
        @ Linear_arithmetic.truncated_differences environment ~context ~bound naturals
        @ Linear_arithmetic.quotient_laws environment ~context ~bound fields
        @ Linear_arithmetic.negated_products environment ~context ~bound signed
    | _ -> [] in
  let positioned = assert_new positioned derived in
  match search.propose (Smt_terms.problem quotation (List.map fst positioned)) with
  | Error unrefuted ->
      (* Read as the reals for want of its discreteness law, a carrier
         without inverses gains models among values it does not have, which
         a search may pursue without end. *)
      let real = match Smt_terms.reals quotation with
        | Some {Linear_arithmetic.invert = None; indiscrete = Some why; _} -> ["read as the reals: " ^ why]
        | Some _ | None -> [] in
      let opaque, why = match arithmetic, carrier with
        | Some environment, Some read -> uninterpreted quotation read derived, environment.show
        | _ -> [], fun _ -> "" in
      let reason = match unrefuted with
        | Undecided reason -> reason
        | Satisfied when List.is_empty opaque && List.is_empty !unread -> "the engine found a model of the assertions"
        | Satisfied when List.is_empty opaque ->
            "the engine found a model only of the assertions with their comparisons as atoms, which is no \
             countermodel"
        | Satisfied ->
            Printf.sprintf "the engine found a model only of the assertions with %s uninterpreted, which is no \
                            countermodel" (shown_terms why (List.map fst opaque)) in
      let readings = List.sort_uniq String.compare (List.filter_map snd opaque) in
      let notes = (if !left = [] then [] else [left_out !left]) @ !unread @ readings @ real in
      refused (if notes = [] then reason else Printf.sprintf "%s (%s)" reason (String.concat "; " notes))
  | Ok certificate ->
      let equal = match extensional with
        | None -> []
        | Some extensional ->
            List.filter_map (extensional given) (Certificate_replay.extensional_pairs quotation certificate) in
      if not (List.is_empty equal) then
        (* No [extensional]: the one second search. *)
        refute ~control ~signature ~goal ?arithmetic ?computation ~interfaces ?datatypes ?vocabulary ~search
          (given @ equal)
      else begin
        (* A malformed certificate is the engine's defect; every other
           refusal is a gap in the route's coverage or in the goal's
           context. *)
        Option.iter (fun (refusal : Certificate_replay.refusal) -> match refusal with
            | Malformed _ -> defect (Certificate_replay.reason refusal)
            | Gap _ | Interface _ | Grade _ | Laws _ | Context _ -> refused (Certificate_replay.reason refusal))
          (Certificate_replay.unsupported ?arithmetic:laws ~bound:goal.bound ?computation
             ~asserted:(List.map fst positioned) quotation certificate);
        replaying "smt engine check" (fun () ->
            Certificate_replay.prepare ~control ~signature ~context:goal.ctx ~bound:goal.bound
              ?arithmetic:laws ?computation quotation ~assertions:positioned certificate)
      end

(* Falsity from the assertions of a prepared refutation. *)
let falsity session =
  replaying "smt engine replay" (fun () -> Certificate_replay.refutation session)

(* [⊢ g ∨ ¬g] for a proposition built by negation, conjunction,
   disjunction, implication and bi-implication from truth, falsity and
   atoms that [atom] decides: each connective's cases are those of its
   parts, by ∨-elimination, at grade I. *)
let rec decision ~atom g =
  let assume = Conversion.assumption in
  let left proof = Logic.left_disjunction proof (Syntax.make_negation g) in
  let right proof = Logic.right_disjunction g proof in
  (* [⊢ ¬p] from [p ⊢ ⊥], and [⊥] from [⊢ ¬p] and [⊢ p]. *)
  let refute p proof = Logic.not_intro (Logic.discharge p proof) in
  let absurd denial proof = Logic.modus_ponens (Logic.not_elim denial) proof in
  let decide = decision ~atom in
  let both a b decided = Option.bind (decide a) (fun da -> Option.map (decided da) (decide b)) in
  if alpha_equal g Syntax.truth_term then Some (left Logic.truth)
  else if alpha_equal g Syntax.falsity_term then Some (right (refute g (assume g)))
  else if Syntax.is_negation g then
    let a = Syntax.destruct_negation g in
    Option.map (fun da ->
        Logic.disj_cases da (right (refute g (absurd (assume g) (assume a)))) (left (assume g))) (decide a)
  else if Syntax.is_conjunction g then
    let a, b = Syntax.destruct_conjunction g in
    both a b (fun da db ->
        let denied part conjunct = right (refute g (absurd (assume (Syntax.make_negation part)) (conjunct (assume g)))) in
        Logic.disj_cases da
          (Logic.disj_cases db (left (Logic.conj (assume a) (assume b))) (denied b Logic.right_conjunct))
          (denied a Logic.left_conjunct))
  else if Syntax.is_disjunction g then
    let a, b = Syntax.destruct_disjunction g in
    both a b (fun da db ->
        let neither = Logic.disj_cases (assume g)
            (absurd (assume (Syntax.make_negation a)) (assume a))
            (absurd (assume (Syntax.make_negation b)) (assume b)) in
        Logic.disj_cases da (left (Logic.left_disjunction (assume a) b))
          (Logic.disj_cases db (left (Logic.right_disjunction a (assume b))) (right (refute g neither))))
  else if Syntax.is_implication g then
    let a, b = Syntax.destruct_implication g in
    both a b (fun da db ->
        let vacuous = Logic.discharge a (Logic.contradiction b (absurd (assume (Syntax.make_negation a)) (assume a))) in
        let broken = absurd (assume (Syntax.make_negation b)) (Logic.modus_ponens (assume g) (assume a)) in
        Logic.disj_cases da
          (Logic.disj_cases db (left (Logic.discharge a (assume b))) (right (refute g broken)))
          (left vacuous))
  else if Syntax.is_equation g && type_equal (type_of (fst (Syntax.destruct_equation g))) prop_type then
    (* A bi-implication holds where its sides agree and fails where one
       side holds without the other. *)
    let a, b = Syntax.destruct_equation g in
    let neither = Logic.prove_iff a b
        (fun held -> Logic.contradiction b (absurd (assume (Syntax.make_negation a)) held))
        (fun held -> Logic.contradiction a (absurd (assume (Syntax.make_negation b)) held)) in
    let only kept lost along = right (refute g (absurd (assume (Syntax.make_negation lost)) (along (assume kept)))) in
    both a b (fun da db ->
        Logic.disj_cases da
          (Logic.disj_cases db (left (Logic.prove_iff a b (fun _ -> assume b) (fun _ -> assume a)))
             (only a b (equality_modus_ponens (assume g))))
          (Logic.disj_cases db (only b a (equality_modus_ponens (Conversion.sym (assume g)))) (left neither)))
  else atom g

(* The most constructors of an enumeration whose equations are decided by
   cases: two values that are not constructors take a case for each pair of
   constructors, [n²] for [n] of them, so sixteen bounds a decision at 256
   cases. *)
let maximum_enumeration = 16

(* [⊢ a = b ∨ ¬(a = b)] for an equation of an enumeration, a registered
   datatype whose constructors take no argument, at grade I: by its cases at
   each side that is not a constructor, [x = c₁ ∨ … ∨ x = cₙ], the two
   sides equal where they are the same constructor and otherwise apart by
   the distinctness of the two, which the enumeration's index proves for
   that pair alone ({!Constructor_distinctness.differ}). [Error] names the
   cap for an enumeration of more than [maximum_enumeration] constructors;
   any other type has no decision here. *)
let enumeration_decision datatypes g =
  let a, b = Syntax.destruct_equation g in
  match Datatype_registry.declared_at datatypes (type_of a) with
  | None -> Ok None
  | Some datatype ->
      match datatype.shape with
      | General _ | Indexed _ -> Ok None
      | Enumeration { basis; _ } ->
          let count = List.length basis.constructors in
          if count > maximum_enumeration then
            Error (Printf.sprintf
                     "an enumeration of %d constructors exceeds the %d whose equations are decided by cases"
                     count maximum_enumeration)
          else
            let constructed = Constructor_distinctness.constructed basis in
            let position x = Option.map fst (constructed x) in
            let differ = Constructor_distinctness.differ basis in
            (* The theorem that [branch] proves from [⊢ x = cᵢ] for each
               constructor [cᵢ], by its position [i], that [x] may be: by
               reflexivity when [x] is [cᵢ], and otherwise under each disjunct
               of the cases at [x], by ∨-elimination. *)
            let by_cases x branch =
              match position x with
              | Some i -> branch i (Conversion.reflexive x)
              | None ->
                  let cases = Logic.specialise_matching x datatype.cases in
                  let case p =
                    let side, c = Syntax.destruct_equation p in
                    match position c with
                    | Some i when alpha_equal side x -> branch i (Conversion.assumption p)
                    | _ -> Internal_error.violated "an enumeration's case is not an equation of the value and a constructor" in
                  let rec split disjunction =
                    if Syntax.is_disjunction disjunction then
                      let p, rest = Syntax.destruct_disjunction disjunction in
                      Logic.disj_cases (Conversion.assumption disjunction) (case p) (split rest)
                    else case disjunction in
                  Logic.modus_ponens (Logic.discharge (conclusion cases) (split (conclusion cases))) cases in
            let denial = Syntax.make_negation g in
            match by_cases a (fun i at_a -> by_cases b (fun j at_b ->
                if i = j then Logic.left_disjunction (transitivity at_a (Conversion.sym at_b)) denial
                else
                  let joined = transitivity (Conversion.sym at_a) (transitivity (Conversion.assumption g) at_b) in
                  Logic.right_disjunction g
                    (Logic.not_intro (Logic.discharge g (equality_modus_ponens (differ i j) joined))))) with
            | decided -> Ok (Some decided)
            | exception Refusal.Refused _ -> Ok None

(* [⊢ g ∨ ¬g] by the law [role] of the interface entry that a selection
   gives, if it binds one: the fact at the selection's type instantiation,
   specialised where its conclusion matches [g ∨ ¬g], and at a binder that
   its conclusion leaves open, such as a dimension dictionary, to the
   instance of the binder's type that the goal's [computation] resolves
   under the goal's context. *)
let law_decision ~control ~signature ~(goal : Tactics.goal) ?computation
    ((entry : Reflection_registry.entry), instantiation) role g =
  Reflection_registry.validate ~control signature entry;
  Option.bind (List.assoc_opt role entry.facts) (fun law ->
      let expected = Syntax.make_disjunction (g, Syntax.make_negation g) in
      let binders, opened =
        Logic.specialise_all_variables [expected] (instantiate_type_variables instantiation law) in
      match Matching.first_order [] (conclusion opened) expected with
      | exception Matching.Match_miss _ -> None
      | terms, types ->
          let scope = List.map Syntax.destruct_variable goal.ctx in
          let resolve binder =
            Option.bind computation (fun (computation : Computation.environment) ->
                Option.map (fun instance -> instance, to_variable binder)
                  (computation.algebra.resolve ~scope (type_of binder))) in
          let matched = free_variables (conclusion opened) in
          let left_open =
            List.filter (fun binder -> not (List.exists (alpha_equal binder) matched)) binders in
          let resolved = List.filter_map resolve left_open in
          if List.compare_lengths resolved left_open <> 0 then None
          else
            let cases = Conversion.instantiate_substitution (terms @ resolved, types) opened in
            if alpha_equal (conclusion cases) expected then Some cases else None)

(* [⊢ a = b ∨ ¬(a = b)] for an equation of words of a type that a strings
   interface, or failing one a bit-vector theory interface, matches, by the
   decision of their equations that it binds, [equal_decided]
   ([law_decision]). Failing an interface, an equation of an enumeration is
   decided by its cases ([enumeration_decision]); one beyond its cap gives
   [note] the reason. *)
let equation_decision ~control ~signature ~(goal : Tactics.goal) ?computation ?datatypes ~note interfaces
    g =
  if not (Syntax.is_equation g) then None
  else
    let a, _ = Syntax.destruct_equation g in
    let select handler = interface ~control interfaces handler (type_of a) in
    let selected = match select "string" with Some found -> Some found | None -> select "bitvector_theory" in
    let enumeration () = Option.bind datatypes (fun datatypes ->
        match enumeration_decision datatypes g with
        | Ok decided -> decided
        | Error reason -> note reason; None) in
    match selected with
    | None -> enumeration ()
    | Some selection ->
        law_decision ~control ~signature ~goal ?computation selection "equal_decided" g

(* [⊢ w ∈ L ∨ ¬(w ∈ L)] for a membership of a word [w] of a type that a
   strings interface matches, by the decision of its memberships that it
   binds, [member_decided] ([law_decision]): an atom of two arguments,
   the first a word, that the decision's conclusion matches. *)
let membership_decision ~control ~signature ~(goal : Tactics.goal) ?computation interfaces g =
  if Syntax.is_equation g then None
  else
    match Syntax.strip_applications g with
    | _, [word; _] ->
        Option.bind (interface ~control interfaces "string" (type_of word)) (fun selection ->
            law_decision ~control ~signature ~goal ?computation selection "member_decided" g)
    | _ -> None

(* The roles of a bit-vector theory interface's decisions of the
   comparisons of its words, by the unsigned and the signed orders. *)
let comparison_decisions =
  ["less_decided"; "less_equal_decided"; "signed_less_decided"; "signed_less_equal_decided"]

(* [⊢ p ∨ ¬p] for a comparison [p] of two words of a type that a bit-vector
   theory interface matches, by the decision of the comparison that it
   binds ([law_decision]): an atom whose last two arguments are words, that
   one decision's conclusion matches. *)
let comparison_decision ~control ~signature ~(goal : Tactics.goal) ?computation interfaces g =
  if Syntax.is_equation g then None
  else
    (* The compared words are the last two arguments, after any dictionary. *)
    match List.rev (snd (Syntax.strip_applications g)) with
    | _ :: word :: _ ->
        Option.bind (interface ~control interfaces "bitvector_theory" (type_of word)) (fun selection ->
            List.find_map (fun role -> law_decision ~control ~signature ~goal ?computation selection role g)
              comparison_decisions)
    | [] | [_] -> None

(* The route's decision of an atom [q], [⊢ q ∨ ¬q]: by the arithmetic laws,
   by the decision of the equations of a strings or bit-vector theory
   interface's words ([equation_decision]), by the decision of the
   memberships of a strings interface's words ([membership_decision]), by
   the decision of the comparisons of a bit-vector theory interface's words
   ([comparison_decision]), and
   for a wire of the session's bit-blasting telescope by the cases of its
   Boolean ([Word_replay.decide_wire]). [note] receives the reasons a
   decision was declined at a stated limit. *)
let decide_atom ~control ~signature ~interfaces ~(goal : Tactics.goal) ?arithmetic ?computation ?datatypes ~note
    session q =
  match Option.bind arithmetic (fun environment ->
      Linear_arithmetic.decide_atom environment ~context:goal.ctx ~bound:goal.bound q) with
  | Some cases -> Some cases
  | None ->
      match equation_decision ~control ~signature ~goal ?computation ?datatypes ~note interfaces q with
      | Some cases -> Some cases
      | None ->
          match membership_decision ~control ~signature ~goal ?computation interfaces q with
          | Some cases -> Some cases
          | None ->
              match comparison_decision ~control ~signature ~goal ?computation interfaces q with
              | Some cases -> Some cases
              | None ->
                  Option.bind (Certificate_replay.words session) (fun words ->
                      Word_replay.decide_wire words q)

(* [¬c ⊢ ¬w] for a conjunct [c] of the conjunction [w]: under [w], its
   projection to [c] meets [¬c]. *)
let denies_conjunction w c =
  let rec project theorem =
    if alpha_equal (conclusion theorem) c then Some theorem
    else if not (Syntax.is_conjunction (conclusion theorem)) then None
    else match project (Logic.left_conjunct theorem) with
      | Some _ as found -> found
      | None -> project (Logic.right_conjunct theorem) in
  match project (Conversion.assumption w) with
  | Some proof ->
      let denial = Conversion.assumption (Syntax.make_negation c) in
      Logic.not_intro (Logic.discharge w (Logic.modus_ponens (Logic.not_elim denial) proof))
  | None -> Internal_error.violated "a conjunct is not a part of its conjunction"

(* The proposition [g] from the refutation of its denial with the other
   premises, at the premises' grade wherever a law or the refutation's
   lemmas give one: by cases when the route decides [g], or each atom of
   it under its connectives ([decide_atom], [decision]), then by chaining
   forward from the other premises over the refutation's lemmas
   ([Certificate_replay.chain]), with the same decision of atoms, and
   otherwise by reductio, only where the bound admits C. Given [within], a
   conjunction [w] with the falsity of the session's refutation, which
   denied [w] in place of [g], [g] is a conjunct of [w]: its denial gives
   [¬w] ([denies_conjunction]), so that falsity, replayed once for every
   conjunct, refutes [¬g], and chaining leaves out [¬w]. *)
let conclude ~control ~signature ~interfaces ~(goal : Tactics.goal) ?arithmetic ?computation ?datatypes ?within g
    session =
  (* The reasons a decision was declined at a stated limit, in order. *)
  let notes = ref [] in
  let note reason = if not (List.mem reason !notes) then notes := !notes @ [reason] in
  let atom = decide_atom ~control ~signature ~interfaces ~goal ?arithmetic ?computation ?datatypes ~note session in
  (* Falsity under [¬g]. *)
  let refuted () = match within with
    | None -> falsity session
    | Some (w, shared) -> Conversion.cut_hypothesis (denies_conjunction w g) (Lazy.force shared) in
  let denial = Option.map (fun (w, _) -> Syntax.make_negation w) within in
  let decided = decision ~atom g in
  match decided with
  | Some cases -> Logic.disj_cases cases (Conversion.assumption g) (Logic.contradiction g (refuted ()))
  | None ->
      match
        replaying "smt engine chaining" (fun () ->
            Certificate_replay.chain ~decide:atom ?denial session g)
      with
      | Ok theorem -> theorem
      | Error _ when World.leq World.classical goal.bound -> Schemas.reductio g (refuted ())
      | Error stopped ->
          let declined = if List.is_empty !notes then "" else " (" ^ String.concat "; " !notes ^ ")" in
          refused ("the refutation of ¬G gives G only by reductio, at grade C, which the goal's grade does \
                    not admit: no law decides G" ^ declined ^ ", and chaining from the premises stopped where "
                   ^ stopped)

(* A guard of [g] in the refutation of [session], with the route's decision
   of it, [⊢ d ∨ ¬d]: the first atom [d], in proof order, of a lemma whose
   clause has the atom of [g], an equation either way round, that is not
   [g], nor a premise or the body of a negated one, whose free variables
   are the goal's, so that a search may assert it, and that [atom]
   decides. A read over a write, [¬(i = j) ∨ a(i := v) j = v], is guarded
   by its index equation [i = j]. *)
let guard ~atom ~(goal : Tactics.goal) ~premises session g =
  let same a b =
    alpha_equal a b || (Syntax.is_equation a && Syntax.is_equation b &&
                        let x, y = Syntax.destruct_equation a in alpha_equal (Syntax.make_equation (y, x)) b) in
  let stated = List.concat_map (fun premise ->
      let p = conclusion premise in if Syntax.is_negation p then [p; Syntax.destruct_negation p] else [p])
      premises in
  let known = goal.ctx @ free_variables_of_list (g :: List.concat_map (fun premise ->
      conclusion premise :: hypotheses premise) premises) in
  let candidate d =
    not (same d g) && not (List.exists (same d) stated)
    && List.for_all (fun v -> List.exists (alpha_equal v) known) (free_variables d) in
  List.find_map (fun atoms ->
      if List.exists (same g) atoms then
        List.find_map (fun d -> if candidate d then Option.map (fun cases -> d, cases) (atom d) else None) atoms
      else None) (Certificate_replay.lemma_atoms session)

(* [⊢ a = b] from [⊢ a x = b x], for a variable [x] free in neither [a]
   nor [b], by abstraction over [x] and eta: no argument is chosen, so the
   argument type may be empty. *)
let lift_pointwise x a b pointwise =
  transitivity (Conversion.sym (Schemas.eta a))
    (transitivity (abstraction_congruence x pointwise) (Schemas.eta b))

(* [⊢ a = b] from each premise, or conjunct of a premise, that states
   [∀x̄. a x̄ = b x̄] with its bound variables the last arguments of both
   sides, in order, free in neither [a] nor [b]: each variable is fixed
   fresh and the equation lifted over it ([lift_pointwise]), from the
   innermost out, at the premise's grade. *)
let pointwise_equations ~control premises =
  let rec lift theorem =
    Search_control.step control;
    let statement = conclusion theorem in
    if Syntax.is_equation statement then Some theorem
    else if not (Syntax.is_forall statement) then None
    else
      let bound, _ = Syntax.destruct_forall statement in
      let x = variant (context theorem @ free_variables statement
                       @ List.concat_map free_variables (hypotheses theorem)) bound in
      Option.bind (lift (Logic.specialise x theorem)) (fun pointwise ->
          match Syntax.destruct_equation (conclusion pointwise) with
          | Application (a, y, _), Application (b, z, _)
            when term_equal y x && term_equal z x
                 && not (List.exists (term_equal x) (free_variables a @ free_variables b)) ->
              Some (lift_pointwise x a b pointwise)
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None) in
  let rec collect theorem =
    Search_control.step control;
    let statement = conclusion theorem in
    if Syntax.is_conjunction statement then
      collect (Logic.left_conjunct theorem) @ collect (Logic.right_conjunct theorem)
    else if Syntax.is_forall statement then Option.to_list (lift theorem)
    else [] in
  List.concat_map collect premises

(* Whether a statement denies an equation of functions, as the denial of a
   goal equating two arrays does. *)
let denies_function_equation statement =
  Syntax.is_negation statement
  && (let body = Syntax.destruct_negation statement in
      Syntax.is_equation body
      && match Syntax.as_function_type (type_of (fst (Syntax.destruct_equation body))) with
      | Some _ -> true
      | None -> false)

(* A variable like [binder] that is free in none of the terms, nor in the
   statement, hypotheses or context of the theorem. *)
let fresh_like theorem terms binder =
  variant (context theorem @ free_variables (conclusion theorem)
           @ List.concat_map free_variables (hypotheses theorem @ terms)) binder

(* The body of a binding at [fresh] in place of its binder. *)
let opened_at fresh (binder, body) =
  if term_equal fresh binder then body else substitute [fresh, to_variable binder] body

(* A premise with a quantifier moved outwards where intuitionistic logic
   allows it, or nothing when there is none to move: [(∃x. P) ⇒ Q] gives
   [∀x. P ⇒ Q] and [¬∃x. P] gives [∀x. ¬P]; [A ⇒ B] gives [∀y. A ⇒ C]
   when [B] is or gives [∀y. C] under [A], and [∀x. B] gives
   [∀x. ∀y. C] when [B] gives [∀y. C]. Where the bound admits C,
   [¬∀x. P] gives [∃x. ¬P], by reductio. Each binder taken out is fresh
   for the premise, so its ∀-introduction is one that the premise's
   hypotheses allow. *)
let rec outwards ~classical theorem =
  let statement = conclusion theorem in
  let universally binder body =
    let x = fresh_like theorem [] binder in
    Some (Logic.generalise x (body x)) in
  if Syntax.is_negation statement then
    let denied = Syntax.destruct_negation statement in
    match Syntax.as_exists denied, Syntax.as_forall denied with
    | Some ((binder, _) as binding), _ ->
        universally binder (fun x ->
            let instance = opened_at x binding in
            let found = Logic.exists denied x (Conversion.assumption instance) in
            Logic.not_intro (Logic.discharge instance (Logic.modus_ponens (Logic.not_elim theorem) found)))
    | None, Some ((binder, _) as binding) when classical ->
        let x = fresh_like theorem [] binder in
        let counter = Syntax.make_negation (opened_at x binding) in
        let witness = Syntax.make_exists (x, counter) in
        let unwitnessed = Conversion.assumption (Syntax.make_negation witness) in
        let held = Schemas.reductio (opened_at x binding)
            (Logic.modus_ponens (Logic.not_elim unwitnessed)
               (Logic.exists witness x (Conversion.assumption counter))) in
        Some (Schemas.reductio witness
                (Logic.modus_ponens (Logic.not_elim theorem) (Logic.generalise x held)))
    | None, (Some _ | None) -> None
  else if Syntax.is_implication statement then
    let a, b = Syntax.destruct_implication statement in
    match Syntax.as_exists a with
    | Some ((binder, _) as binding) ->
        universally binder (fun x ->
            let instance = opened_at x binding in
            let found = Logic.exists a x (Conversion.assumption instance) in
            Logic.discharge instance (Logic.modus_ponens theorem found))
    | None ->
        let consequent = Logic.modus_ponens theorem (Conversion.assumption a) in
        let pulled = match outwards ~classical consequent with
          | Some pulled -> Some pulled
          | None -> if Syntax.is_forall b then Some consequent else None in
        Option.bind pulled (fun pulled ->
            Option.bind (Syntax.as_forall (conclusion pulled)) (fun (binder, _) ->
                universally binder (fun y -> Logic.discharge a (Logic.specialise y pulled))))
  else match Syntax.as_forall statement with
    | Some (binder, _) ->
        let x = fresh_like theorem [] binder in
        Option.bind (outwards ~classical (Logic.specialise x theorem)) (fun pulled ->
            if Syntax.is_forall (conclusion pulled) then Some (Logic.generalise x pulled) else None)
    | None -> None

(* The premise in prenex form as far as [outwards] goes, a conjunction
   split into its conjuncts when one of them is then quantified. A ground
   premise is kept beside its prenex form, so that a goal or a premise that
   mentions it as an atom still meets it. *)
let rec prenex ~classical theorem =
  if Syntax.is_conjunction (conclusion theorem) then
    let parts = prenex ~classical (Logic.left_conjunct theorem) @ prenex ~classical (Logic.right_conjunct theorem) in
    let quantified part = Syntax.is_forall (conclusion part) || Syntax.is_exists (conclusion part) in
    if List.exists quantified parts then parts else [theorem]
  else match outwards ~classical theorem with
    | Some pulled when Syntax.is_forall (conclusion theorem) -> prenex ~classical pulled
    | Some pulled -> theorem :: prenex ~classical pulled
    | None -> [theorem]

(* [k] applied to the goal with the witnesses in its context and to the
   premises with each existential one opened in place at those fresh
   witnesses, by ∃-elimination, its body in prenex form, and the
   existential itself kept after them as an atom: so at the grade of
   [k]'s proof. The witnesses are fresh for the premises, the goal's
   context and its statement, which [k] proves. *)
let rec opened ?(kept = []) ~classical ~(goal : Tactics.goal) premises k =
  let rec split before = function
    | [] -> None
    | premise :: after when Syntax.is_exists (conclusion premise) -> Some (List.rev before, premise, after)
    | premise :: after -> split (premise :: before) after in
  match split [] premises with
  | None -> k goal (premises @ List.rev kept)
  | Some (before, existential, after) ->
      let avoid = goal.ctx @ free_variables goal.w
                  @ List.concat_map (fun premise -> free_variables (conclusion premise)
                                                    @ List.concat_map free_variables (hypotheses premise))
                    (premises @ kept) in
      let rec depth statement = match Syntax.as_exists statement with
        | Some (_, body) -> 1 + depth body
        | None -> 0 in
      Logic.choose_chain_fresh avoid (depth (conclusion existential)) existential (fun witnesses body ->
          opened ~kept:(existential :: kept) ~classical ~goal:{goal with ctx = witnesses @ goal.ctx}
            (before @ prenex ~classical body @ after) k)

(* The number of type constructors and variables of a type. *)
let rec type_size = function
  | Type_variable _ -> 1
  | Type_application (_, arguments, _) -> List.fold_left (fun size ty -> size + type_size ty) 1 arguments

(* The most nested attempts that the pointwise steps of one goal make, at
   every depth together. Each is a derivation with searches of its own, so
   this bounds the searches that extensionality adds to a goal. *)
let pointwise_attempts = 8

(* The pointwise steps open to an attempt: the pairs of arrays of a type
   smaller than [below] are proved equal pointwise, while [left], shared by
   all the attempts of a goal, counts the nested attempts still allowed. *)
type pointwise = {below : int; left : int ref}

(* The route's outcome on a goal. The arrays [a] and [b] of a type smaller
   than the bound of [pointwise] that an extensionality lemma of a
   refutation equates are proved equal from [a x = b x] at a fresh index
   [x], which a nested attempt proves under the theorems that refutation
   asserts: the goal's premises with the antecedents and cases that the
   derivation has assumed. A denial of an equation of functions is left
   out, since it would give the nested search the same extensionality
   lemma again. Then [a = b] follows by abstraction and eta: so at the
   grade of that proof, with no witness chosen. The nested attempt has
   pointwise steps of its own, for arrays of a type smaller than that of
   [a], such as the arrays that the entries of an array of arrays are: so
   the recursion ends, since every step of it is at a smaller type, and
   all its attempts together are at most [pointwise_attempts]. *)
let rec attempt ~pointwise ~control ~signature ?arithmetic ?computation ~interfaces ?datatypes ?vocabulary
    ~search facts (goal : Tactics.goal) =
  (* Whether a denied universal is read as an existential, by reductio. *)
  let classical = ref false in
  (* The derivation of a statement from premises, under a goal whose
     context has the witnesses of the existential premises opened. *)
  let rec derivation (goal : Tactics.goal) =
    let extensional {below; left} theorems (a, b) =
      let size = type_size (type_of a) in
      match Syntax.as_function_type (type_of a) with
      | None -> None
      | Some _ when size >= below || !left <= 0 -> None
      | Some (index, _) ->
          decr left;
          let premises = List.filter (fun theorem -> not (denies_function_equation (conclusion theorem))) theorems in
          let avoid = goal.ctx @ free_variables_of_list (a :: b :: goal.w :: List.concat_map (fun theorem ->
              conclusion theorem :: hypotheses theorem) premises) in
          let x = variant avoid (make_variable ("x", index)) in
          let reads = Syntax.make_equation (make_application (a, x), make_application (b, x)) in
          let asl = List.map (fun theorem -> "", theorem) premises in
          match attempt ~pointwise:{below = size; left} ~control ~signature ?arithmetic ?computation ~interfaces
                  ?datatypes ?vocabulary ~search [] {goal with ctx = x :: goal.ctx; asl; w = reads} with
          | Proved equal -> Some (lift_pointwise x a b equal)
          | Defect reason -> defect reason
          | Classical _ | Refused _ -> None in
    let refute ?(search = search) theorems =
      refute ~extensional:(extensional pointwise) ~control ~signature ~goal ?arithmetic
        ?computation ~interfaces ?datatypes ?vocabulary ~search theorems in
    (* The searches of a split draw on what is left of the request's allowance. *)
    let shared = {search with propose = search.remaining} in
    let conclude ?within g session =
      conclude ~control ~signature ~interfaces ~goal ?arithmetic ?computation ?datatypes ?within g session in
    (* [g] when [conclude] refuses it, by the cases of a guard [d] of [g] in the
       refutation ([guard]): under [¬d] by a refutation of the premises with
       [¬d], without [¬g], and under [d] by concluding [g] from a refutation
       of the premises with [d] and [¬g], so that chaining starts from [d].
       Neither case splits again. *)
    let split premises g session reason =
      let atom = decide_atom ~control ~signature ~interfaces ~goal ?arithmetic ?computation ?datatypes
          ~note:ignore session in
      match guard ~atom ~goal ~premises session g with
      | None -> refused reason
      | Some (d, cases) ->
          match
            Proof_trace.span Proof_trace.Engine "smt engine split" (fun () ->
                let assume = Conversion.assumption in
                let apart = falsity (refute ~search:shared (premises @ [assume (Syntax.make_negation d)])) in
                let held = conclude g (refute ~search:shared (premises @ [assume d; assume (Syntax.make_negation g)])) in
                Logic.disj_cases cases held (Logic.contradiction g apart))
          with
          | theorem -> theorem
          | exception Stopped (Refused declined) ->
              refused (reason ^ "; the split on a guard of G that a law decides does not close: " ^ declined) in
    (* [g] from a refutation of the premises with [¬g], or by the cases of a
       guard when [conclude] refuses it ([split]). *)
    let denied premises g =
      let session = refute (premises @ [Conversion.assumption (Syntax.make_negation g)]) in
      match conclude g session with
      | theorem -> theorem
      | exception Stopped (Refused reason) -> split premises g session reason in
    (* A conjunction [w] with a conjunct that would be denied, from one
       refutation of the premises with [¬w], which stands in for that
       conjunct's own, so that quotation, search and check run once and side
       conditions that the conjuncts share replay once: [w] itself by
       [conclude], whose chaining ends once every conjunct is known, and
       failing that each conjunct [c] from the same refutation, by [conclude]
       within [w], whose falsity is replayed once for them all, or by [split]
       on a guard of [c] in its lemmas. Only a conjunct that neither
       concludes, or one that is not denied but assumed or refuted (a
       negation, an implication or falsity), is derived alone, from its own
       refutation, as each conjunct is when the engine refutes no [¬w]. A
       joint refutation can also be larger than its parts together, as those
       of the year shift of Logic.SMT.Integer.Examples.Calendar, whose four
       remainders branch together, and of the departure interval of
       Logic.SMT.Linear.Examples.Temporal are; nothing cheap predicts that, so the
       conjunction is denied whole first all the same. *)
    let rec conjunction premises w =
      let rec assemble part w =
        if Syntax.is_conjunction w then
          let a, b = Syntax.destruct_conjunction w in Logic.conj (assemble part a) (assemble part b)
        else part w in
      let rec denies w =
        if Syntax.is_conjunction w then
          let a, b = Syntax.destruct_conjunction w in denies a || denies b
        else match shape w with
          | Denied _ -> true
          | Falsity | Negation _ | Implication _ | Conjunction -> false in
      let apart () = assemble (derive premises) w in
      if not (denies w) then apart ()
      else match refute (premises @ [Conversion.assumption (Syntax.make_negation w)]) with
        | exception Stopped (Refused _) -> apart ()
        | session ->
            match conclude w session with
            | theorem -> theorem
            | exception Stopped (Refused _) ->
                let shared = lazy (falsity session) in
                let part c = match shape c with
                  | Denied _ ->
                      (match conclude ~within:(w, shared) c session with
                       | theorem -> theorem
                       | exception Stopped (Refused reason) ->
                           match split premises c session reason with
                           | theorem -> theorem
                           | exception Stopped (Refused _) -> derive premises c)
                  | Falsity | Negation _ | Implication _ | Conjunction -> derive premises c in
                assemble part w
    and derive premises w =
      match shape w with
      | Falsity -> falsity (refute premises)
      | Negation a ->
          Logic.not_intro (Logic.discharge a (assuming premises a (fun derive premises ->
              derive premises Syntax.falsity_term)))
      | Implication (a, b) -> Logic.discharge a (assuming premises a (fun derive premises -> derive premises b))
      | Conjunction -> conjunction premises w
      | Denied g -> denied premises g
    (* [k] at the premises with the assumption [a] in prenex form, opened
       where it is existential. *)
    and assuming premises a k =
      opened ~classical:!classical ~goal (premises @ prenex ~classical:!classical (Conversion.assumption a))
        (fun goal premises -> k (derivation goal) premises) in
  derive in
  let premises = List.map snd goal.asl @ facts in
  let premised = List.fold_left (fun world premise -> World.join world (grade premise)) World.intuitionistic
      premises in
  let start goal premises = derivation goal (premises @ pointwise_equations ~control premises) goal.w in
  let run () =
    match opened ~classical:!classical ~goal (List.concat_map (prenex ~classical:!classical) premises) start with
    | exception Stopped outcome -> outcome
    | exception Refusal.Refused {reason; _} -> Defect reason
    | theorem ->
        match Proof_state.certify signature goal ~operation:"smt" theorem with
        | certified -> if World.leq (grade certified) premised then Proved certified else Classical certified
        | exception Refusal.Refused {reason; _} -> Defect reason in
  (* A denied universal premise, or one that the goal assumes, is read as
     an existential only by reductio, so only when the bound admits C and
     the goal is not proved without it. *)
  let rec denies_universal premise =
    (Syntax.is_negation premise && Syntax.is_forall (Syntax.destruct_negation premise))
    || (Syntax.is_conjunction premise
        && (let a, b = Syntax.destruct_conjunction premise in denies_universal a || denies_universal b)) in
  let rec assumes_denied_universal w =
    match shape w with
    | Negation a -> denies_universal a
    | Implication (a, b) -> denies_universal a || assumes_denied_universal b
    | Conjunction ->
        let a, b = Syntax.destruct_conjunction w in assumes_denied_universal a || assumes_denied_universal b
    | Falsity | Denied _ -> false in
  match run () with
  | Refused _ as refused
    when World.leq World.classical goal.bound
         && (assumes_denied_universal goal.w || List.exists (fun premise -> denies_universal (conclusion premise)) premises) ->
      classical := true;
      (match run () with
       | (Proved _ | Classical _) as outcome -> outcome
       | Refused _ | Defect _ -> refused)
  | (Proved _ | Classical _ | Refused _ | Defect _) as outcome -> outcome

(* The engine is generated code that the library's equations were exported
   to. Where the library has changed since, its refutations fail the kernel's
   replay in ways that read as defects of the route, so the build's staleness
   is diagnosed first, as a native search's is. The replay of an arithmetic
   lemma runs arith, whose own generated searches must be current too. *)
let stale_engine = Fun.flip Option.bind (fun (computation : Computation.environment) ->
    Native_providers.stale computation.algebra ~exports:["smt_engine"; "lra"; "integers"])

let prove ~control ~signature ?arithmetic ?computation ?(interfaces = Reflection_registry.empty) ?datatypes
    ?vocabulary ~search facts goal =
  Mechanism_usage.(note_engine Smt_engine);
  match stale_engine computation with
  | Some reason -> Refused reason
  | None ->
  let outcome = attempt ~pointwise:{below = max_int; left = ref pointwise_attempts} ~control ~signature
      ?arithmetic ?computation ~interfaces ?datatypes ?vocabulary ~search facts goal in
  Search_control.report control ~engine:"smt engine" (match outcome with
      | Proved _ -> "kernel replay accepted the engine's refutation"
      | Classical _ -> "kernel replay accepted the engine's refutation at a grade above its premises"
      | Refused reason -> "refused: " ^ reason
      | Defect reason -> "defect: " ^ reason);
  outcome
