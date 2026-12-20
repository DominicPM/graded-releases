[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

(* Rebuild only a term's immediate applications. Matching root arguments
   never captures a variable inside an opaque higher-order atom. *)
let arguments_equal term equations =
  let head, arguments = strip_applications term in
  List.fold_left (fun theorem argument ->
      let equation = match List.find_opt (fun equation ->
          alpha_equal argument (fst (destruct_equation (conclusion equation)))) equations with
        | Some equation -> equation
        | None -> reflexive argument in
      application_congruence theorem equation) (reflexive head) arguments

let excluded p = make_disjunction (p, make_negation p)

(* [⊢ p ∨ ¬p] from [⊢ p], and from [⊢ ¬p]. *)
let holds p theorem = disj_inject [ p; make_negation p ] 0 theorem

let fails p theorem = disj_inject [ p; make_negation p ] 1 theorem

(* [⊢ ¬p] from [p ⊢ ⊥], and [⊢ ⊥] from [⊢ ¬p] and [⊢ p]. *)
let refute p falsity = not_intro (discharge p falsity)

let absurd negative positive = modus_ponens (not_elim negative) positive

(* The excluded middle of a connective applied to [children], each given
   as [(child, true, ⊢ child)] or [(child, false, ⊢ ¬child)]: derived from
   the children's values by the rules of the connective alone, without
   normalising anything. *)
let connective_value term children =
  match connective term, children with
  | Neg _, [ (_, true, ta) ] -> fails term (refute term (absurd (assumption term) ta))
  | Neg _, [ (_, false, ta) ] -> holds term ta
  | Conj _, [ (_, true, ta); (_, true, tb) ] -> holds term (conj ta tb)
  | Conj _, [ (_, false, ta); _ ] -> fails term (refute term (absurd ta (left_conjunct (assumption term))))
  | Conj _, [ _; (_, false, tb) ] -> fails term (refute term (absurd tb (right_conjunct (assumption term))))
  | Disj _, [ (a, true, ta); (b, _, _) ] -> holds term (disj_inject [ a; b ] 0 ta)
  | Disj _, [ (a, _, _); (b, true, tb) ] -> holds term (disj_inject [ a; b ] 1 tb)
  | Disj _, [ (a, false, ta); (b, false, tb) ] ->
      fails term (refute term (disj_cases (assumption term) (absurd ta (assumption a)) (absurd tb (assumption b))))
  | Imp _, [ (a, false, ta); (b, _, _) ] -> holds term (discharge a (contradiction b (absurd ta (assumption a))))
  | Imp _, [ (a, _, _); (_, true, tb) ] -> holds term (discharge a tb)
  | Imp _, [ (_, true, ta); (_, false, tb) ] -> fails term (refute term (absurd tb (modus_ponens (assumption term) ta)))
  | Eq _, [ (a, true, ta); (b, true, tb) ] ->
      holds term (implication_antisymmetry_rule (discharge a tb) (discharge b ta))
  | Eq _, [ (a, false, ta); (b, false, tb) ] ->
      holds term (implication_antisymmetry_rule (discharge a (contradiction b (absurd ta (assumption a))))
                    (discharge b (contradiction a (absurd tb (assumption b)))))
  | Eq _, [ (_, true, ta); (_, false, tb) ] ->
      fails term (refute term (absurd tb (modus_ponens (fst (equality_implication_rule (assumption term))) ta)))
  | Eq _, [ (_, false, ta); (_, true, tb) ] ->
      fails term (refute term (absurd ta (modus_ponens (snd (equality_implication_rule (assumption term))) tb)))
  | (Truth | Falsity | Neg _ | Conj _ | Disj _ | Imp _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other), _ ->
      invalid_arg "sat: a connective decision was given children of another shape"

let excluded_equal equation =
  let left, _ = destruct_equation (conclusion equation) in
  let negative = arguments_equal (make_negation left) [equation] in
  arguments_equal (excluded left) [equation; negative]

(* Bound expanded syntax before structural comparison, so that a compact
   shared term or type cannot hide unbounded comparison work behind a small
   physical DAG. The node and label bounds are the defaults; nesting may
   reach depth 256. *)
let syntax_limits = {Quotation_bounds.default_limits with depth = 256}

let bounded ~control term =
  try Quotation_bounds.check ~limits:syntax_limits ~step:(fun () -> Search_control.step control) [term]
  with Quotation_bounds.Limit_exceeded message -> Refusal.refuse ("sat: " ^ message)

(* The comparisons whose instances at numbers the arithmetic decides. *)
let comparisons = [ Algebra_laws.order ^ "less"; Algebra_laws.order ^ "less_eq" ]

let make ~cases:lookup_cases ~equality:lookup_equality
    (environment : Computation.environment) goal =
  let control = environment.algebra.control and signature = environment.algebra.signature in
  (* Decisions and normal forms by structure, so that copies of one atom
     are decided once. *)
  let decisions = Term_table.create 32 and normal_forms = Term_table.create 32 in
  let cases = ref Types.empty and equality_tests = ref Types.empty in
  let valid term theorem =
    Signature.admits signature theorem
    && World.leq (grade theorem) World.intuitionistic
    && hypotheses theorem = []
    && List.for_all (fun variable ->
        List.exists (alpha_equal variable) goal.Tactics.ctx || is_free_in variable term) (context theorem) in
  let enumeration ty =
    Search_control.step control;
    match Types.find_opt ty !cases with
    | Some result -> result
    | None ->
        let result = lookup_cases ty in
        Option.iter (fun theorem ->
            bounded ~control (conclusion theorem);
            let reject () = invalid_arg "sat: finite-case evidence must be a closed intuitionistic cover of its actual type" in
            if context theorem <> [] || hypotheses theorem <> []
               || not (World.leq (grade theorem) World.intuitionistic)
               || not (Signature.admits signature theorem) then reject ();
            let variable, body = match as_forall (conclusion theorem) with Some shape -> shape | None -> reject () in
            let first, second = match as_disjunction body with Some shape -> shape | None -> reject () in
            let endpoint branch =
              let left, right = match as_equation branch with Some shape -> shape | None -> reject () in
              if not (alpha_equal left variable && type_equal (type_of right) ty && free_variables right = [])
              then reject () in
            if not (type_equal (type_of variable) ty) then reject ();
            endpoint first; endpoint second) result;
        cases := Types.add ty result !cases;
        result in
  let rec normalise term =
    match Term_table.find_opt normal_forms term with
    | Some result -> result
    | None ->
        let result = normalise_afresh term in
        Term_table.replace normal_forms term result;
        result
  and normalise_afresh term =
    Computation.protect_callbacks environment @@ fun environment ->
    Search_control.step control;
    if Search_control.tracing control then
      Search_control.report control ~engine:"sat" ("decision: normalising " ^ Trace_printing.term term);
    let local_goal = {goal with Tactics.w = term; bound = World.intuitionistic;
        ctx = free_variables term; asl = []} in
    let computed = match Computation.compute_conversion environment local_goal [] term with
      | theorem -> theorem
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> reflexive term in
    let _, rest = destruct_equation (conclusion computed) in
    let simplifier = environment.simplifier |> fun ss -> Simp.with_bound ss World.intuitionistic
        |> fun ss -> Simp.with_scope ss (free_variables term)
        |> fun ss -> Simp.with_control ss control in
    let equation = transitivity computed (Simp.simp_conversion simplifier rest) in
    let _, result = destruct_equation (conclusion equation) in
    if alpha_equal result truth_term then Some (from_equals_truth equation) else None in
  let rec decide term =
    Search_control.step control;
    match Term_table.find_opt decisions term with
    | Some result -> result
    | None ->
        let result = match connective term with
          | Truth -> Some (holds term truth)
          | Falsity -> Some (fails term (refute term (assumption term)))
          | Neg a -> logical term [a]
          | Conj (a, b) | Disj (a, b) | Imp (a, b) -> logical term [a; b]
          | Eq (a, b) when type_equal (type_of a) prop_type -> logical term [a; b]
          | Eq (a, b) ->
              (match finite term [a; b] with
               | Some _ as result -> result
               | None -> match equality term a b with Some _ as result -> result | None -> arithmetic term)
          | Other ->
              (match strip_applications term with
               | _, [argument] -> finite term [argument]
               | head, [_; _; _] when is_constant head && List.mem (fst (destruct_constant head)) comparisons ->
                   arithmetic term
               | _ -> None)
          | Forall _ | Exists _ | Uexists _ -> None in
        let result = match result with
          | Some theorem when valid term theorem -> result
          | _ -> None in
        Term_table.replace decisions term result;
        result
  (* A connective is decided by cases on its children's decisions, its
     value in each case derived by its own rules: normalisation is left to
     the atoms, so a formula costs one normalisation per distinct atom. *)
  and logical term children =
    let rec split known = function
      | [] -> Some (connective_value term (List.rev known))
      | child :: rest ->
          match decide child with
          | None -> None
          | Some decision ->
              let positive = split ((child, true, assumption child) :: known) rest
              and negative = split ((child, false, assumption (make_negation child)) :: known) rest in
              match positive, negative with
              | Some positive, Some negative -> Some (disj_cases decision positive negative)
              | _ -> None in
    split [] children
  and finite term operands =
    let rec split equations = function
      | [] -> finish term equations
      | operand :: rest ->
          (match enumeration (type_of operand) with
           | None -> None
           | Some cases ->
               let cases = specialise operand cases in
               match connective (conclusion cases) with
               | Disj (left, right) ->
                   let branch case = split (assumption case :: equations) rest in
                   (match branch left, branch right with
                    | Some left, Some right -> Some (disj_cases cases left right)
                    | _ -> None)
               | Truth | Falsity | Conj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None) in
    split [] operands
  and equality term left right =
    Search_control.step control;
    let ty = type_of left in
    let test = match Types.find_opt ty !equality_tests with
      | Some test -> Some test
      | None ->
          let scope = List.sort_uniq alpha_compare (goal.ctx @ free_variables term)
              |> List.map destruct_variable in
          (match lookup_equality ~scope ty with
           | None -> None
           | Some (test : Literal_equality.t) ->
               (* A resolved dictionary depending only on the original goal
                  stays available throughout this invocation. Fresh local
                  dictionaries must instead be resolved in their own scope. *)
               if List.for_all (fun variable -> List.exists (alpha_equal variable) goal.ctx)
                   (context test.law) then
                 equality_tests := Types.add ty test !equality_tests;
               Some test) in
    match test with
    | None -> None
    | Some test ->
        let equation = specialise_list [left; right] test.law in
        let reflected, target = destruct_equation (conclusion equation) in
        if not (alpha_equal target term) then
          invalid_arg "sat: the registered equality reflection has another conclusion";
        if not (valid term equation) then None
        else match decide reflected with
          | None -> None
          | Some decision -> Some (equality_modus_ponens (excluded_equal equation) decision)
  (* A comparison or equation of numbers, its operands opaque terms, is
     decided by the integer and natural decision procedure, which fails
     quickly on any other carrier. *)
  and arithmetic term =
    Search_control.step control;
    let local_goal = {goal with Tactics.w = excluded term; bound = World.intuitionistic;
        ctx = free_variables term; asl = []} in
    match Linear_arithmetic.omega_prove environment.algebra [] local_goal with
    | Ok theorem -> Some theorem
    | Error _ -> None
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
  and finish term equations =
    Search_control.step control;
    let equation = excluded_equal (arguments_equal term equations) in
    let _, reduced = destruct_equation (conclusion equation) in
    Option.map (equality_modus_ponens (sym equation)) (normalise reduced) in
  fun term ->
    bounded ~control term;
    decide term

let with_cases ~cases environment goal =
  make ~cases ~equality:(fun ~scope:_ _ -> None) environment goal

let enumeration_cases (syntax : Syntax_context.t) ty = match ty with
  | Type_application (symbol, _, _) ->
      (match Datatype_registry.datatype_opt syntax.datatypes (Ident.of_string symbol.name) with
       | Some datatype when (match datatype.ty with
           | Type_application (other, _, _) -> symbol_equal symbol other
           | Type_variable _ -> false)
           && (match datatype.constructors with
               | [first; second] -> first.arguments = [] && second.arguments = []
               | _ -> false) ->
           if not (World.leq (grade datatype.cases) World.intuitionistic) then None else
             let substitution = type_match datatype.ty ty [] in
             Some (instantiate_type_variables substitution datatype.cases)
       | Some _ | None -> None)
  | Type_variable _ -> None

let create (syntax : Syntax_context.t) environment goal =
  let equality ~scope ty =
    match Literal_equality.find syntax ~scope ty with
    | Error _ -> None | Ok test -> Some test in
  make ~cases:(enumeration_cases syntax) ~equality environment goal
