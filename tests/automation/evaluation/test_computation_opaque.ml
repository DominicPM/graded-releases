(** Quotation reductions leave original source payloads uninterpreted. *)
open Graded
open Kernel
open Check

let imports = ["Algebra.Numeral"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
  "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
  "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality"; "Data.List.Basic";
  "Data.List.Equality"; "Data.Maybe.Basic"; "Data.Nat.Equality"; "Data.String.Basic";
  "Foundations.DecidableEquality"; "Function.Basic"]
module Fixture = Fixture.Make (struct let theories = imports end)
let theory = (success (check_document Fixture.theory
    ("theory OpaqueComputation where\n" ^ String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)))).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "opaque computation") in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra
let goal value = Tactics.{ctx = free_variables value; asl = []; ambient = [];
                         w = Syntax.make_equation (value, value); bound = World.intuitionistic}
let convert ?opaque environment value =
  Computation.compute_conversion ~limit:1000 ?opaque environment (goal value) [] value

let () =
  run "Unicode payload projection does not evaluate or inspect its characters" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let requested = ref [] in
      let env = {env with Computation.definitions = (fun name -> requested := name :: !requested; env.definitions name)} in
      let payload = parse "\"λ😀\"" in
      let input = parse "nth [\"λ😀\"] 0" and expected = parse "Just \"λ😀\"" in
      let proof = convert ~opaque:[payload] env input in
      check "only the surrounding projection is reduced"
        (Kernel.alpha_equal (Syntax.left_side (conclusion proof)) input
         && Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected);
      check "no character or scalar-value equations are consulted"
        (not (List.exists (fun name -> String.starts_with ~prefix:"Data.Char." name) !requested));
      check "the exact kernel signature and constructive grade are preserved"
        (Signature.admits signature proof && grade proof = World.intuitionistic);
      let supporting = List.concat_map (fun theorem -> axiom_dependencies theorem)
          ((reflexivity input) :: env.definitions "Data.List.Basic.nth.simps") in
      check "projection adds only the actual equation's recorded foundational dependencies"
        (List.for_all (fun name -> List.mem name supporting) (axiom_dependencies proof));
      requested := [];
      let input = parse "append (Data.Maybe.Basic.default \"\" (nth [\"λ😀\"] 0)) (payload_tail : string)"
      and expected = parse "\"λ😀\" ++ (payload_tail : string)" in
      let proof = convert ~opaque:[payload] env input in
      check "a constructor pattern does not inspect a newly projected opaque value"
        (Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected);
      check "forcing an argument to its opaque head never requests character equations"
        (not (List.exists (fun name -> String.starts_with ~prefix:"Data.Char." name) !requested)));

  run "opaque operands do not request specifications or dictionary unfoldings" (fun () ->
      List.iter (fun (payload, input, expected, prefix) ->
          let env = environment (Search_control.start Search_control.default) in
          let requested = ref [] in
          let env = {env with Computation.definitions = (fun name ->
              if String.starts_with ~prefix name then requested := name :: !requested;
              env.definitions name)} in
          let payload = parse payload and input = parse input and expected = parse expected in
          let theorem = convert ~opaque:[payload] env input in
          check "surrounding projection still reconstructs the actual opaque payload"
            (Kernel.alpha_equal (Syntax.right_side (conclusion theorem)) expected);
          check "opaque operand transport retains its admitted constructive proof"
            (Signature.admits signature theorem && grade theorem = World.intuitionistic);
          check ("no opaque operand equation lookup: " ^ String.concat ", " !requested) (!requested = []))
        ["reverse (word : string)", "nth [reverse (word : string)] Zero", "Just (reverse (word : string))", "Data.List.Basic.reverse";
         "Data.Nat.Equality.eq_nat", "nth [Data.Nat.Equality.eq_nat] Zero", "Just Data.Nat.Equality.eq_nat", "Data.Nat.Equality.eq_nat"]);

  run "cutpoints block constructor inspection and remain local to one conversion" (fun () ->
      let env = environment (Search_control.start Search_control.default) in
      let input = parse "notb True" and payload = parse "True" in
      let opaque_result = try Some (convert ~opaque:[payload] env input) with Refusal.Refused _ -> None in
      check "an explicit constructor is still opaque when a pattern requests it"
        (match opaque_result with None -> true | Some theorem ->
           not (Kernel.alpha_equal (Syntax.right_side (conclusion theorem)) (parse "False")));
      let proof = convert env input in
      check "ordinary computation is unchanged after the opaque invocation"
        (Kernel.alpha_equal (Syntax.right_side (conclusion proof)) (parse "False")));

  run "logical cleanup preserves opaque propositions produced by reduction" (fun () ->
      let env = environment (Search_control.start Search_control.default) in
      let input = parse "(λx : prop. x) (P ∧ ⊤)" and payload = parse "P ∧ ⊤" in
      let opaque = convert ~opaque:[payload] env input in
      check "a beta reduction does not open its opaque result"
        (Kernel.alpha_equal (Syntax.right_side (conclusion opaque)) payload);
      let ordinary = convert env input in
      check "the default final logical simplifier still operates"
        (Kernel.alpha_equal (Syntax.right_side (conclusion ordinary)) (parse "(P : prop)")));

  run "cutpoints provide no proof evidence and still honour cancellation" (fun () ->
      let env = environment (Search_control.start Search_control.default) in
      let falsehood = Syntax.falsity_term in
      refused_with "an opaque falsehood cannot be rewritten to truth"
        "compute: nothing here computes"
        (fun () -> ignore (convert ~opaque:[falsehood] env falsehood));
      let stop = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
      let env = environment control in
      stop := true;
      check "building the bounded cutpoint table polls the actual caller"
        (try ignore (convert ~opaque:[parse "True"] env (parse "notb True")); false with Search_control.Cancelled -> true));
  run "a supplied equation over the goal's fixed variables computes an opaque operation" (fun () ->
      (* A fact proved inside a proof, as by smt, lies over the variables
         the proof fixes even where its equation mentions none of them. *)
      let env = environment (Search_control.start Search_control.default) in
      let operation = parse "(reverse : list ℕ → list ℕ)" and fixed = parse "(o : ℕ)" in
      let computed = convert env (parse "reverse [(1 : ℕ); 2]") in
      let supplied = instantiate_variables ~context:(Context.of_terms [fixed]) [] computed in
      check "the supplied equation lies over a variable it does not mention"
        (List.exists (Kernel.alpha_equal fixed) (context supplied)
         && not (Kernel.is_free_in fixed (conclusion supplied)));
      let input = parse "nth [reverse [(1 : ℕ); 2]] Zero" in
      let just = fst (Syntax.strip_applications (parse "Just ([] : list ℕ)")) in
      let expected = make_application (just, Syntax.right_side (conclusion computed)) in
      let over_fixed = {(goal input) with Tactics.ctx = fixed :: free_variables input} in
      let proof = Computation.compute_conversion ~limit:1000 ~opaque:[operation] env over_fixed [supplied] input in
      check "the opaque operation computes by the supplied equation"
        (Kernel.alpha_equal (Syntax.right_side (conclusion proof)) expected);
      refused_reporting "a variable the goal does not fix is still refused"
        "is not a computation equation: a variable of it does not occur on its left side"
        (fun () -> Computation.compute_conversion ~limit:1000 ~opaque:[operation] env (goal input) [supplied] input));
  run "discarded conversions release their opaque payloads" (fun () ->
      let weak = Weak.create 1 in
      let[@inline never] scoped () =
        (* A closed payload tests conversion ownership independently of the
           kernel's separate cache of the free-variable sets of open terms. *)
        let bound = make_variable ("opaque_" ^ String.make 65536 'x', prop_type) in
        let payload = make_abstraction (bound, bound) in
        Weak.set weak 0 (Some payload);
        let binder = make_variable ("p", type_of payload) in
        let input = make_application (make_abstraction (binder, binder), payload) in
        let env = environment (Search_control.start Search_control.default) in
        ignore (convert ~opaque:[payload] env input) in
      scoped ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "discarded conversions retain no closed opaque payload graph" (not (Weak.check weak 0)));
  finish ()
