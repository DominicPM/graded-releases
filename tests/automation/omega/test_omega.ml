(* The omega method: linear arithmetic over ℕ and ℤ by the omega test, with
   quotients and remainders by numerals, replayed through the kernel. *)

open Graded
open Check

(* The library registers the laws omega reads, so the fixture is the library itself. *)
module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.Repetition"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Absolute"; "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Discrete"; "Arithmetic.Integer.Division";
     "Arithmetic.Integer.Order"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.Comparison";
     "Arithmetic.Natural.Decision"; "Arithmetic.Natural.Division";
     "Arithmetic.Natural.Subtraction"; "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Data.Boolean.Basic";
     "Data.Word.Order"; "Data.Word.Ring"; "Data.Word.Type"; "Order.Linear"; "Sets.Finite.Dimension"] end)

let theory = Fixture.theory

let header = {|open Algebra.Ring.Absolute
open Algebra.Ring.Ordered
open Arithmetic.Integer.Basic
open Arithmetic.Integer.Order
open Arithmetic.Natural.Basic
open Arithmetic.Rational.Basic
open Arithmetic.Rational.Order
open Arithmetic.Natural.Subtraction
open Arithmetic.Natural.Division
open Data.Boolean.Basic
open Order.Linear
|}

let check_lemmas ?(steps = Search_control.default.max_steps) body =
  let control = Search_control.start { Search_control.default with max_steps = steps } in
  let result = check_document ~control theory ("theory OmegaExamples where\n" ^ header ^ body ^ "\n") in
  (result, Search_control.used control)

let proves name body = let result, _ = check_lemmas body in check_ok name result

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t), _ ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && contains diagnostic.message message)
  | Ok _, _ -> check (name ^ " (accepted)") false

(* A refusal of one linear fact lists it as the environment's printer shows
   it, and ends as [suffix] says. *)
let listing_of ?(method_ = "arith") ~suffix message =
  String.starts_with ~prefix:(method_ ^ ": found no contradiction among 1 linear fact (") message
  && String.ends_with ~suffix:(")" ^ suffix) message

let refused_listing name ?method_ ~suffix f =
  check name (match f () with
      | _ -> false
      | exception Refusal.Refused {reason = actual; _} -> listing_of ?method_ ~suffix actual)

let within name ~steps body =
  let result, used = check_lemmas body in
  check_ok name result;
  check (Printf.sprintf "%s: %d steps, within %d" name used steps) (used <= steps)

let integer_searches body =
  let replayed = ref false in
  let exact = ref false in
  let generated = ref false in
  let control = Search_control.start {Search_control.default with trace = Some (fun event ->
      if event.Search_control.engine = "omega exact" then exact := true;
      if event.Search_control.engine = "omega generated" then begin
        generated := true;
        if event.message = "kernel-replaying a generated integer refutation tree"
        then replayed := true
      end)} in
  let result = check_document ~control theory
      ("theory OmegaGenerated where\n" ^ header ^ body ^ "\n") in
  check_ok "the integer refutation checks" result;
  !generated, !replayed, !exact

let () =
  run "direct omega replays a generated integer refutation" (fun () ->
      let _, replayed, exact = integer_searches {|lemma generated_replay:
  fixes x : ℕ
  assumes impossible: 2 ⋅ x = 1
  shows ⊥
using impossible
by omega|} in
      check "omega uses the generated checked driver for an integral refutation" replayed;
      check "the generated driver refutes the full prepared input before exact omega"
        (not exact));
  run "arith replays an exact integer refutation without a second search" (fun () ->
      let generated, _, exact = integer_searches {|lemma exact_replay:
  fixes x y : ℤ
  assumes 27 ≤ 11 ⋅ x + 13 ⋅ y
      and 11 ⋅ x + 13 ⋅ y ≤ 45
      and -10 ≤ 7 ⋅ x - 9 ⋅ y
      and 7 ⋅ x - 9 ⋅ y ≤ 4
  shows ⊥
using assms
by arith|} in
      check "arith needs the integer fallback" exact;
      check "the exact refutation ends the search" (not generated));
  run "finite integer intervals propagate their excluded endpoints" (fun () ->
      let alternatives first count = List.init count (fun offset ->
          "n = " ^ string_of_int (first + offset)) |> String.concat " ∨ " in
      let bounded = "lemma bounded:\n  fixes n : ℕ\n  shows n < 16 ⇒ " ^ alternatives 0 16 ^ "\nby omega" in
      within "all sixteen natural values" ~steps:10000 bounded;
      proves "negative and positive integer endpoints"
        ("lemma signed_interval:\n  fixes n : ℤ\n  shows -8 ≤ n ⇒ n < 8 ⇒ " ^ alternatives (-8) 16 ^ "\nby omega");
      refuses "omitting a possible endpoint remains false" ~message:"integer solution"
        ("lemma incomplete:\n  fixes n : ℕ\n  shows n < 16 ⇒ " ^ alternatives 0 15 ^ "\nby omega");
      let exhausted, _ = check_lemmas ~steps:1 bounded in
      check "forced propagation remains under the shared work control"
        (match exhausted with Error diagnostic -> diagnostic.exhausted | Ok _ -> false));
  run "a satisfiable abstraction of a product is said to be one" (fun () ->
      refuses "a product is an unknown of its own" ~message:"their linear abstraction, in which each product of unknowns is an unknown of its own, has an integer solution" {|lemma product:
  fixes x y z : ℕ
  shows x * y ≤ z
by omega|};
      refuses "a linear problem needs no abstraction" ~message:"): they have an integer solution" {|lemma linear:
  fixes x y : ℕ
  shows x ≤ y
by omega|});
  run "the hypotheses are the chained facts and the goal's premises" (fun () ->
      refuses "an assumption not cited" ~message:"found no contradiction" {|lemma uncited:
    fixes x y : ℕ
  assumes x ≤ y
    shows x ≤ y + 1
by omega|});
  run "the bound a law gives an atom, whose modulus is a closed atom, is read as a numeral" (fun () ->
      let words = {|open Sets.Finite.Dimension
open Data.Word.Order
open Data.Word.Ring
open Data.Word.Type
declare unsigned_less_modulus [algebra]
|} in
      refuses "the bound is the modulus, not one below" ~message:"omega: found no contradiction" (words ^ {|lemma too_small:
  fixes x : word 8
  shows unsigned x < 255
by omega|}));
  run "goals that do not follow are refused with a reason" (fun () ->
      refuses "unrelated" ~message:"found no contradiction among 1 linear fact (1 + b ≤ a): they have an integer solution" {|lemma wrong:
  fixes a b : ℕ
  shows a ≤ b
by omega|};
      refuses "off by one" ~message:"found no contradiction" {|lemma wrong:
  fixes x y : ℕ
  shows x < y ⇒ x + 2 ≤ y
by omega|};
      refuses "wrapping" ~message:"found no contradiction" {|lemma wrong:
  fixes x : ℕ
  shows x < 2 ^ 32 ⇒ (x + 5) mod 2 ^ 32 ≥ x
by omega|};
      refuses "residue" ~message:"found no contradiction" {|lemma wrong:
  fixes n : ℕ
  shows n mod 4 = 3 ⇒ (n + 1) mod 4 = 3
by omega|};
      refuses "parity" ~message:"found no contradiction" {|lemma wrong:
  fixes x y : ℤ
  shows 2 ⋅ x + 4 ⋅ y = 6 ⇒ x = 1
by omega|};
      refuses "truncation" ~message:"found no contradiction" {|lemma wrong:
  fixes a b : ℕ
  shows (a - b) + b = a
by omega|};
      refuses "minimum" ~message:"found no contradiction" {|lemma wrong:
  fixes a b : ℕ
  shows min a b = a
by omega|});
  run "goals outside the fragment are refused" (fun () ->
      refuses "rationals" ~message:"found no linear arithmetic among the goal and the chained facts" {|lemma dense:
  fixes x y : ℚ
  shows x < y ⇒ y < x + 1 ⇒ ⊥
by omega|};
      refuses "non-linear" ~message:"found no contradiction" {|lemma square:
  fixes x : ℤ
  shows 0 ≤ x ⋅ x
by omega|};
      refuses "a symbolic divisor" ~message:"found no contradiction" {|lemma symbolic:
  fixes n d : ℕ
  shows d ⋅ (n div d) ≤ n
by omega|};
      (* Read without its quantified hypothesis the goal has a solution,
         which says nothing of the goal: the refusal gives up instead. *)
      (match check_lemmas {|lemma quantified:
  fixes f : ℕ → ℕ
    and x : ℕ
  assumes ∀y. f y ≤ 1
    shows f x ≤ 1
using assms
by omega|} with
       | Error (diagnostic : Diagnostic.t), _ ->
           check ("a dropped hypothesis withholds solvability: " ^ diagnostic.message)
             (contains diagnostic.message "gave up on what the reading dropped"
              && not (contains diagnostic.message "integer solution"))
       | Ok _, _ -> check "a dropped hypothesis (accepted)" false);
      refuses "a function" ~message:"found no contradiction" {|lemma applied:
  fixes f : ℕ → ℕ
    and x : ℕ
  shows f x ≤ f (x + 1)
by omega|});
  run "divisors and coefficients beyond machine integers" (fun () ->
      (* Coefficients were once machine integers: a divisor above 2 ^ 39 was
         not read, and one above about 2 ^ 60 overflowed.  Now each is read
         as a numeral, and the replay multiplies coefficients of any size. *)
      List.iter (fun power ->
          proves (Printf.sprintf "remainder by 2 ^ %d" power)
            (Printf.sprintf {|lemma large:
  fixes n : ℕ
  shows n mod 2 ^ %d ≤ n
by omega|} power))
        [ 39; 40; 60; 61; 64; 100 ];
      proves "a refutation with coefficients beyond 2 ^ 60" {|lemma crossed:
  fixes x y : ℤ
  shows 2 ^ 60 ⋅ x + (2 ^ 60 + 1) ⋅ y = 1 ⇒ x - y = 3 ⇒ ⊥
by omega|};
      refuses "a solvable equation with large coefficients" ~message:"they have an integer solution" {|lemma solvable:
  fixes x y : ℤ
  shows 2 ^ 60 ⋅ x + (2 ^ 60 + 1) ⋅ y = 1 ⇒ ⊥
by omega|});
  run "the search is charged deterministically and bounded by the budget" (fun () ->
      within "chain" ~steps:5_000 {|lemma chain:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℕ
  shows x1 < x2 ⇒ x2 < x3 ⇒ x3 < x4 ⇒ x4 < x5 ⇒ x5 < x6 ⇒ x6 < x7 ⇒ x7 < x8 ⇒ x8 < x9 ⇒ x9 < x10 ⇒ x1 + 9 ≤ x10
by omega|};
      within "difference" ~steps:10_000 {|lemma difference:
  fixes a b c d : ℕ
  shows (a - b) + (c - d) ≤ a + c
by omega|};
      let body = {|lemma wide:
  fixes x : ℕ
  shows x < 2 ^ 32 ⇒ (x + 5) mod 2 ^ 32 = x + 5 ∨ (x + 5) mod 2 ^ 32 + 2 ^ 32 = x + 5
by omega|} in
      let outcome steps =
        match check_lemmas ~steps body with
        | Ok _, used -> "proved after " ^ string_of_int used
        | Error (diagnostic : Diagnostic.t), _ -> (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message
        | exception Search_control.Resource_limit {message; _} -> "exhausted: " ^ message in
      check ("a tiny budget is exhausted, not refused: " ^ outcome 20)
        (String.starts_with ~prefix:"proof.resource: " (outcome 20));
      check ("the proof fits the default budget: " ^ outcome 1_000_000)
        (String.starts_with ~prefix:"proved after " (outcome 1_000_000)));
  run "ten variables and thirty constraints" (fun () ->
      (* Thirty inequalities [a ⋅ x ≤ c ⋅ x + k] over ten unknowns with small
         coefficients, and a goal that is a nonnegative combination of
         some of them: the simplex refutation combines them at once. *)
      let state = ref 4711 in
      let next bound = state := (!state * 1103515245 + 12345) land 0x3FFFFFFF; (!state lsr 8) mod bound in
      let variables = 10 in
      let side () =
        let terms = List.filter_map (fun v -> match next 4 with 0 -> None | a -> Some (a, v)) (List.init variables Fun.id) in
        (terms, next 6) in
      let show_terms terms =
        if List.is_empty terms then "0" else
          String.concat " + " (List.map (fun (a, v) -> Printf.sprintf "%d ⋅ x%d" a v) terms) in
      let constraints = List.init 30 (fun _ -> (side (), side ())) in
      let hypothesis ((left, k), (right, l)) =
        Printf.sprintf "%s ≤ %s + %d" (show_terms left) (show_terms right) (k + l) in
      let combine multiples =
        let sum pick =
          let sums = Array.make variables 0 in
          List.iter (fun (m, c) -> List.iter (fun (a, v) -> sums.(v) <- sums.(v) + m * a) (pick c)) multiples;
          List.filter_map (fun v -> if sums.(v) = 0 then None else Some (sums.(v), v)) (List.init variables Fun.id) in
        let constant = List.fold_left (fun s (m, (((_, k), (_, l)))) -> s + m * (k + l)) 0 multiples in
        Printf.sprintf "%s ≤ %s + %d" (show_terms (sum (fun ((l, _), _) -> l))) (show_terms (sum (fun (_, (r, _)) -> r))) constant in
      let chosen = List.filteri (fun i _ -> i mod 3 = 0) constraints in
      let goal = combine (List.map (fun c -> (1 + next 2, c)) chosen) in
      let names = String.concat " " (List.init variables (Printf.sprintf "x%d")) in
      let text = Printf.sprintf "lemma stress:\n  fixes %s : ℕ\n  shows %s ⇒ %s\nby omega"
          names (String.concat " ⇒ " (List.map hypothesis constraints)) goal in
      let started = Sys.time () in
      let result, used = check_lemmas text in
      check_ok "a goal that is a combination of thirty constraints" result;
      check (Printf.sprintf "it finishes quickly: %d steps, %.1f s of processor time" used (Sys.time () -. started))
        (used < 200_000));
  run "the entry for a driver returns a result and does not raise on a refusal" (fun () ->
      (* The goals are stated over the variables of a lemma of the fixture,
         and proved or refused by [Linear_arithmetic.omega_prove] itself, as a driver that
         rewrites a word goal to a statement about ℕ would call it. *)
      let checked = (success (check_document theory {|theory OmegaDriver where

open Arithmetic.Natural.Basic

lemma variables:
  fixes x y : ℕ
  shows x + y = y + x
by omega
|})).theory in
      let variables = match Theory.find_fact checked (Ident.of_string "OmegaDriver.variables") with
        | Some fact -> fst (Syntax.strip_forall (Kernel.conclusion (List.hd fact.theorems)))
        | None -> failwith "the driver's lemma is missing" in
      let syntax = Theory.syntax checked in
      let environment ?(steps = 1_000_000) () =
        { (Theory.algebra checked ~control:(Search_control.start { Search_control.default with max_steps = steps })
             ~show:(Printer.string_of_term (Printer.options syntax))) with ancestry = None } in
      let goal ?(premises = []) text =
        let parse text = Parser.parse_term syntax ~scope:(Theory.scope checked) ~fixed:variables text in
        let goal = Tactics.mk_goal ~bound:World.choice ~ctx:variables (parse text) in
        { goal with asl = List.map (fun premise -> ("premise", Conversion.assumption (parse premise))) premises } in
      (* From the goal's own assumptions, as a driver passes them. *)
      let prove environment (goal : Tactics.goal) = Linear_arithmetic.omega_prove environment (List.map snd goal.asl) goal in
      (match prove (environment ()) (goal "x + 1 ≤ y ⇒ x < y") with
       | Ok th ->
           check "the theorem proves the goal" (Kernel.alpha_equal (Kernel.conclusion th) (goal "x + 1 ≤ y ⇒ x < y").w);
           check "it has no hypotheses" (List.is_empty (Kernel.hypotheses th))
       | Error message -> check ("a valid goal is proved: " ^ message) false);
      (match prove (environment ()) (goal ~premises:[ "x + 2 ≤ y" ] "x < y") with
       | Ok th ->
           check "the goal's assumptions are its hypotheses"
             (match Kernel.hypotheses th with [ h ] -> Kernel.alpha_equal h (goal "x + 2 ≤ y").w | _ -> false)
       | Error message -> check ("a goal follows from its assumptions: " ^ message) false);
      (match prove (environment ()) (goal "x ≤ y") with
       | Ok _ -> check "a false goal is refused" false
       | Error message -> check ("the refusal names the method: " ^ message) (String.starts_with ~prefix:"omega: " message));
      (match Linear_arithmetic.omega_prove (environment ()) [] (goal ~premises:[ "x + 2 ≤ y" ] "x < y") with
       | Ok _ -> check "premises are not hypotheses unless given" false
       | Error message -> check ("no facts, no proof: " ^ message) (String.starts_with ~prefix:"omega: " message));
      check "an exhausted budget escapes as a resource limit"
        (match prove (environment ~steps:3 ()) (goal "x + 1 ≤ y ⇒ x < y") with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      (* Measure Fourier's refusal with a fresh law cache. An identical
         run with exactly that allowance reaches omega with no steps left;
         exhaustion there must bypass an ordinary tactic alternative. *)
      let fresh_environment ?steps () =
        { (environment ?steps ()) with established = Algebra_laws.cache () } in
      let refused = goal "x ≤ y" in
      let fourier = fresh_environment () in
      refused_listing "Fourier refuses the satisfiable input ordinarily" ~suffix:""
        (fun () -> Linear_arithmetic.arithmetic_tactic fourier [] refused);
      let steps = Search_control.used fourier.control in
      check "the Fourier refusal consumes search steps" (steps > 0);
      let exact = fresh_environment ~steps () in
      check "the exact allowance reaches the Fourier refusal"
        (match Linear_arithmetic.arithmetic_tactic exact [] refused with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} ->
             listing_of ~suffix:"" message && Search_control.used exact.control = steps);
      let fallback = ref false in
      let limited = fresh_environment ~steps () in
      let tactic = Tactics.orelse (Linear_arithmetic.arithmetic_method_tactic limited [])
          (fun goal -> fallback := true; Tactics.all_tac goal) in
      check "arith preserves exhaustion in its omega fallback"
        (match tactic refused with
         | _ -> false
         | exception Search_control.Resource_limit {message; _} ->
             message = "search step budget exhausted"
             && Search_control.used limited.control = steps);
      check "omega exhaustion does not select an alternative" (not !fallback);
      let measured ?(method_ = "arith") tactic suffix =
        let original = fresh_environment () and resolutions = ref 0 in
        let environment = {original with resolve = (fun ~scope ty ->
            incr resolutions; original.resolve ~scope ty)} in
        refused_listing "the measured satisfiable goal is refused ordinarily" ~method_ ~suffix
          (fun () -> tactic environment [] refused);
        !resolutions in
      let separate = measured Linear_arithmetic.arithmetic_tactic ""
                     + measured ~method_:"omega" Linear_arithmetic.omega_tactic ": they have an integer solution" in
      let shared = measured Linear_arithmetic.arithmetic_method_tactic
          ": they have an integer solution, by the omega test" in
      check (Printf.sprintf "fallback shares dictionary and carrier preparation (%d resolutions, separate attempts %d)" shared separate)
        (shared < separate));
  run "arith offers the goals it refuses to omega" (fun () ->
      refuses "omega's integer solution is the reason" ~message:"): they have an integer solution, by the omega test" {|lemma wrong:
  fixes a b : ℕ
  shows a ≤ b
by arith|};
      refuses "arith's reason stands where omega does not decide" ~message:"arith: found no contradiction" {|lemma dense:
  fixes x y : ℚ
  shows x < y ⇒ y < x + 1 ⇒ ⊥
by arith|};
      (* The refusal says what each method found, not arith's alone. *)
      let result, _ = check_lemmas {|lemma dense:
  fixes x y : ℚ
  shows x < y ⇒ y < x + 1 ⇒ ⊥
by arith|} in
      match result with
      | Error (diagnostic : Diagnostic.t) ->
          check ("both methods' reasons are given: " ^ diagnostic.message)
            (contains diagnostic.message "arith: found no contradiction"
             && contains diagnostic.message "; the omega test, tried next, refused: ")
      | Ok _ -> check "the dense order has a point strictly between" false);
  run "shared preparation keeps dense and discrete carriers separate" (fun () ->
      refuses "a rational carrier does not become discrete in the fallback" ~message:"arith: found no contradiction" {|lemma rational:
  fixes r : ℚ
  shows 2 ⋅ r ≠ 1
by arith|};
      proves "an irrelevant rational hypothesis does not obstruct the integer fallback" {|lemma mixed:
  fixes x y : ℤ
    and r : ℚ
  assumes 2 ⋅ r = 1
  shows 27 ≤ 11 ⋅ x + 13 ⋅ y ⇒ 11 ⋅ x + 13 ⋅ y ≤ 45 ⇒ -10 ≤ 7 ⋅ x - 9 ⋅ y ⇒ 7 ⋅ x - 9 ⋅ y ≤ 4 ⇒ ⊥
using assms by arith|});
  run "a stale generated search is refused with its command, not replaced by a slower one" (fun () ->
      let holds = {|lemma holds:
  fixes x y : ℤ
  shows 27 ≤ 11 ⋅ x + 13 ⋅ y ⇒ 11 ⋅ x + 13 ⋅ y ≤ 45 ⇒ -10 ≤ 7 ⋅ x - 9 ⋅ y ⇒ 7 ⋅ x - 9 ⋅ y ≤ 4 ⇒ ⊥
by omega|} in
      proves "the current export proves it" holds;
      let recorded = Option.value ~default:[] (List.assoc_opt "integers" Graded_solvers.Export_equations.tables) in
      let table = Native_search.equation_digests (Theory.constant_equations theory)
          (Theory.parse_term theory "λn:ℕ. n + 1") in
      check "the term reaches constants with equations" (table <> []);
      Fun.protect ~finally:(fun () -> Native_search.record ~export:"integers" recorded) (fun () ->
          Native_search.record ~export:"integers" (List.map (fun (name, _) -> name, String.make 64 '0') table);
          refuses "omega names the command" ~message:"make regenerate-exports EXPORT=integers" holds;
          refuses "so does arith, whose fallback it is" ~message:"make regenerate-exports EXPORT=integers"
            (String.concat "arith" [String.sub holds 0 (String.length holds - 5); ""])));
  finish ()
