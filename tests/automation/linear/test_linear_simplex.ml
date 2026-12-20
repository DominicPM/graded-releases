(** Actual monitored generated LRA proposals remain passive until owner kernel replay. *)
open Graded
open Check
module N = Linear_lra_backend
module S = Linear_simplex.Make (N)
module F = Linear_form
module I = Big_integer
module C = Linear_certificate

let limits : Linear_simplex.limits = {
  weights = {max_inputs = 8; max_variables = 4; max_terms = 64; max_weights = 8;
             max_bits = 128; max_intermediate_bits = 257};
  fuel = 20; max_tableau_variables = 16; max_fill_terms = 128}
let control () = Search_control.start Search_control.default
let n = Graded_rational.natural_of_index
let q value = Graded_rational.from_integer (Z.of_int value)
let input ?(strict = false) coefficient : F.constraint_ =
  {form = F.make [F.Variable.of_int 0, I.of_int coefficient] I.zero; strict}
let inputs () = [|input ~strict:true 1; input (-1)|]
let result ?(clause = [N.Negative (n 0); N.Negative (n 1)]) weights =
  N.Logic.Propositional.CNF.Verdict.Conflict (clause, weights)
let weights () = [q 1, N.Positive (n 0); q 1, N.Positive (n 1)]
let stub ?(constructed = ref 0) respond ~control ~limits =
  let module Backend = struct
    include N
    module Arrays = struct
      let of_list values = incr constructed; N.Arrays.of_list values
    end
    let propose_rational fuel variables atoms trail =
      Solver_control.step ();
      respond fuel variables atoms trail
  end in
  let module Adapter = Linear_simplex.Make (Backend) in
  Adapter.proposal ~control ~limits
let invoke ?(limits = limits) respond =
  stub respond ~control:(control ()) ~limits ~variables:1 ~inputs:(inputs ())
let malformed action =
  check "malformed conflicts are explicit refusals"
    (match action () with _ -> false | exception Linear_weights.Invalid_certificate _ -> true)
let exhausted action =
  check "local capacity exhaustion is explicit"
    (match action () with _ -> false | exception Linear_weights.Beyond_allowance _ -> true)

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Order.Linear"] end)
let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"]
let syntax = Theory.syntax theory
let parse = Parser.parse_term syntax ~scope:(Theory.scope theory)

let rec conjunction = function
    | [] -> "⊤"
    | [term] -> term
    | terms ->
        let half = List.length terms / 2 in
        let first = List.filteri (fun index _ -> index < half) terms
        and second = List.filteri (fun index _ -> index >= half) terms in
        "(" ^ conjunction first ^ " ∧ " ^ conjunction second ^ ")"

let hard_source method_ =
  let lower = List.init 70 (fun index -> let i = index + 1 in
      Printf.sprintf "0 ≤ x + %d ⋅ y + z" (i * i))
  and upper = List.init 70 (fun index -> let j = index + 1 in
      Printf.sprintf "0 ≤ -x - %d ⋅ y - 2 ⋅ z" (j * j * j)) in
  "theory NativeLinearEnvelopes where\nopen Arithmetic.Rational.Basic\nopen Arithmetic.Rational.Order\n\n" ^
  "/// The simultaneous finite capacity envelopes exclude a positive reserve.\n" ^
  "lemma incompatible_envelopes:\n    fixes x y z : ℚ\n  assumes envelopes: " ^ conjunction (lower @ upper) ^
  "\n      and reserve: 1 ≤ z\n    shows ⊥\nusing envelopes reserve\nby " ^ method_ ^ "\n"

let dense_source method_ =
  let random = Random.State.make [|0x51cc|] in
  let names = [|"a"; "b"; "c"|] in
  let rows = List.init 29 (fun _ -> Array.init 3 (fun _ -> Random.State.int random 7 - 3)) in
  let balance = Array.init 3 (fun index -> -List.fold_left (fun sum row -> sum + row.(index)) 0 rows) in
  let rows = rows @ [balance] in
  let term name = function
    | 0 -> None
    | 1 -> Some name
    | -1 -> Some ("-" ^ name)
    | coefficient -> Some (Printf.sprintf "%d ⋅ %s" coefficient name) in
  let bounds = List.map (fun row ->
      let terms = Array.to_list (Array.mapi (fun index coefficient -> term names.(index) coefficient) row)
          |> List.filter_map Fun.id in
      "1 ≤ " ^ (if terms = [] then "0" else String.concat " + " terms)) rows in
  "theory NativeDenseResources where\nopen Arithmetic.Rational.Basic\nopen Arithmetic.Rational.Order\n\n" ^
  "/// Coupled affine service requirements cannot all hold.\n" ^
  "lemma incompatible_resources:\n    fixes a b c : ℚ\n  assumes resources: " ^ conjunction bounds ^
  "\n    shows ⊥\nusing resources\nby " ^ method_ ^ "\n"

let () =
  run "registered arithmetic replays generated weights and SMT proves dense elimination problems" (fun () ->
      List.iter (fun (method_, source, name, require_lra_replay) ->
          let replays = ref 0 and attempts = ref 0 in
          let control = Search_control.start {Search_control.default with trace = Some (fun event ->
              if event.Search_control.engine = "arith" && event.message = "trying bounded generated LRA proposal"
              then incr attempts;
              if event.Search_control.engine = "arith" && event.message = "generated LRA proposal replayed the original constraints"
              then incr replays)} in
          Search_control.quiet control;
          let checked = check_document ~control theory source in
          Printf.printf "generated LRA %s source: %d steps, %d attempts, %d replays\n%!"
            method_ (Search_control.used control) !attempts !replays;
          check_ok (method_ ^ " ordinary symbolic envelope contract") checked;
          if require_lra_replay then
            check "the arithmetic route really replayed a generated LRA candidate" (!replays > 0);
          match checked with
          | Error _ -> ()
          | Ok checked ->
              let theorems = (Theory.fact checked.theory (Ident.of_string name)).theorems in
              check "ordinary source produces one closed constructive theorem"
                (match theorems with [theorem] -> closed_constructive theorem &&
                    Kernel.Signature.admits (Theory.signature checked.theory) theorem | _ -> false);
              Printf.printf "generated LRA %s envelope source work: %d steps\n%!" method_ (Search_control.used control))
        ["arith", hard_source "arith", "incompatible_envelopes", true;
         "smt", dense_source "smt", "incompatible_resources", false]);
  run "actual emitted simplex weights prove an ordinary two-variable rational goal" (fun () ->
      let control = control () in
      let env = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
      let target = Tactics.mk_goal ~bound:World.intuitionistic
          (parse "∀x y : ℚ. 2 ⋅ x + y < 3 ⇒ 4 ≤ 2 ⋅ x + y ⇒ ⊥") in
      let candidates = ref 0 in
      let proposal ~variables ~inputs =
        let candidate = S.proposal ~control ~limits ~variables ~inputs in
        if Option.is_some candidate then incr candidates;
        candidate in
      let theorem = match Linear_arithmetic.arithmetic_proposal_tactic proposal env [] target with
        | [], justify -> justify [] | _ -> failwith "generated LRA proposal left an obligation" in
      check "the actual generated LRA Conflict was accepted, not a Fourier fallback" (!candidates = 1);
      check "the exact ordinary goal is certified without extra authority"
        (Kernel.hypotheses theorem = [] && Kernel.context theorem = [] &&
         Kernel.grade theorem = World.intuitionistic && Kernel.alpha_equal target.w (Kernel.conclusion theorem) &&
         Kernel.Signature.admits env.signature theorem);
      let false_target = Tactics.mk_goal ~bound:World.intuitionistic (parse "∀x : ℚ. 0 < x ⇒ ⊥") in
      refused_reporting "a generated LRA feasible answer cannot prove a missing-bound goal"
        "arith: found no contradiction among 1 linear fact; ℚ has no law Prelude.Order.less x y ⇔"
        (fun () -> Linear_arithmetic.arithmetic_proposal_tactic
           (S.proposal ~control ~limits) env [] false_target));
  run "parallel-row lifting replays an ordinary strict resource contradiction" (fun () ->
      let request = control () in
      let env = Theory.algebra theory ~control:request ~show:(Printer.string_of_term (Printer.options syntax)) in
      let target = Tactics.mk_goal ~bound:World.intuitionistic
          (parse "∀x y : ℚ. 0 ≤ x + y ⇒ x + y ≤ 20 ⇒ 2 ≤ x + y ⇒ 3 < x + y ⇒ x + y ≤ 3 ⇒ ⊥") in
      let originals = ref 0 and retained = ref 0 and candidates = ref 0 in
      let proposal ~variables ~inputs =
        originals := Array.length inputs;
        let candidate = stub (fun fuel variables atoms trail ->
            retained := List.length (N.Arrays.to_list atoms);
            N.propose_rational fuel variables atoms trail) ~control:request
            ~limits:{limits with max_tableau_variables = 4; max_fill_terms = 8} ~variables ~inputs in
        if Option.is_some candidate then incr candidates;
        candidate in
      let theorem = match Linear_arithmetic.arithmetic_proposal_tactic proposal env [] target with
        | [], justify -> justify [] | _ -> failwith "parallel resource proposal left an obligation" in
      check "the reduced strict conflict really came from generated LRA search"
        (!originals = 5 && !retained = 2 && !candidates = 1);
      check "lifted original hypotheses replay at the exact ordinary goal and signature"
        (closed_constructive theorem && Kernel.alpha_equal target.w (Kernel.conclusion theorem) &&
         Kernel.Signature.admits env.signature theorem));
  run "encoding preserves original signs bounds IDs and large exact coefficients" (fun () ->
      let big = I.of_natural (Big_natural.pow (Big_natural.of_int 2) 100) in
      let originals : F.constraint_ array =
        [|{form = F.make [F.Variable.of_int 0, big] (I.of_int (-2)); strict = true}; input (-1)|] in
      let seen = ref false in
      let proposed = stub (fun _ variables atoms trail ->
          seen := true;
          check "the exact variable count and positive original IDs arrive"
            (Graded_rational.natural_index variables = Some 1 &&
             List.map (function N.Positive value -> Graded_rational.natural_index value | N.Negative _ -> None) trail = [Some 0; Some 1]);
          let first = List.hd (N.Arrays.to_list atoms) in
          let variable, coefficient = List.hd first.form in
          check "large coefficients use the same negative generated LRA sign"
            (Graded_rational.natural_index variable = Some 0 &&
             Z.equal (Graded_rational.numerator coefficient) (Z.neg (Z.shift_left Z.one 100)));
          check "the original constant and strict bit are unchanged"
            (first.strict && Graded_rational.equal first.bound (q (-2)));
          N.Logic.Propositional.CNF.Verdict.Unknown) ~control:(control ()) ~limits ~variables:1 ~inputs:originals in
      check "the actual encoding was observed and a genuine Unknown remains passive" (!seen && Option.is_none proposed);
      let no_fuel = S.proposal ~control:(control ()) ~limits:{limits with fuel = 0}
          ~variables:1 ~inputs:(inputs ()) in
      check "generated LRA zero fuel is an ordinary unknown" (Option.is_none no_fuel));
  run "bad clauses IDs signs weights and conclusions never become misses" (fun () ->
      List.iter (fun response -> malformed (fun () -> invoke (fun _ _ _ _ -> response)))
        [result ~clause:[N.Positive (n 0)] (weights ());
         result ~clause:[N.Negative (n 2)] (weights ());
         result [q 1, N.Negative (n 0)];
         result [q 1, N.Positive (n 2)];
         result ~clause:[N.Negative (n 1)] (weights ());
         result [q (-1), N.Positive (n 0); q 1, N.Positive (n 1)];
         result [q 0, N.Positive (n 0)];
         result [q 1, N.Positive (n 0)]];
      exhausted (fun () -> invoke ~limits:{limits with weights = {limits.weights with max_weights = 1}}
          (fun _ _ _ _ -> result (weights ()))));
  run "tableau admission precedes construction and ignored models have no authority" (fun () ->
      let constructed = ref 0 in
      let proposed = stub ~constructed (fun _ _ _ _ -> N.Logic.Propositional.CNF.Verdict.Unknown) in
      exhausted (fun () -> proposed ~control:(control ()) ~limits:{limits with max_tableau_variables = 2}
          ~variables:1 ~inputs:(inputs ()));
      exhausted (fun () -> proposed ~control:(control ()) ~limits:{limits with max_fill_terms = 5}
          ~variables:1 ~inputs:(inputs ()));
      check "no generated LRA array was constructed before refusal" (!constructed = 0);
      check "a model is discarded without selecting a theorem"
        (Option.is_none (invoke (fun _ _ _ _ -> N.Logic.Propositional.CNF.Verdict.Consistent N.Unit))));
  run "caller faults cancellation and backend failures restore every scope" (fun () ->
      List.iter (fun marker ->
          check "foreign backend failures preserve their exact identity"
            (match invoke (fun _ _ _ _ -> raise marker) with
             | _ -> false | exception error -> error == marker))
        [Failure "generated LRA backend fault"; Invalid_argument "generated LRA backend fault"; Out_of_memory; Stack_overflow];
      List.iter (fun marker ->
          let armed = ref false in
          let control = Search_control.start {Search_control.default with cancelled = (fun () ->
              if !armed then raise marker else false)} in
          check "same-tag caller cap faults survive generated LRA and observation scopes"
            (match stub (fun _ _ _ _ -> armed := true; Solver_control.step (); N.Logic.Propositional.CNF.Verdict.Unknown)
                 ~control ~limits ~variables:1 ~inputs:(inputs ()) with
             | _ -> false | exception error -> error == marker))
        [Big_natural.Limit_exceeded; Graded_rational.Limit_exceeded; Failure "generated LRA poll fault"];
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      check "cancellation during a generated LRA attempt is not Unknown"
        (match stub (fun _ _ _ _ -> cancelled := true; Solver_control.step (); N.Logic.Propositional.CNF.Verdict.Unknown)
             ~control ~limits ~variables:1 ~inputs:(inputs ()) with
         | _ -> false | exception Search_control.Cancelled -> true);
      invalid_with "generated LRA work hook was cleared"
        "native solver: no work-control scope is installed"
        (fun () -> Solver_control.step ());
      check "the caller observation scope was cleared" (not (Work_budget.active ()));
      check "exact scalar limits were cleared"
        (Z.numbits (Graded_rational.numerator (Graded_rational.from_integer (Z.shift_left Z.one 300))) = 301));
  run "completed candidates retain neither requests generated LRA arrays nor unused inputs" (fun () ->
      let request = Weak.create 1 and native = Weak.create 1 and unused = Weak.create 1 in
      let make () =
        let payload = Bytes.make 65536 's' in
        Weak.set request 0 (Some payload);
        let extra = {F.form = F.make [F.Variable.of_int 1, I.of_int 37] I.one; strict = false} in
        Weak.set unused 0 (Some extra.form);
        let originals = Array.append (inputs ()) [|extra|] in
        let candidate = stub (fun _ _ atoms _ ->
            ignore (Sys.opaque_identity payload); Weak.set native 0 (Some atoms);
            result (weights ())) ~control:(control ()) ~limits ~variables:2 ~inputs:originals in
        Option.get candidate in
      let candidate = make () in
      Gc.full_major ();
      check "request callback payload collected without manual cache clearing" (Weak.get request 0 = None);
      check "generated LRA persistent array collected" (Weak.get native 0 = None);
      check "unused original form collected" (Weak.get unused 0 = None);
      check "selected numeric evidence remains usable" (F.false_constant candidate.C.fact));
  finish ()
