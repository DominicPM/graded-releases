(* The bitwise method's proofs, refusals and protocol.  It knows no type and no
   theory: its laws come from the [algebra] facts of the theory being checked
   and from the goal's assumptions, so each group of tests states, and
   proves, the laws of the type it tests at, as a library would. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Repetition"; "Algebra.Semiring";
     "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bit"; "Arithmetic.Natural.Bitwise";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Division";
     "Arithmetic.Natural.Parity"; "Arithmetic.Natural.Subtraction";
     "Data.Boolean.Basic"; "Data.Boolean.Bitwise"] end)

let theory = Fixture.theory

let rec entered label (span : Proof_trace.span) =
  span.label = label || List.exists (entered label) span.children

let header = {|open Arithmetic.Natural.Bit
open Arithmetic.Natural.Bitwise
open Data.Boolean.Basic
open Data.Boolean.Bitwise
|}

(* A theory of the given lemmas over the fixture. *)
let check_lemmas ?(header = header) ?control body =
  check_document ?control theory ("theory BitwiseExamples where\n" ^ header ^ body ^ "\n")

let refuses ?header name ~message body =
  match check_lemmas ?header body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:message diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

let proves ?header name body =
  match check_lemmas ?header body with
  | Ok _ -> ()
  | Error (diagnostic : Diagnostic.t) -> check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message) false

(* The public digitwise convention combines exactly [a + b] input positions,
   including high zero padding. Compute that specification independently of
   the library's recursive implementation, for every Boolean truth table. *)
let digitwise_reference table a b =
  let result = ref 0 in
  for position = 0 to a + b - 1 do
    let row = (((a lsr position) land 1) lsl 1) lor ((b lsr position) land 1) in
    if table land (1 lsl row) <> 0 then result := !result lor (1 lsl position)
  done;
  !result

let digitwise_inputs = [0, 0; 0, 1; 1, 0; 0, 3; 4, 0; 1, 1; 2, 3; 3, 2; 4, 2; 5, 8]

let digitwise_semantic_examples () =
  let boolean table row = if table land (1 lsl row) = 0 then "False" else "True" in
  List.init 16 (fun table ->
      let combiner = Printf.sprintf
          "(λp q : bool. if p then (if q then %s else %s) else (if q then %s else %s))"
          (boolean table 3) (boolean table 2) (boolean table 1) (boolean table 0) in
      List.map (fun (a, b) ->
          let expected = digitwise_reference table a b in
          let source = Printf.sprintf
              "digitwise %s %d %d = %d"
              combiner a b expected in
          table, a, b, expected, source) digitwise_inputs)
  |> List.concat

let message ?header body = match check_lemmas ?header body with
  | Error (diagnostic : Diagnostic.t) -> diagnostic.message
  | Ok _ -> "(accepted)"

(* The laws of a Boolean ring at a type, as a library states them: the name, the
   variables, the statement and its proof.  [zero] and [ones] are the
   constants of the type. *)
let ring_laws ~ty ~zero ~ones ~proof =
  let v names = Printf.sprintf "fixes %s : %s" names ty in
  [ "xor_assoc", v "a b c", "((a XOR b) XOR c) = (a XOR (b XOR c))", proof 3;
    "xor_comm", v "a b", "(a XOR b) = (b XOR a)", proof 2;
    "xor_zero", v "a", Printf.sprintf "(a XOR %s) = a" zero, proof 1;
    "xor_self", v "a", Printf.sprintf "(a XOR a) = %s" zero, proof 1;
    "and_assoc", v "a b c", "((a AND b) AND c) = (a AND (b AND c))", proof 3;
    "and_comm", v "a b", "(a AND b) = (b AND a)", proof 2;
    "and_self", v "a", "(a AND a) = a", proof 1;
    "and_ones", v "a", Printf.sprintf "(a AND %s) = a" ones, proof 1;
    "and_xor", v "a b c", "(a AND (b XOR c)) = ((a AND b) XOR (a AND c))", proof 3;
    "or_def", v "a b", "(a OR b) = ((a XOR b) XOR (a AND b))", proof 2;
    "not_def", v "a", Printf.sprintf "(NOT a) = (a XOR %s)" ones, proof 1 ]

let register ?(without = []) laws =
  String.concat "\n" (List.filter_map (fun (name, fixes, statement, proof) ->
      if List.mem name without then None
      else Some (Printf.sprintf "lemma %s [algebra]:\n  %s\n  shows %s\nby %s\n" name fixes statement proof)) laws)

(* The truth values, exhausted case by case. *)
let bool_laws ?without () =
  let proof n = "(" ^ String.concat "; " (List.filteri (fun i _ -> i < n) ["cases a"; "cases b"; "cases c"]) ^ ") auto" in
  register ?without (ring_laws ~ty:"bool" ~zero:"False" ~ones:"True" ~proof)

(* A type declared here, with the operations of two digits: [Low] is zero and
   [High] all ones. *)
let digit_type = {|data digit = Low | High

instance bit_not digit where
  fun bitwise_not : digit → digit where
    bitwise_not Low = High |
    bitwise_not High = Low
by truth

instance bit_and digit where
  fun bitwise_and : digit → digit → digit where
    bitwise_and Low y = Low |
    bitwise_and High y = y
by truth

instance bit_xor digit where
  fun bitwise_xor : digit → digit → digit where
    bitwise_xor Low y = y |
    bitwise_xor High y = NOT y
by truth

instance bit_or digit where
  fun bitwise_or : digit → digit → digit where
    bitwise_or Low y = y |
    bitwise_or High y = High
by truth
|}

let digit_laws ?without () =
  let proof n = "(" ^ String.concat "; " (List.filteri (fun i _ -> i < n) ["cases a"; "cases b"; "cases c"])
                ^ ") (auto simp: bit_not_digit.unfoldings bit_and_digit.unfoldings bit_xor_digit.unfoldings bit_or_digit.unfoldings)" in
  digit_type ^ "\n" ^ register ?without (ring_laws ~ty:"digit" ~zero:"Low" ~ones:"High" ~proof)

let () =
  run "digitwise preserves every finite-width Boolean combiner" (fun () ->
      let rec constructors n =
        if n = 0 then "Zero" else "Suc (" ^ constructors (n - 1) ^ ")" in
      let view_count = 1 + List.fold_left (fun largest (a, b) -> max largest (max a b))
          0 digitwise_inputs in
      let views = List.init view_count (fun n ->
          Printf.sprintf "lemma input_%d: shows (%d : ℕ) = %s\nby evaluate\n"
            n n (constructors n)) in
      let numeral_one = {|lemma input_numeral_one:
  shows (numeral Prelude.Num.One : ℕ) = Suc Zero
by evaluate
|} in
      let checked = (success (check_lemmas (String.concat "\n" views ^ numeral_one))).theory in
      let syntax = Theory.syntax checked in
      let snapshot = Theory.environment checked in
      let facts name = match Theory.find_fact checked (Ident.of_string name) with
        | Some fact -> fact.theorems | None -> [] in
      (* Only small input numerals need constructor views for the parity
         equations. Keep large padding values binary, and leave arithmetic
         to the proof-producing evaluator rather than the simplifier. *)
      let computation_rules =
        ["Data.Boolean.Basic.bool.case.simps"; "Data.Boolean.Basic.if_same";
         "Data.Boolean.Basic.negate_true"; "Data.Boolean.Basic.negate_false";
         "Arithmetic.Natural.Bit.bit_zero"; "Arithmetic.Natural.Bit.zero_bit";
         "Arithmetic.Natural.Parity.evenb.simps"; "BitwiseExamples.input_numeral_one"]
        @ List.init view_count (fun n -> Printf.sprintf "BitwiseExamples.input_%d" n) in
      let simplifier = Simp.addsimps (Simp.clear_simps snapshot.simplifier)
          (Simp.simp_rules Simp.basic_ss @ List.concat_map facts computation_rules) in
      (* The laws the views' evaluations established are those of the
         ancestry, as [evaluate] reads them. *)
      let environment () =
        { (Algebra_laws.with_ancestry (Theory.algebra checked ~control:(Search_control.start Search_control.default)
             ~show:(Printer.string_of_term (Printer.options syntax)))) with facts; simplifier } in
      (* [fold_conversion] applies the checked equations of an arbitrary recursive
         function and simplifies its Boolean conditions. Its binary arithmetic
         keeps high padding values compact. Every answer must reconstruct a
         theorem of the exact equality supplied by the independent oracle. *)
      let rec verify = function
        | [] -> ()
        | (table, a, b, expected, source) :: rest ->
            let label = Printf.sprintf "digitwise truth table %d at (%d, %d), expected %d"
                table a b expected in
            let proved =
              try
                let statement = Parser.parse_term syntax ~scope:(Theory.scope checked) source in
                let theorem = Tactics.prove ~bound:World.choice statement (fun goal ->
                    Tactics.conv_as "digitwise source equations"
                      (Evaluation.fold_conversion (environment ()) goal) goal) in
                check label (closed_constructive theorem && Kernel.alpha_equal (Kernel.conclusion theorem) statement);
                true
              with Refusal.Refused {reason = message; _} | Search_control.Resource_limit {message; _} ->
                check (label ^ ": " ^ message) false;
                false in
            if proved then verify rest in
      verify (digitwise_semantic_examples ()));
  run "positive bitwise decisions use generated search and kernel replay" (fun () ->
      let checked = (success (check_lemmas (bool_laws ()))).theory in
      let syntax = Theory.syntax checked in
      let target = Parser.parse_term syntax ~scope:(Theory.scope checked)
          "((a : bool) OR (b AND NOT a)) = (a OR b)" in
      let goal = Tactics.{ctx = Kernel.free_variables target; asl = [];
        ambient = []; w = target; bound = World.intuitionistic} in
      let control = Search_control.start Search_control.default in
      let environment = Theory.algebra checked ~control
          ~show:(Printer.string_of_term (Printer.options syntax)) in
      let result, report = Proof_trace.record ~level:Proof_trace.Spans
          ~max_nodes:256 Proof_trace.Method "generated bitwise route" (fun () ->
          Bitwise.prove environment goal) in
      (match result with
       | Ok (Ok theorem) ->
           check "the routed bitwise identity checks"
             (is_constructive theorem &&
              Kernel.alpha_equal (Kernel.conclusion theorem) target)
       | Ok (Error message) -> failwith message
       | Error (error, backtrace) ->
           Printexc.raise_with_backtrace error backtrace);
      check "the checked generated decision ran"
        (entered "bitwise generated decision" report.root);
      check "the generated answer was independently kernel reconstructed"
        (entered "bitwise kernel reconstruction" report.root));
  run "a false identity over the naturals is refused" (fun () ->
      refuses ~header "an identity that does not hold" ~message:"bitwise: the two sides differ: the left is x XOR (y XOR x AND y), the right is x AND y" {|
lemma false:
  fixes x y : ℕ
  shows (x OR y) = (x AND y)
by bitwise|});
  run "a law omitted from the goal's assumptions is unavailable" (fun () ->
      refuses "conjunction has no assumed laws" ~message:"bitwise: cannot establish (x AND y) AND z = x AND (y AND z) at this type" {|
lemma unassumed:
    fixes α : {zero, bit_and, bit_xor, bit_or, bit_not}
      and a : α
  assumes ∀x y z : α. ((x XOR y) XOR z) = (x XOR (y XOR z))
      and ∀x y : α. (x XOR y) = (y XOR x)
      and ∀x : α. (x XOR 0) = x
      and ∀x : α. (x XOR x) = 0
    shows (a AND a) = a
using assms by bitwise|});
  (* A type the library gives no laws for, so that a law the test leaves out is
     missing, as it is not at the truth values or the naturals, whose laws the
     library registers. *)
  run "a missing law refuses rather than proves" (fun () ->
      let laws_without name = digit_laws ~without:[ name ] () in
      let statement = "lemma law:\n  fixes a b c : digit\n  shows (a AND (b AND c)) = ((a AND b) AND c)\nby bitwise\n" in
      refuses "no idempotence of conjunction" ~message:"bitwise: cannot establish x AND x = x at this type"
        (laws_without "and_self" ^ statement);
      refuses "no self-cancelling of exclusive disjunction" ~message:"bitwise: cannot establish x XOR x = 0 at this type"
        (laws_without "xor_self" ^ statement);
      refuses "no distributivity" ~message:"bitwise: cannot establish x AND (y XOR z) = (x AND y) XOR (x AND z) at this type"
        (laws_without "and_xor" ^ statement);
      refuses "no associativity" ~message:"bitwise: cannot establish (x AND y) AND z = x AND (y AND z) at this type"
        (laws_without "and_assoc" ^ statement);
      refuses "no zero" ~message:"bitwise: no law x XOR c = x for a constant c is registered or assumed at this type"
        (laws_without "xor_zero" ^ statement);
      (* Without the definition of disjunction it is an atom, which an
         equation that needs its definition cannot use, and the refusal says
         so. *)
      let or_message = message (laws_without "or_def" ^ {|
lemma disjunction:
  fixes a b : digit
  shows (a OR b) = (b OR a)
by bitwise|}) in
      check ("disjunction is an atom without its definition: " ^ or_message)
        (String.starts_with ~prefix:"bitwise: the two sides differ: the left is a OR b, the right is b OR a" or_message
         && contains or_message "OR is an atom");
      let not_message = message (laws_without "not_def" ^ {|
lemma complement:
  fixes a : digit
  shows NOT (NOT a) = a
by bitwise|}) in
      check ("complement is an atom without its definition: " ^ not_message)
        (String.starts_with ~prefix:"bitwise: the two sides differ: the left is NOT NOT a, the right is a" not_message
         && contains not_message "NOT is an atom");
      let ones_message = message (laws_without "and_ones" ^ {|
lemma constant:
  fixes a : digit
  shows (a AND High) = a
by bitwise|}) in
      check ("without the all-ones law the constant is an atom: " ^ ones_message)
        (String.starts_with ~prefix:"bitwise: the two sides differ: the left is a AND High, the right is a" ones_message));
  run "a refusal prints both normal forms" (fun () ->
      let laws = bool_laws () in
      let differing body = message (laws ^ body) in
      check_eq "the normal forms of two differing sides" ~show:Fun.id
        "bitwise: the two sides differ: the left is a AND b, the right is a XOR (b XOR a AND b)"
        (differing {|
lemma wrong:
  fixes a b : bool
  shows (a AND b) = (a OR b)
by bitwise|});
      check_eq "the constants are those of the type" ~show:Fun.id
        "bitwise: the two sides differ: the left is False, the right is True"
        (differing {|
lemma constants:
  shows False = True
by bitwise|});
      check_eq "a complement adds the all-ones constant" ~show:Fun.id
        "bitwise: the two sides differ: the left is True XOR a, the right is a"
        (differing {|
lemma complement:
  fixes a : bool
  shows NOT a = a
by bitwise|});
      let atoms = differing {|
lemma other:
  fixes f : ℕ → bool and a : bool
  shows (f 0 AND a) = (a AND f (Suc 0))
by bitwise|} in
      check ("atoms are written as the goal writes them: " ^ atoms)
        (String.starts_with ~prefix:"bitwise: the two sides differ: the left is " atoms
         && contains atoms "f 0" && contains atoms "f (Suc 0)" && not (contains atoms "@c("));
      let long = differing {|
lemma large:
  fixes a b c d : bool
  shows ((a OR b) AND (c OR d)) = a
by bitwise|} in
      check ("a long normal form is cut short: " ^ long) (contains long "more monomials)"));
  run "goals of other shapes and types are refused" (fun () ->
      let laws = bool_laws () in
      refuses "a proposition is not a bitwise element" ~message:"bitwise: the goal is not an equation between bitwise expressions"
        (laws ^ {|
lemma conjunction:
  fixes a : bool
  shows a = a ∧ a = a
by bitwise|});
      refuses "a type without the operations" ~message:"bitwise: α has no bitwise conjunction and exclusive disjunction here"
        {|lemma plain:
  fixes α : {plus}
    and a b : α
  shows a + b = b + a
by bitwise|});
  run "the work of a proof is charged and bounded" (fun () ->
      let laws = bool_laws () in
      let body = laws ^ {|
lemma consensus:
  fixes a b c : bool
  shows ((a AND b) OR (NOT a AND c) OR (b AND c)) = ((a AND b) OR (NOT a AND c))
by bitwise|} in
      let outcome steps =
        let control = Search_control.start {Search_control.default with max_steps = steps} in
        match check_lemmas ~control body with
        | Ok _ -> "proved after " ^ string_of_int (Search_control.used control)
        | Error (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message
        | exception Search_control.Resource_limit {message; _} -> "exhausted: " ^ message in
      check ("a tiny budget is exhausted, not refused: " ^ outcome 5) (String.starts_with ~prefix:"proof.resource: " (outcome 5));
      check ("the proof fits the default budget: " ^ outcome 1_000_000) (String.starts_with ~prefix:"proved after " (outcome 1_000_000));
      let used = match int_of_string_opt (let o = outcome 1_000_000 in String.sub o 13 (String.length o - 13)) with
        | Some used -> used | None -> 0 in
      check ("the proof is charged for its work: " ^ string_of_int used) (used > 30 && used < 20_000));
  run "large expressions are normalised once per subterm" (fun () ->
      let laws = bool_laws () in
      let variable i = Printf.sprintf "v%d" i in
      (* A sum of adjacent products, some complemented: the left side
         nested to the left, the right side reversed, right-nested and
         with every product commuted. *)
      let term i = if i mod 3 = 0 then Printf.sprintf "NOT (%s AND %s)" (variable i) (variable (i + 1))
        else Printf.sprintf "(%s AND %s)" (variable i) (variable (i + 1)) in
      let flipped i = if i mod 3 = 0 then Printf.sprintf "NOT (%s AND %s)" (variable (i + 1)) (variable i)
        else Printf.sprintf "(%s AND %s)" (variable (i + 1)) (variable i) in
      let sides n =
        let indexes = List.init n Fun.id in
        let left = List.fold_left (fun acc i -> if String.equal acc "" then term i else Printf.sprintf "(%s XOR %s)" acc (term i)) "" indexes in
        let right = List.fold_right (fun i acc -> if String.equal acc "" then flipped i else Printf.sprintf "(%s XOR %s)" (flipped i) acc) indexes "" in
        (left, right) in
      let lemma n =
        let left, right = sides n in
        Printf.sprintf "lemma stress:\n  fixes %s : bool\n  shows %s = %s\nby bitwise\n"
          (String.concat " " (List.init (n + 1) variable)) left right in
      let work_of n =
        let result, steps = work (fun () -> check_lemmas (laws ^ lemma n)) in
        (match result with
         | Ok _ -> ()
         | Error (diagnostic : Diagnostic.t) -> check ("stress " ^ string_of_int n ^ ": " ^ diagnostic.message) false);
        steps in
      let baseline = snd (work (fun () -> check_lemmas laws)) in
      let small = work_of 10 - baseline and medium = work_of 20 - baseline and large = work_of 39 - baseline in
      (* 39 products over 40 variables: about 200 nodes *)
      check (Printf.sprintf "the work grows about linearly with the expression: %d, %d, %d" small medium large)
        (medium < 3 * small && large < 3 * medium);
      let deep = sides 39 |> fun (l, r) -> String.length l + String.length r in
      check "the expression is large" (deep > 1000));
  run "the normal form of a disjunction of many variables is bounded" (fun () ->
      let laws = bool_laws () in
      let variables n = List.init n (fun i -> Printf.sprintf "v%d" i) in
      let chain order = List.fold_right (fun v acc -> if String.equal acc "" then v else Printf.sprintf "(%s OR %s)" v acc) order "" in
      let lemma n = Printf.sprintf "lemma many:\n  fixes %s : bool\n  shows %s = %s\nby bitwise\n"
          (String.concat " " (variables n)) (chain (variables n)) (chain (List.rev (variables n))) in
      proves "eight variables have 255 monomials" (laws ^ lemma 8);
      refuses "ten variables have too many" ~message:"bitwise: the normal form has more than 512 monomials" (laws ^ lemma 10));
  finish ()
