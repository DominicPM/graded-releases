(** Quotation of ordered-carrier arithmetic into the SMT engine's term table
    is faithful: each arithmetic or Boolean position denotes exactly its
    kernel term, numerals are read only as their carrier writes them, a
    quotient of numerals in lowest terms at the rationals as the fraction it
    names, and a second carrier of the same kind stays uninterpreted. A
    universal fact's matrix is quoted over bound nodes, whose positions have
    no terms, and its atom stands for the closed proposition. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Algebra.Ring.Absolute"; "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Discrete";
     "Arithmetic.Integer.Division"; "Arithmetic.Integer.Order"; "Arithmetic.Rational.Basic";
     "Arithmetic.Rational.Order"; "Order.Linear"] end)

let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Algebra.Ring.Absolute"; "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Division";
     "Arithmetic.Integer.Order"; "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"]
let syntax = Theory.syntax theory
let signature = Theory.signature theory
let parse text = Parser.parse_term syntax ~scope:(Theory.scope theory) text
let control () = Search_control.start {Search_control.default with max_steps = 1_000_000}
let environment () =
  Theory.algebra theory ~control:(control ()) ~show:(Printer.string_of_term (Printer.options syntax))

let quotation terms =
  let environment = environment () in
  let context = Kernel.free_variables_of_list terms in
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier environment ~context ~bound:World.intuitionistic ty) in
  let quotation = Smt_terms.create ~control:(control ()) ~signature ~carrier () in
  quotation, List.map (Smt_terms.quote quotation) terms

let node quotation position =
  Smt_terms.node quotation position

let () =
  run "rational comparisons and sums quote to arithmetic nodes at Real" (fun () ->
      let atoms = List.map parse ["(x : ℚ) + 1 ≤ y"; "(0 : ℚ) < x - y"] in
      let quotation, positions = quotation atoms in
      let first = node quotation (List.nth positions 0) and second = node quotation (List.nth positions 1) in
      check "≤ is LessEqual at Boolean" (first.Table.operator = Operator.LessEqual && first.sort = Sort.Boolean);
      check "< is Less" (second.Table.operator = Operator.Less);
      let sum = node quotation (Graded_rational.natural_index (List.hd first.arguments) |> Option.get) in
      check "the sum is Add at Real" (sum.Table.operator = Operator.Add && sum.sort = Sort.Real));
  run "every arithmetic and Boolean position denotes its kernel term" (fun () ->
      let atoms = List.map parse ["(x : ℚ) + 1 ≤ y ∧ ¬((0 : ℚ) < x - y)"; "(2 : ℚ) ⋅ x = -y"; "(x : ℚ) ≤ 14 / 5"] in
      let quotation, _ = quotation atoms in
      let term = Smt_terms.term quotation in
      let denoted = ref [] in
      for position = 2 to Smt_terms.size quotation - 1 do
        let n = node quotation position in
        match n.Table.operator with
        | Operator.Constant _ | Operator.Function _ -> ()
        | operator ->
            denoted := operator :: !denoted;
            check (Printf.sprintf "position %d denotes its term" position)
              (Kernel.alpha_equal (Smt_terms.denote quotation term n) (term position))
      done;
      check "every operator of the atoms was quoted and denoted"
        (List.for_all (fun operator -> List.mem operator !denoted)
           [Operator.And; Operator.Not; Operator.Equal; Operator.LessEqual; Operator.Less; Operator.Add; Operator.Subtract; Operator.Multiply; Operator.Negate]));
  run "a numeral the carrier writes is a numeral node" (fun () ->
      let quotation, positions = quotation [parse "(x : ℚ) ≤ 3"] in
      let comparison = node quotation (List.hd positions) in
      let three = node quotation (Option.get (Graded_rational.natural_index (List.nth comparison.Table.arguments 1))) in
      check "3 is a numeral" (match three.Table.operator with Operator.Numeral _ -> true | _ -> false));
  run "a quotient of numerals in lowest terms is a fraction node, and no other spelling" (fun () ->
      let bound text =
        let quotation, positions = quotation [parse text] in
        let comparison = node quotation (List.hd positions) in
        (node quotation (Option.get (Graded_rational.natural_index (List.nth comparison.Table.arguments 1))))
          .Table.operator in
      let fourteen_fifths = Graded_rational.divide (Graded_rational.from_integer (Z.of_int 14))
          (Graded_rational.from_integer (Z.of_int 5)) in
      check "14 / 5 is the numeral 14/5"
        (match bound "(x : ℚ) ≤ 14 / 5" with
         | Operator.Numeral value -> Graded_rational.equal value fourteen_fifths
         | _ -> false);
      List.iter (fun text ->
          check (text ^ " is not a numeral")
            (match bound text with Operator.Numeral _ -> false | _ -> true))
        ["(x : ℚ) ≤ 2 / 4"; "(x : ℚ) ≤ 2⁻¹"; "(x : ℚ) ≤ 0 / 5"; "(x : ℚ) ≤ 3 / 1"]);
  run "integer quotients, remainders and absolute values quote to their operators" (fun () ->
      let atoms = List.map parse ["(x : ℤ) div 3 ≤ x mod 3"; "|(x : ℤ)| ≤ 2"] in
      let quotation, positions = quotation atoms in
      let argument position k = node quotation
          (Option.get (Graded_rational.natural_index (List.nth (node quotation position).Table.arguments k))) in
      let first = List.nth positions 0 and second = List.nth positions 1 in
      check "div is IntegerDivide at Integer"
        ((argument first 0).Table.operator = Operator.IntegerDivide && (argument first 0).Table.sort = Sort.Integer);
      check "mod is Modulo" ((argument first 1).Table.operator = Operator.Modulo);
      check "|x| is Absolute" ((argument second 0).Table.operator = Operator.Absolute);
      let term = Smt_terms.term quotation in
      for position = 2 to Smt_terms.size quotation - 1 do
        let n = node quotation position in
        match n.Table.operator with
        | Operator.Constant _ | Operator.Function _ -> ()
        | _ -> check (Printf.sprintf "position %d denotes its term" position)
                 (Kernel.alpha_equal (Smt_terms.denote quotation term n) (term position))
      done);
  run "without a carrier reader no type is arithmetic" (fun () ->
      let atom = parse "(x : ℚ) ≤ y" in
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let position = Smt_terms.quote quotation atom in
      check "the comparison is an uninterpreted function"
        (match (node quotation position).Table.operator with Operator.Function _ -> true | _ -> false));
  run "a universal fact quotes its matrix over bound nodes, which have no terms" (fun () ->
      let fact = parse "∀x : α. (f : α → α) (f x) = x" in
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let atom = match Smt_terms.quote_fact quotation ~avoid:[] ~instances:0 fact with
        | Ok atom -> atom
        | Error reason -> failwith reason in
      check "the atom is the fact's Quantifier node"
        ((node quotation atom).Table.operator = Operator.Quantifier (Graded_rational.natural_of_small 0));
      check "the atom stands for the closed proposition"
        (Kernel.alpha_equal (Smt_terms.term quotation atom) fact);
      check "the fact's proposition is its atom" (Smt_terms.quote quotation fact = atom);
      let problem = Smt_terms.problem quotation [atom] in
      (match problem.facts with
       | [fact] ->
           let matrix = Option.get (Graded_rational.natural_index fact.matrix) in
           check "the fact has one bound variable" (List.length fact.sorts = 1);
           check "the matrix lies under a binder" (Smt_terms.under_binder quotation matrix);
           refused_with "the matrix has no term" "smt: a position under a binder has no term"
             (fun () -> Smt_terms.term quotation matrix)
       | _ -> failwith "expected one fact");
      let ground = Smt_terms.quote quotation (parse "(f : α → α) (f a)") in
      check "a ground term is not under a binder" (not (Smt_terms.under_binder quotation ground)));
  run "a fact whose bound variable is applied is refused before anything is interned" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let size = Smt_terms.size quotation in
      (match Smt_terms.quote_fact quotation ~avoid:[] ~instances:0 (parse "∀g : α → prop. g a") with
       | Error reason -> check_eq "the reason" ~show:Fun.id "a bound variable is applied" reason
       | Ok _ -> failwith "the fact was quoted");
      check_eq "the table" ~show:string_of_int size (Smt_terms.size quotation));
  finish ()
