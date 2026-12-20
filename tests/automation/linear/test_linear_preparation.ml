(** Exact HOL arithmetic quotation for generated combined certificates. *)
open Graded
open Check
module F = Linear_form
module I = Big_integer

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Order.Linear"] end)

let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"]
let syntax = Theory.syntax theory
let parse = Parser.parse_term syntax ~scope:(Theory.scope theory)
let context atoms = Kernel.free_variables_of_list atoms
let environment ?control () =
  let control = Option.value ~default:(Search_control.start Search_control.default) control in
  Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax))
let atoms () = [parse "(0 : ℚ) < x"; parse "(x : ℚ) ≤ 0"]
let prepare ?env indexed =
  let env = Option.value ~default:(environment ()) env in
  let terms = List.map snd indexed in
  match Linear_arithmetic.prepare_atoms env ~context:(context terms)
      ~bound:World.intuitionistic indexed with
  | Ok prepared -> prepared
  | Error refusal -> failwith (Linear_arithmetic.refusal_reason refusal)
let limits : Linear_weights.limits = {
  max_inputs = 16; max_variables = 16; max_terms = 64; max_weights = 16;
  max_bits = 128; max_intermediate_bits = 257}
let positive atom : Linear_arithmetic.indexed_literal = {positive = true; atom}
let contradiction_clause atoms =
  List.map (fun atom -> {Clause.sign = false; atom}) atoms
let reconstruct prepared atoms =
  Linear_arithmetic.reconstruct_weights ~limits prepared
    ~clause:(contradiction_clause atoms)
    [Graded_rational.one, positive 5; Graded_rational.one, positive 1]
let refused action = match action () with Error _ -> true | Ok _ -> false
let invalid action = match action () with
  | _ -> false
  | exception Linear_weights.Invalid_certificate _ -> true

let () =
  run "quotation preserves explicit global IDs, exact sparse forms and source facts" (fun () ->
      let atoms = atoms () in
      let prepared = prepare [5, List.nth atoms 0; 1, List.nth atoms 1] in
      check "one shared HOL unknown is numbered" (Linear_arithmetic.prepared_variables prepared = 1);
      check "the sparse unknown map retains the exact HOL term for combination"
        (match Linear_arithmetic.prepared_unknowns prepared with
         | [0, unknown] -> Kernel.alpha_equal unknown (parse "(x : ℚ)")
         | _ -> false);
      let constraints = Linear_arithmetic.prepared_constraints prepared in
      check "the caller's non-contiguous global order is unchanged"
        (List.map fst constraints = [5; 1]);
      let first = snd (List.nth constraints 0) and second = snd (List.nth constraints 1) in
      let variable = F.Variable.of_int 0 in
      check "the strict lower bound uses the first sparse variable exactly"
        (first.strict && I.equal (F.coefficient variable first.form) I.one && I.equal first.form.constant I.zero);
      check "the non-strict upper bound uses the same variable with opposite coefficient"
        (not second.strict && I.equal (F.coefficient variable second.form) (I.of_int (-1)) &&
         I.equal second.form.constant I.zero);
      check "global lookup recovers only the exact HOL atoms"
        (Option.exists (Kernel.alpha_equal (List.nth atoms 0)) (Linear_arithmetic.prepared_atom prepared 5) &&
         Option.is_none (Linear_arithmetic.prepared_atom prepared 0));
      let facts = Linear_arithmetic.prepared_facts prepared in
      check "source facts retain IDs, conclusions and their explicit assumptions"
        (List.map fst facts = [5; 1] && List.for_all2 (fun (_, fact) atom ->
             Kernel.alpha_equal (Kernel.conclusion fact) atom &&
             List.exists (Kernel.alpha_equal atom) (Kernel.hypotheses fact)) facts atoms));
  run "unsupported atoms, carriers and unstable maps are refused before search" (fun () ->
      let env = environment () and atoms = atoms () in
      check "a proposition is not silently treated as arithmetic"
        (refused (fun () -> Linear_arithmetic.prepare_atoms env
             ~context:[Kernel.make_variable ("p", Kernel.prop_type)] ~bound:World.intuitionistic
             [0, Kernel.make_variable ("p", Kernel.prop_type)]));
      let equality = parse "(x : ℚ) = x" in
      check "an equality is not collapsed into one directed constraint"
        (refused (fun () -> Linear_arithmetic.prepare_atoms env ~context:(context [equality])
             ~bound:World.intuitionistic [0, equality]));
      let missing = {env with resolve = (fun ~scope:_ _ -> None)} in
      check "a carrier without its resolved arithmetic interface is refused"
        (refused (fun () -> Linear_arithmetic.prepare_atoms missing ~context:(context atoms)
             ~bound:World.intuitionistic [0, List.hd atoms]));
      check "duplicate global IDs are refused"
        (refused (fun () -> Linear_arithmetic.prepare_atoms env ~context:(context atoms)
             ~bound:World.intuitionistic [2, List.nth atoms 0; 2, List.nth atoms 1]));
      check "alpha-identical atoms cannot acquire two global meanings"
        (refused (fun () -> Linear_arithmetic.prepare_atoms env ~context:(context atoms)
             ~bound:World.intuitionistic [2, List.hd atoms; 3, List.hd atoms])));
  run "generated weights reconstruct only their exact checked conflict clause" (fun () ->
      let atoms = atoms () and env = environment () in
      let prepared = prepare ~env [5, List.nth atoms 0; 1, List.nth atoms 1] in
      let theorem = reconstruct prepared atoms in
      check "replay proves only falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "both exact negated-clause assumptions remain visible"
        (List.length (Kernel.hypotheses theorem) = 2 && List.for_all (fun atom ->
             List.exists (Kernel.alpha_equal atom) (Kernel.hypotheses theorem)) atoms);
      check "the receiving nominal signature and constructive grade certify the result"
        (Kernel.Signature.admits env.signature theorem && Kernel.grade theorem = World.intuitionistic);
      check "an unknown generated atom is rejected"
        (invalid (fun () -> Linear_arithmetic.reconstruct_weights ~limits prepared
             ~clause:(contradiction_clause atoms)
             [Graded_rational.one, positive 9; Graded_rational.one, positive 1]));
      check "weights cannot be replayed against an unrelated clause"
        (invalid (fun () -> Linear_arithmetic.reconstruct_weights ~limits prepared
             ~clause:[{Clause.sign = true; atom = List.hd atoms}]
             [Graded_rational.one, positive 5]));
      let at_most = parse "(x : ℚ) ≤ 0" and below = parse "(x : ℚ) < 0" in
      let complemented = prepare ~env [8, at_most; 3, below] in
      let negative : Linear_arithmetic.indexed_literal = {positive = false; atom = 8} in
      let complement_clause = [{Clause.sign = true; atom = at_most};
                               {Clause.sign = false; atom = below}] in
      let complement_proof = Linear_arithmetic.reconstruct_weights ~limits complemented
          ~clause:complement_clause
          [Graded_rational.one, negative; Graded_rational.one, positive 3] in
      check "negative generated literals replay through the checked order complement"
        (Kernel.alpha_equal (Kernel.conclusion complement_proof) Syntax.falsity_term &&
         List.length (Kernel.hypotheses complement_proof) = 2));
  run "preparation and replay use separate lexical callback guards" (fun () ->
      let armed = ref false in
      let marker = Failure "linear preparation callback marker" in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !armed then raise marker else false)} in
      let env = environment ~control () and atoms = atoms () in
      armed := true;
      check "a preparation callback fault keeps its exact identity"
        (match Linear_arithmetic.prepare_atoms env ~context:(context atoms)
                 ~bound:World.intuitionistic [5, List.nth atoms 0; 1, List.nth atoms 1] with
         | _ -> false | exception error -> error == marker);
      armed := false;
      let prepared = prepare ~env [5, List.nth atoms 0; 1, List.nth atoms 1] in
      armed := true;
      check "a replay callback fault keeps its exact identity"
        (match reconstruct prepared atoms with _ -> false | exception error -> error == marker);
      armed := false;
      let theorem = reconstruct prepared atoms in
      check "guard cleanup leaves the same preparation independently replayable"
        (Kernel.Signature.admits env.signature theorem));
  finish ()
