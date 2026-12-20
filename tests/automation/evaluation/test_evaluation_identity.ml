(** An exact supplied arithmetic identity does not require a ring structure. *)
open Graded
open Check

let checked = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "EvaluationIdentity" {|theory EvaluationIdentity where
open import Arithmetic.Natural.Addition
import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Comparison

/// An exact successor law, independently of a full semiring law collection.
lemma successor_as_addition:
  fixes n : ℕ
  shows Suc n = n + 1
by (simp add: plus_nat.unfoldings one_nat.unfoldings)
|}

let theory = checked.theory
let fact name = (Option.get (Theory.find_fact theory (Ident.of_string name))).theorems
let supplied = List.concat_map fact [
    "EvaluationIdentity.successor_as_addition";
    "Prelude.Addition.zero_eq";
    "Prelude.Addition.one_eq";
    "Arithmetic.Natural.Basic.numeral_suc";
    "Arithmetic.Natural.Comparison.zero_less_numeral";
    "Arithmetic.Natural.Basic.numeral_sum";
    "Arithmetic.Natural.Basic.numeral_product"]
let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term
let fresh ?(cancelled = fun () -> false) laws =
  let control = Search_control.start {Search_control.default with cancelled} in
  let environment = Theory.algebra theory ~control ~show:(fun _ -> "arithmetic") in
  {environment with laws; simplifier = Simp.basic_ss;
                    established = Algebra_laws.cache (); ancestry = None}
let term = Theory.parse_term theory "Suc (2 : ℕ)"
let expected = Theory.parse_term theory "(3 : ℕ)"
let value environment =
  Evaluation.numeral_value (Option.get (Evaluation.numerals environment goal)) term

let () =
  run "an exact supplied successor identity is enough without semiring axioms" (fun () ->
      let environment = fresh supplied in
      let environment = {environment with show = (fun _ -> failwith "unexpected ring refusal display")} in
      let theorem = Option.get (value environment) in
      check "the conversion proves precisely the requested value"
        (Kernel.alpha_equal (Syntax.left_side (Kernel.conclusion theorem)) term
         && Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion theorem)) expected);
      check "the supplied law preserves nominal admission and its actual grade"
        (Kernel.Signature.admits environment.signature theorem && closed_constructive theorem);
      let numerals = Option.get (Evaluation.numerals environment goal) in
      let one = Evaluation.natural_machine_term numerals 1 in
      let view = Option.get (Evaluation.natural_view numerals one) in
      check "a numeral meets constructor patterns without a full ring structure"
        (closed_constructive view && Kernel.alpha_equal (Syntax.left_side (Kernel.conclusion view)) one));
  run "repeated constructor views reuse checked predecessor proofs" (fun () ->
      let environment = fresh supplied in
      let numerals = Option.get (Evaluation.numerals environment goal) in
      let term = Evaluation.natural_machine_term numerals 127 in
      let first = Option.get (Evaluation.natural_view numerals term) in
      let before = Search_control.used environment.control in
      Work_budget.with_limit ~steps:512 ~poll:ignore (fun () ->
          for _ = 1 to 100 do ignore (Option.get (Evaluation.natural_view numerals term)) done);
      check "cached constructor views retain the original exact kernel statement"
        (closed_constructive first && Kernel.Signature.admits environment.signature first
         && Kernel.alpha_equal (Syntax.left_side (Kernel.conclusion first)) term);
      check "every cached call still charges the shared caller control"
        (Search_control.used environment.control - before = 100);
      let buckets = Hashtbl.create 1024 in
      let rec collision number =
        let value = Evaluation.natural_machine_term numerals number in
        let index = Kernel.term_hash value land 1023 in
        match Hashtbl.find_opt buckets index with
        | Some other when not (Kernel.term_equal other value) -> other, value
        | _ -> Hashtbl.replace buckets index value; collision (number + 1) in
      let left, right = collision 0 in
      ignore (Evaluation.natural_view numerals left);
      ignore (Evaluation.natural_view numerals right);
      let restored = Option.get (Evaluation.natural_view numerals left) in
      check "a hash collision cannot substitute another numeral's predecessor"
        (Kernel.alpha_equal (Syntax.left_side (Kernel.conclusion restored)) left));
  run "constructor views remain local to their exact source world" (fun () ->
      let stronger = List.map (Kernel.lift World.classical) supplied in
      let permitted = fresh stronger in
      let high = Option.get (Evaluation.numerals permitted {goal with bound = World.classical}) in
      let term = Evaluation.natural_machine_term high 127 in
      let proof = Option.get (Evaluation.natural_view high term) in
      check "a permitted view retains the source evidence's actual grade" (Kernel.grade proof = World.classical);
      let refused = Option.get (Evaluation.numerals (fresh stronger) goal) in
      let same = Evaluation.natural_machine_term refused 127 in
      check "the cache comparison really exercises the same nominal numeral"
        (Kernel.term_equal term same);
      check "another numeral environment cannot borrow a stronger cached view"
        (Option.is_none (Evaluation.natural_view refused same)));
  run "cached views preserve caller cancellation and faults" (fun () ->
      (* A cached view charges one step and a control polls on every 64th
         charge, so as many repeated calls are sure to reach a poll. *)
      let raised call =
        let rec attempt remaining =
          if remaining = 0 then None
          else match call () with
            | _ -> attempt (remaining - 1)
            | exception error -> Some error in
        attempt 64 in
      let cancelled = ref false in
      let environment = fresh ~cancelled:(fun () -> !cancelled) supplied in
      let numerals = Option.get (Evaluation.numerals environment goal) in
      let term = Evaluation.natural_machine_term numerals 127 in
      ignore (Evaluation.natural_view numerals term);
      cancelled := true;
      check "cached constructor views observe cancellation"
        (raised (fun () -> Evaluation.natural_view numerals term) = Some Search_control.Cancelled);
      let fault = Failure "cached natural-view poll fault" and fail = ref false in
      let environment = fresh ~cancelled:(fun () -> if !fail then raise fault else false) supplied in
      let numerals = Option.get (Evaluation.numerals environment goal) in
      let term = Evaluation.natural_machine_term numerals 127 in
      ignore (Evaluation.natural_view numerals term);
      fail := true;
      check "cached poll failure keeps its exact identity"
        (match raised (fun () -> Evaluation.natural_view numerals term) with
         | Some error -> error == fault
         | None -> false));
  run "the exact-law path still needs evidence within the caller's world" (fun () ->
      let successor = List.hd supplied and remaining = List.tl supplied in
      check "removing the only successor identity cannot invent a ring"
        (Option.is_none (value (fresh remaining)));
      let excluded = Option.get (Kernel.axiom Kernel.Signature.initial "excluded_middle") in
      let stronger = Logic.right_conjunct (Logic.conj excluded successor) in
      check "an exact but stronger identity cannot be used at I"
        (Option.is_none (value (fresh (stronger :: remaining)))));
  finish ()
