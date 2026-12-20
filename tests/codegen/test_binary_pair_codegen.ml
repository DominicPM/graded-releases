(** Checked source correspondence and native OCaml binary-pair decoding. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "PairClient" {|theory PairClient where
open import Arithmetic.Natural.Comparison
open import Arithmetic.Natural.WellFounded
open import Data.Boolean.Basic
open import Data.Codec.BinaryPair
open import Data.List.Basic
open import Data.Maybe.Basic
open import Language.Extraction.Recursion

/// Decode a framed binary pair.
def read_pair : list bool → maybe (list bool × list bool) where read_pair xs = decode xs

/// Keep the first argument, allowing a returned partial application.
def first : bool → bool → bool where first x y = x

/// Evaluate the supplied callback before returning the partial application.
def partial_after : (bool → bool) → bool → (bool → bool) where
  partial_after operation value = first (operation value)

/// Return the first of three Boolean arguments.
def first_three : bool → bool → bool → bool where first_three x y z = x

/// Evaluate two supplied arguments in order before returning an application.
def partial_two : (bool → bool) → (bool → bool) where
  partial_two operation = first_three (operation False) (operation True)

/// Return a supplied value regardless of the Boolean argument.
def first_generic : α → bool → α where first_generic value ignored = value

/// Capture a generic value in a repeatable returned application.
def partial_generic : α → (bool → α) where partial_generic value = first_generic value

/// Evaluate the head before returning a partially applied list constructor.
def constructor_after : (bool → bool) → bool → (list bool → list bool) where
  constructor_after operation value = Cons (operation value)

/// Skip triples, stopping when fewer than three inputs remain.
fun skip_three : list bool → list bool where
  skip_three (a # b # c # xs) = skip_three xs |
  skip_three xs = xs
termination relation (measure length)
by (auto simp: le_suc_iff)

/// Skip triples while carrying an unchanged first argument.
fun skip_three_with : bool → list bool → list bool where
  skip_three_with b (x # y # z # xs) = skip_three_with b xs |
  skip_three_with b xs = xs
termination relation (measure (λ(b, xs). length xs))
by (auto simp: le_suc_iff)

/// Skip triples while carrying an unchanged trailing argument.
fun skip_three_before : list bool → bool → list bool where
  skip_three_before (x # y # z # xs) b = skip_three_before xs b |
  skip_three_before xs b = xs
termination relation (measure (λ(xs, b). length xs))
by (auto simp: le_suc_iff)
|}

let generate ?(root = "PairClient.read_pair") backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = [root] in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///pair.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["PairClient"]
roots = [%S]
[targets.test]
profile = %S
|} root profile))) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "checked correspondence recovers nested selected cases" (fun () ->
      let source = Kernel.make_constant (Theory.signature theory) ("Data.Codec.BinaryPair.decode", []) in
      let resolver = Source_selection.create ~contexts theory in
      let selected = chosen (Source_selection.resolve resolver source) in
      let lower original_selection = Functional_lower.compile
          ~syntax:(Theory.syntax (Option.get selected.context)) ~original_selection
          ~equations:selected.equations theory source in
      let recovered = chosen (lower (Source_selection.resolve resolver)) in
      check "nested case evidence is retained" (not (List.is_empty recovered.case_evidence));
      check "the exact source identity remains selected" (Kernel.term_equal recovered.source source);
      let broken _ = Error [Problem.make Problem.PartialEmpty "explicit case selection failed"] in
      check "failed explicit case selection is not bypassed"
        (match lower broken with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.PartialEmpty) problems
         | Ok _ -> false));
  run "descent beyond two fields is certified by functional induction" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (skip_three Nil = Nil);
  assert (skip_three (Cons (True, Cons (False, Nil))) = Cons (True, Cons (False, Nil)));
  assert (skip_three (Cons (True, Cons (False, Cons (True, Cons (False, Nil))))) = Cons (False, Nil));
  assert (skip_three (Cons (True, Cons (True, Cons (True, Nil)))) = Nil)|}
        (generate ~root:"PairClient.skip_three" "ocaml"));
  run "a descent beyond two fields after an unchanged parameter runs natively" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (skip_three_with True Nil = Nil);
  assert (skip_three_with False (Cons (True, Cons (False, Nil))) = Cons (True, Cons (False, Nil)));
  assert (skip_three_with True (Cons (True, Cons (False, Cons (True, Cons (False, Nil))))) = Cons (False, Nil));
  assert (skip_three_with False (Cons (True, Cons (True, Cons (True, Nil)))) = Nil)|}
        (generate ~root:"PairClient.skip_three_with" "ocaml"));
  run "a descent beyond two fields before an unchanged parameter runs natively" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (skip_three_before Nil True = Nil);
  assert (skip_three_before (Cons (True, Cons (False, Nil))) False = Cons (True, Cons (False, Nil)));
  assert (skip_three_before (Cons (True, Cons (False, Cons (True, Cons (False, Nil))))) True = Cons (False, Nil));
  assert (skip_three_before (Cons (True, Cons (True, Cons (True, Nil)))) False = Nil)|}
        (generate ~root:"PairClient.skip_three_before" "ocaml"));
  run "returned partial helpers evaluate supplied expressions once" (fun () ->
      Native_client.rust ~client:{|fn main() {
    let calls = std::cell::Cell::new(0);
    let result = partial_after(|_| { calls.set(calls.get() + 1); Bool::True }, Bool::False);
    assert_eq!(calls.get(), 1);
    assert!(matches!(result(Bool::False), Bool::True));
    assert!(matches!(result(Bool::True), Bool::True));
    assert_eq!(calls.get(), 1);
}|} (generate ~root:"PairClient.partial_after" "rust"));
  run "returned partial constructors evaluate their fields once" (fun () ->
      Native_client.rust ~client:{|fn main() {
    let calls = std::cell::Cell::new(0);
    let result = constructor_after(|_| { calls.set(calls.get() + 1); Bool::True }, Bool::False);
    assert_eq!(calls.get(), 1);
    match result(List::Nil) {
        List::Cons(Bool::True, tail) if matches!(*tail, List::Nil) => (),
        _ => panic!("constructor"),
    }
    assert_eq!(calls.get(), 1);
}|} (generate ~root:"PairClient.constructor_after" "rust"));
  run "returned partial helpers retain non-copy data across calls" (fun () ->
      Native_client.rust ~client:{|fn main() {
    let result = partial_generic(String::from("retained"));
    assert_eq!(result(Bool::False), "retained");
    assert_eq!(result(Bool::True), "retained");
}|} (generate ~root:"PairClient.partial_generic" "rust"));
  run "returned partial helper arguments retain evaluation order" (fun () ->
      Native_client.rust ~client:{|fn main() {
    let calls = std::cell::RefCell::new(Vec::new());
    let result = partial_two(|value| { calls.borrow_mut().push(matches!(value, Bool::True)); value });
    assert_eq!(*calls.borrow(), [false, true]);
    assert!(matches!(result(Bool::True), Bool::False));
    assert_eq!(*calls.borrow(), [false, true]);
}|} (generate ~root:"PairClient.partial_two" "rust"));
  finish ()
