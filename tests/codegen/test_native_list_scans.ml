(** The library's list presentation runs the scans [anyb] and [allb] as each
    target's own, which stop at the first entry that decides them. The
    corpus pins their spelling and checks their values against the kernel;
    what it cannot observe is which entries a scan tests, which each client
    here records through its test. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "NativeListScans" {|theory NativeListScans where
open import Data.Boolean.Basic
open import Data.List.Basic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List

/// Whether some entry passes a test, by the library scan.
def some_entry : (α → bool) → list α → bool where
  some_entry test xs = anyb test xs

/// Whether every entry passes a test, by the library scan.
def every_entry : (α → bool) → list α → bool where
  every_entry test xs = allb test xs
|}

let roots = ["NativeListScans.some_entry"; "NativeListScans.every_entry"]
let candidate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///native-list-scans.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["NativeListScans"]
roots = ["NativeListScans.some_entry", "NativeListScans.every_entry"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.List.list"]
[targets.native]
profile = %S
|} profile))) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd configuration.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let result = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems));
  Option.get result.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents
let contains text part =
  let rec from at = at + String.length part <= String.length text
                    && (String.sub text at (String.length part) = part || from (at + 1)) in
  from 0

let () =
  run "OCaml's scans of native lists stop at the deciding entry" (fun () ->
      let candidate = candidate "ocaml" in
      check "the scans are List.exists and List.for_all"
        (contains (source candidate) "List.exists" && contains (source candidate) "List.for_all");
      Native_client.ocaml ~client:{|let () =
  let tested = ref [] in
  let test x = tested := x :: !tested; x in
  let scanned scan xs = tested := []; let answer = scan test xs in answer, List.rev !tested in
  assert (scanned some_entry [false; true; false] = (true, [false; true]));
  assert (scanned every_entry [true; false; true] = (false, [true; false]));
  assert (scanned some_entry [false; false] = (false, [false; false]));
  assert (scanned every_entry [] = (true, []))|} candidate);
  run "Rust's scans of native deques stop at the deciding entry" (fun () ->
      let candidate = candidate "rust" in
      check "the scans are the iterator's any and all" (contains (source candidate) ".any(" && contains (source candidate) ".all(");
      Native_client.rust ~external_client:true ~client:{|use std::cell::RefCell;
use std::collections::VecDeque;
fn main() {
    let tested = RefCell::new(Vec::new());
    let test = |x: bool| { tested.borrow_mut().push(x); x };
    let mut scanned = |any: bool, xs: &[bool]| {
        tested.borrow_mut().clear();
        let xs = VecDeque::from(xs.to_vec());
        let answer = if any { some_entry(&test, &xs) } else { every_entry(&test, &xs) };
        (answer, tested.borrow().clone())
    };
    assert_eq!(scanned(true, &[false, true, false]), (true, vec![false, true]));
    assert_eq!(scanned(false, &[true, false, true]), (false, vec![true, false]));
    assert_eq!(scanned(true, &[false, false]), (false, vec![false, false]));
    assert_eq!(scanned(false, &[]), (true, vec![]));
}|} candidate);
  finish ()
