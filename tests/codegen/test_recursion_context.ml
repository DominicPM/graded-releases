(** A case inside a pure application still has a branch-specific execution
    account; a returned callback that calls the function at a smaller input is
    the curried function's value at that input. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ContextRecursion" {|theory ContextRecursion where
open import Data.Boolean.Basic
open import Data.Product.Basic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

data chain = Stop | Next chain

def reopen : chain → bool × chain where
  reopen state = (True, state)

fun check : bool → chain → chain → bool where
  check flag state Stop = True |
  check flag state (Next rest) = flag &&
    (case reopen state of (accepted, opened) ⇒ accepted && check flag opened rest)

fun left_check : bool → chain → chain → bool and right_check : bool → chain → chain → bool where
  left_check flag state Stop = True |
  left_check flag state (Next rest) = flag &&
    (case reopen state of (accepted, opened) ⇒ accepted && right_check flag opened rest) |
  right_check flag state Stop = True |
  right_check flag state (Next rest) = flag &&
    (case reopen state of (accepted, opened) ⇒ accepted && left_check flag opened rest)

fun shadow_check : bool → chain → chain → bool where
  shadow_check flag state Stop = True |
  shadow_check flag state (Next rest) = flag &&
    (case reopen state of (flag, opened) ⇒ flag && shadow_check True opened rest)

fun shadow_left : bool → chain → chain → bool and shadow_right : bool → chain → chain → bool where
  shadow_left flag state Stop = True |
  shadow_left flag state (Next rest) = flag &&
    (case reopen state of (flag, opened) ⇒ flag && shadow_right True opened rest) |
  shadow_right flag state Stop = True |
  shadow_right flag state (Next rest) = flag &&
    (case reopen state of (flag, opened) ⇒ flag && shadow_left True opened rest)

data callback = Callback (bool → bool)
fun escapes : chain → bool → callback where
  escapes Stop flag = Callback (λvalue. value) |
  escapes (Next rest) flag = Callback (λvalue. case escapes rest value of Callback f ⇒ f value)
|}

let generate roots =
  let roots = List.map (( ^ ) "ContextRecursion.") roots in
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///context-recursion.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["ContextRecursion"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple"]
[targets.test]
profile = "ocaml-5.5-v1"
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots))))) in
  let target = List.hd configuration.targets in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory target) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory roots in
  Generation.build ~registry:Backend.defaults ~target theory plan

let () =
  run "an application context preserves a recursive branch's fields" (fun () ->
      let generated = generate ["check"; "left_check"; "shadow_check"; "shadow_left"] in
      check "single and mutual recursion reconstruct finite execution"
        (Generation.successful generated);
      let candidate = match generated.candidate with Some candidate -> candidate
        | None -> failwith (String.concat "\n" (List.map Problem.text generated.problems)) in
      Native_client.ocaml ~client:{|let make size =
  let rec loop value = function 0 -> value | size -> loop (Next value) (size - 1) in
  loop Stop size
let () =
  assert (check true Stop (make 8));
  assert (not (check false Stop (make 8)));
  assert (left_check true Stop (make 8));
  assert (not (left_check false Stop (make 8)));
  assert (shadow_check true Stop (make 8));
  assert (not (shadow_check false Stop (make 8)));
  assert (shadow_left true Stop (make 8));
  assert (not (shadow_left false Stop (make 8)))
|} candidate);
  run "a returned callback calls the function it is curried from" (fun () ->
      let generated = generate ["escapes"] in
      check "the callback's call at the smaller input has a finite execution account"
        (Generation.successful generated);
      let candidate = match generated.candidate with Some candidate -> candidate
        | None -> failwith (String.concat "\n" (List.map Problem.text generated.problems)) in
      Native_client.ocaml ~client:{|let call (Callback f) value = f value
let () =
  assert (call (escapes (Next (Next Stop)) false) true);
  assert (not (call (escapes (Next Stop) true) false))
|} candidate);
  finish ()
