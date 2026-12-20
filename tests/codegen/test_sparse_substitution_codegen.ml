(** Unrelated simplex rows must not allocate or evaluate zero-scaled pivot
    forms. The native gate also checks ordinary and repeated-key substitution
    against an independent scalar interpretation. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "SparseClient" {|theory SparseClient where
open import Algebra.LinearInequalities.Sparse.Basic
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion
|}

let generate () =
  let roots = ["Algebra.LinearInequalities.Sparse.Basic.substitute"] in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///sparse-substitution.toml" ~version:0
      {|version = 1
theories = ["SparseClient"]
roots = ["Algebra.LinearInequalities.Sparse.Basic.substitute"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Product.tuple"]
[targets.test]
profile = "ocaml-5.5-v1"
|})) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd config.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  let binding = List.find (fun (binding : Layout.binding) ->
      Symbol_reference.name binding.constant = List.hd roots) generated.bindings in
  Option.get generated.candidate, Layout.qualified ~separator:"." binding.destination

let () =
  run "sparse substitution preserves untouched rows without evaluating the replacement" (fun () ->
      let candidate, substitute = generate () in
      let client = Printf.sprintf {|let substitute = %s
let equality = Foundations.DecidableEquality.Eq.Mk_operations Int.equal
let order = Order.Linear.Decidable_order.Mk_operations
    (Order.Linear.Linear_order.Mk_operations
       (Prelude.Order.Order.Mk_operations
          (Prelude.Order.Preorder.Mk_operations (fun _ _ -> ()))), ( <= ))
let zero = Prelude.Operations.Zero.Mk_operations 0
let plus = Prelude.Operations.Plus.Mk_operations ( + )
let times operation = Prelude.Operations.Times.Mk_operations operation
exception Unrelated_multiplication
let evaluate form assignment =
  Stdlib.List.fold_left (fun value (variable, coefficient) ->
      value + coefficient * assignment variable) 0 form
let () =
  let original = [(10, 7); (11, -3)] in
  let replacement = Stdlib.List.init 256 (fun index -> index, index + 1) in
  let forbidden = times (fun _ _ -> raise Unrelated_multiplication) in
  let result = substitute equality order zero plus forbidden 42 replacement original in
  assert (result == original);
  let calls = ref 0 in
  let multiply = times (fun left right -> incr calls; left * right) in
  let replacement = [(0, 3); (1, 4)] in
  let connected = [(10, 2); (20, 5)] in
  let repeated = [(10, 2); (10, -1); (20, 5)] in
  let cancelled = [(10, 2); (10, -2); (20, 5)] in
  Stdlib.List.iter (fun original ->
      calls := 0;
      let result = substitute equality order zero plus multiply 10 replacement original in
      assert (!calls = Stdlib.List.length replacement);
      for offset = -3 to 3 do
        let assignment variable = offset + variable in
        let source variable = if variable = 10 then evaluate replacement assignment else assignment variable in
        assert (evaluate result assignment = evaluate original source)
      done) [connected; repeated; cancelled]
|} substitute in
      Native_client.ocaml ~client candidate);
  finish ()
