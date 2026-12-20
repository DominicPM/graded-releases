(* Public interface, grading, and empty-type integration tests. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Foundations.ClassicalBoolean"] end)
open Fixture

let () =
  run "classical predicates retain their support" (fun () ->
      check "drop's declaration support is classical"
        (World.equal (constant_support (Theory.signature theory) "Foundations.ClassicalBoolean.drop") (World.classical));
      let tm = Theory.parse_term theory "Data.List.Basic.filter (λn:nat. Foundations.ClassicalBoolean.drop (n = Zero)) (Data.List.Basic.Cons Zero Data.List.Basic.Nil)" in
      check "filter does not erase the cost of drop"
        (World.equal (grade (Simp.simp_conversion (Theory.environment theory).simplifier tm)) (World.classical)));
  finish ()
