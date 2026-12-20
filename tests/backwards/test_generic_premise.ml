(** A class-generic fact is not stretched past its statement.  [abs_nonneg]
    quantifies its [x] explicitly, and [zero_less_one] states [0 < 1] for
    every [linear_ordered_domain]: [exact] supplies a generic fact's
    dictionary and type for a goal at a fixed type, but neither instantiates
    what the fact quantifies explicitly nor proves a goal other than the
    fact's own statement.  The library's own proofs exercise the positive
    cases. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Ordered"; "Algebra.Ring.Absolute"; "Algebra.Ring.Ordered"] end)

let initial = Theory.import ~name:(Theory_name.of_string "GenericPremise") Fixture.theory []

let preamble = {|open Algebra.Field.Ordered
open Algebra.Ring.Absolute
open Algebra.Ring.Ordered
|}

let checked body = check_theory initial "GenericPremise" (preamble ^ body)

(* The goal's type is named apart from the facts' own, and alike, so that
   neither is met by a coincidence of names. *)
let at goal method_ = List.map (fun ty -> Printf.sprintf {|
lemma probe:
    fixes %s : {linear_ordered_field}
      and a b : %s
    shows %s
by %s
|} ty ty goal method_) ["α"; "β"]

let () =
  run "exact does not instantiate what a fact quantifies explicitly" (fun () ->
      List.iter (fun text ->
          rejected ("exact in " ^ text) ~code:"proof.failed" ~message:"exact: the theorem does not prove the goal" (checked text))
        (at "0 ≤ |a|" "(exact abs_nonneg)"));
  run "a generic fact still proves only its own statement" (fun () ->
      List.iter (fun text ->
          rejected ("exact in " ^ text) ~code:"proof.failed" ~message:"exact: the theorem does not prove the goal" (checked text))
        (at "0 ≤ 1" "(exact zero_less_one)"));
  finish ()
