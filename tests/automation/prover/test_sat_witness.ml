(** Refusal of finite existential goals whose bodies have no model. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Data.Boolean.Basic"] end)

let header = {|open Arithmetic.Natural.Basic
open Data.Boolean.Basic
|}

let check_lemmas body = check_document Fixture.theory ("theory SatWitness where\n" ^ header ^ body ^ "\n")

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ diagnostic.message) (contains diagnostic.message message)
  | Ok _ -> check (name ^ " (accepted)") false

let () =
  run "a body without a model has no witness" (fun () ->
      refuses "a contradiction" ~message:"no witness exists" {|lemma none:
  shows ∃p. p ∧ ¬p
by sat|});
  finish ()
