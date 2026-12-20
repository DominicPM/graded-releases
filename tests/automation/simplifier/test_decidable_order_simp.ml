(** Refuse a branch that conflicts with the decidable order guard. *)
open Check

module Imported = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison";
     "Arithmetic.Natural.Decision"; "Data.Boolean.Basic"; "Order.Linear"] end)

let header = "theory DecidableOrderSimp where\nopen Arithmetic.Natural.Basic\nopen Data.Boolean.Basic\nopen Order.Linear\n"

let () =
  run "a false comparison guard does not prove the taken branch" (fun () ->
      check "the opposite branch is not proved" (Result.is_error (check_document Imported.theory (header ^ {|
lemma wrong_branch:
    fixes m n : ℕ
      and x y : α
  assumes guard: (m ≤? n) = False
    shows (if m ≤? n then x else y) = x
using guard
by simp
|}))));
  finish ()
