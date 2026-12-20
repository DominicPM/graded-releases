(** The public driver consumes actual pointwise premises, never ambient ones. *)
open Graded
open Check
let theory = Foundation.create (Bootstrap.create ())
let positive = {|theory SnapshotViews where

lemma snapshot_audit:
    fixes views : α → β → γ
      and audit : (β → γ) → δ
      and selected first second : α
  assumes selection: selected = first ∨ selected = second
      and reads: ∀slot. views first slot = views second slot
    shows audit (views selected) = audit (views first)
using assms
by smt
|}
let candidate = function
  | Error diagnostic ->
      diagnostic.Diagnostic.code = Diagnostic.Proof_failed
      && contains diagnostic.message "the engine found a model of the assertions"
  | Ok _ -> false
let () =
  run "a single observed slot and an unchained ambient premise do not give extensionality" (fun () ->
      let single = {|theory OneRead where
lemma incomplete:
    fixes views : α → β → γ
      and audit : (β → γ) → δ
      and first second : α
      and slot : β
  assumes views first slot = views second slot
    shows audit (views first) = audit (views second)
using assms
by smt
|} in
      check "one slot never establishes equality of the complete view"
        (candidate (check_document theory single));
      let lines = String.split_on_char '\n' positive |> List.map (fun line ->
          if line = "using assms" then "using selection" else line) in
      let ambient = String.concat "\n" lines in
      check "named context is not silently searched"
        (candidate (check_document theory ambient)));
  finish ()
