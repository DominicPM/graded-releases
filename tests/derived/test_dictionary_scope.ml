(* A contextual instance may need a dictionary which only another operation
   of the matched target carries. Recover it without admitting binders or
   weakening the final kernel comparison. No library theories are needed. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)

let definitions = {|theory DictionaryScope where

class marked ι where
  mark : ι → prop

class pointed α where
  point : α

class combining α where
  join : α → α → α

class (pointed α, combining α) ⇒ joined α where
  satisfying collapse: point = join point point

structure box ι α =
  value : α

instance pointed α ⇒ pointed (box ι α) where
  def point : box ι α where
    point = mk_box (DictionaryScope.point : α)
by truth

instance (marked ι, combining α) ⇒ combining (box ι α) where
  def join : box ι α → box ι α → box ι α where
    join x y = mk_box (DictionaryScope.join (value x) (value y))
by truth

instance (marked ι, joined α) ⇒ joined (box ι α) where
by (simp add: pointed_box.unfoldings combining_box.unfoldings joined.collapse)

instance pointed prop where
  def point : prop where
    point = ⊤
by truth

instance combining prop where
  def join : prop → prop → prop where
    join p q = (p ∧ q)
by truth

instance joined prop where
by (simp add: pointed_prop.unfoldings combining_prop.unfoldings)

lemma all_collapses:
  fixes α : {joined}
  shows ∀t : β. (point : α) = join point point
by (intro; rule joined.collapse)
|}

let checked body = check_document Fixture.theory (definitions ^ body ^ "\n")

let () =
  run "recover an independent dictionary from the full target" (fun () ->
      let document = success (checked {|
lemma generic_law:
  fixes ι : {marked}
    and α : {joined}
  shows (point : box ι α) = join point point
by (rule joined.collapse)
|}) in
      match (Theory.fact document.theory (Ident.of_string "DictionaryScope.generic_law")).theorems with
      | [theorem] -> check "kernel reconstruction adds no grade or hypotheses" (closed_constructive theorem)
      | _ -> check "one reconstructed theorem" false);
  run "a closed point may omit the target's only free dictionary" (fun () ->
      check_ok "closed scalar law" (checked {|
lemma closed_scalar:
  fixes ι : {marked}
  shows (point : box ι prop) = join point point
by (rule joined.collapse)
|}));
  (* Match the quantified goal as a whole. The rule method can introduce
     its binder and legitimately use the new local dictionary. *)
  run "a free target dictionary remains available below a binder" (fun () ->
      check_ok "the generic quantified law" (checked {|
lemma quantified:
  fixes ι : {marked}
    and α : {joined}
  shows ∀t : β. (point : box ι α) = join point point
by (exact all_collapses)
|}));
  run "a target binder cannot supply an escaping dictionary" (fun () ->
      match checked {|
lemma captures:
  fixes α : {joined}
  shows ∀m : marked ι. (point : box ι α) =
    @DictionaryScope.join
      (@DictionaryScope.combining_box m (@DictionaryScope.joined.super_combining joined_a)) point point
by (exact all_collapses)
|} with
      | Error (diagnostic : Diagnostic.t) ->
          check ("a bound dictionary cannot escape: " ^ diagnostic.message)
            (Diagnostic.code_name diagnostic.code = "proof.failed"
             && String.starts_with ~prefix:"exact: the theorem does not prove the goal" diagnostic.message)
      | Ok _ -> check "a bound dictionary escaped" false);
  run "recovering a dictionary does not identify different arguments" (fun () ->
      match checked {|
lemma wrong:
  fixes ι : {marked}
    and α : {joined}
    and x : box ι α
  shows (point : box ι α) = join x point
by (rule joined.collapse)
|} with
      | Error (diagnostic : Diagnostic.t) ->
          check "a wrong argument is refused"
            (Diagnostic.code_name diagnostic.code = "proof.failed"
             && String.starts_with ~prefix:"rule: the theorem's conclusion does not match the goal" diagnostic.message)
      | Ok _ -> check "a wrong argument was accepted" false);
  finish ()
