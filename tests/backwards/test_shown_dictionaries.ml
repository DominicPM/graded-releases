(** A [show] whose statement the context elaborates at an instance's own
    dictionary concludes an obligation that reaches the same dictionary
    through a superclass coercion of the instance, as a class-generic
    law rewritten at the instance leaves it. The two are one once their
    dictionaries are normalised, including where the dictionary occurs
    only in a premise under a binder, which the refinement's own
    decomposition meets separately from the conclusion, and where the
    obligation's premise has been introduced before it is assumed. A
    statement about another dictionary of the class is still refused. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)

let initial = Theory.import ~name:(Theory_name.of_string "ShownDictionaries") Fixture.theory []

(* [guarded] reads its comparison through [ordered]'s superclass coercion
   to [compared]; at [prop] the elaborator writes [prop]'s own [compared]
   instance instead. *)
let classes = {|class compared α where
  cmp : α → α → prop
class compared α ⇒ ordered α where satisfying
  ordered_law: cmp x y ⇒ cmp x y
instance compared prop where
  def cmp : prop → prop → prop where
    cmp = λx y. ⊤
by truth
instance ordered prop where
by simp
def guarded : ordered α ⇒ α → (α → prop) → prop where guarded x P = ∀y. cmp x y ⇒ P y
lemma guarded_iff:
  fixes α : {ordered}
    and x : α
  shows guarded x P ⇔ ∀y. cmp x y ⇒ P y
by (simp add: guarded.def)
|}

let checked body = check_theory initial "ShownDictionaries" (classes ^ body)

let () =
  run "a show at an instance's dictionary meets a premise reached through its superclass" (fun () ->
      check_ok "the guarded premise under the binder is the instance's comparison"
        (checked {|lemma shown:
    fixes x : prop
  assumes all: ∀y. cmp x y ⇒ P y
    shows guarded x P
proof (simp only: guarded_iff)
  show ∀y. cmp x y ⇒ P y
    by (rule all)
qed
|}));
  run "an assumption at an instance's dictionary names a premise reached through its superclass" (fun () ->
      check_ok "the obligation's premise is introduced before it is assumed"
        (checked {|lemma shown:
    fixes x : prop
  assumes all: ∀y. cmp x y ⇒ P y
    shows guarded x P
proof (simp only: guarded_iff; intro)
  fix y
  assume compared: cmp x y
  show P y
    using all compared
    by iprover
qed
|}));
  run "a show about another dictionary of the class is refused" (fun () ->
      rejected "a comparison at a variable dictionary does not meet the instance's" ~code:"proof.structured"
        ~message:"the exported result does not match any available obligation: it shows ∀y. cmp x y ⇒ P y, and the \
                  first open obligation is ∀y. @cmp ordered.super_compared x y ⇒ P y"
        (checked {|lemma shown:
    fixes x : prop
      and d : compared prop
  assumes all: ∀y. @cmp d x y ⇒ P y
    shows guarded x P
proof (simp only: guarded_iff)
  show ∀y. @cmp d x y ⇒ P y
    by (rule all)
qed
|}));
  finish ()
