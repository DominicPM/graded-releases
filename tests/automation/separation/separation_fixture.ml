(** The library's resource logic with a [separation_entailment]
    registration made in its locale's context, for the tests of the
    separation entailment method. *)
open Graded
open Check

let base = lazy (
  let foundation = Foundation.create (Bootstrap.create ()) in
  Theory.import ~name:(Theory_name.of_string "Separation") foundation
    (Library_fixture.load_all foundation [ "Logic.Separation.Basic"; "Sets.Set.Basic" ]))

let header = "theory Example where\nopen Logic.Separation.Basic\nopen Sets.Set.Basic\n\n"

(* The laws the library does not state: an existential hypothesis is
   eliminated by proving the entailment from each member, a universal goal
   introduced by proving each member, and an intersection by proving both
   sides. *)
let elimination = {|lemma existential_elim:
  assumes ∀i. P i ⊆ Q
    shows existential P ⊆ Q
using assms
by (auto simp: subset.def existential.def)

lemma universal_intro:
  assumes ∀i. P ⊆ Q i
    shows P ⊆ universal Q
using assms
by (auto simp: subset.def universal.def)

lemma inter_greatest:
  assumes P ⊆ Q
      and P ⊆ R
    shows P ⊆ Q ∩ R
using assms
by (auto simp: subset.def)

|}

let terms = {|    entails = subset,
    star = separating_conjunction join,
    emp = units,
    pure = unit_pure units,
    exists = existential,
    true = univ,
    wand = separating_implication join,
    forall = universal,
    and = inter|}

let laws = [ "subset_refl"; "subset_trans"; "separating_monotone"; "separating_commutative"; "separating_associative";
             "separating_unit_intro"; "separating_left_unit"; "pure_frame_intro"; "pure_entailment_left";
             "existential_intro"; "existential_elim"; "separating_existential"; "subset_univ";
             "separating_adjunction"; "wand_elimination"; "universal_intro"; "inter_greatest" ]

(* A registration in the resource logic's context, with the given terms
   and laws. *)
let registration ?(terms = terms) ?(laws = laws) () =
  "context ResourceLogic where\n  register separation_entailment where\n" ^ terms ^ "\n  using " ^ String.concat " " laws ^ "\nend\n\n"

let document ?registration:(text = registration ()) body =
  check_document (Lazy.force base) (header ^ elimination ^ text ^ body)

let checked ?registration body = success (document ?registration body)

(* The step-indexed logic, registered with its later modality and the
   closed assertions it may be put on. *)
let indexed = lazy (
  let foundation = Foundation.create (Bootstrap.create ()) in
  Theory.import ~name:(Theory_name.of_string "Indexed") foundation
    (Library_fixture.load_all foundation [ "Logic.Separation.Basic"; "Logic.Separation.Later"; "Sets.Set.Basic" ]))

let checked_indexed body =
  success (check_document (Lazy.force indexed)
             ("theory Example where\nopen Logic.Separation.Basic\nopen Logic.Separation.Later\nopen Sets.Set.Basic\n\n"
              ^ body))
