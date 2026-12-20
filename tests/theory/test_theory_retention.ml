(** What a checked theory keeps alive.

    A theory keeps of its ancestry only what each ancestor declares itself,
    never the ancestor whole: once a loader releases a theory, the theories
    importing it do not hold its joined environment and tables. *)
open Graded
open Check

let checked ?(imports = []) base text = (success (check_document ~imports base text)).Theory_document.theory

(* The ancestor is reachable only through what [use] returns: it is built
   in a frame of its own, so that nothing on this stack holds it. *)
let[@inline never] released base use =
  let alive = Weak.create 1 in
  let ancestor = checked base {|theory Ancestor where
data shade = Dark | Light
def lit : prop where lit = ⊤
lemma lit_holds [simp]: shows lit by (simp add: lit.def)
notation lit_word : "lit_word" at 1001 = lit
|} in
  Weak.set alive 0 (Some ancestor);
  let kept = use ancestor in
  alive, kept

let () =
  run "an importer does not keep its imports alive" (fun () ->
      let base = Numeral_prelude.fresh () in
      let alive, (middle, top) = released base (fun ancestor ->
          let middle = checked ~imports:[ancestor] base {|theory Middle where
import Ancestor public
lemma middle_holds: shows Ancestor.lit by simp
|} in
          middle, checked ~imports:[middle] base {|theory Top where
import Middle
lemma top_holds: shows Ancestor.lit ∧ Ancestor.lit by simp
|}) in
      Gc.full_major ();
      check "the ancestor is collected" (Option.is_none (Weak.get alive 0));
      check "its declarations remain visible through the theory re-exporting it"
        (Option.is_some (Theory.find_fact top (Ident.of_string "Ancestor.lit_holds")));
      check "and are used where it is imported"
        (Option.is_some (Theory.find_fact middle (Ident.of_string "Middle.middle_holds"))));
  finish ()
