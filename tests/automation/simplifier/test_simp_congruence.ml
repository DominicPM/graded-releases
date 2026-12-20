(* Congruence rules whose premises are guarded and quantified: simplifying
   the function a map applies under the assumption that its argument is a
   member of the mapped list, as nested induction hypotheses need. *)

open Graded
open Simp
open Check

let bootstrap = Bootstrap.create ()

let base, imports =
  match Library_fixture.load_all (Foundation.create bootstrap)
          [ "Arithmetic.Natural.Basic"; "Data.List.Basic"; "Data.List.Container"; "Function.Basic" ] with
  | base :: imports -> base, imports
  | [] -> assert false

let header = {|theory Example where

open import Arithmetic.Natural.Basic
open import Data.List.Basic
open import Data.List.Container
open import Function.Basic

/// Maps of equal lists by functions agreeing on its members are equal.
lemma map_cong:
  assumes xs = ys
      and ∀x. x ∈ ys ⇒ f x = g x
    shows map f xs = map g ys
using assms list.map_congruence
by blast

|}

let checked text = check_document ~imports base (header ^ text)

let prop theory text = Parser.parse_prop ~scope:(Theory.scope theory) (Theory.syntax theory) text

let fact theory name =
  match Theory.find_fact theory (Ident.of_string name) with
  | Some { theorems = [ theorem ]; _ } -> theorem
  | _ -> failwith ("no single fact " ^ name)

let () =
  run "a congruence premise may quantify and guard its equation" (fun () ->
      let theory = (success (checked "")).theory in
      let cong = fact theory "Example.map_cong" in
      let ss = addcongs basic_ss [ cong ] in
      check "the rule is registered" (List.exists (( == ) cong) (congruences ss));
      refused_with "a premise's result must be applied to its bound variables"
        "congruence rule: each premise needs a fresh result variable"
        (fun () -> addcongs basic_ss [ Conversion.assumption
                                         (prop theory "∀(f : α → α) (g : α → α) xs. (∀x. x ∈ xs ⇒ f x = g (f x)) ⇒ map f xs = map g xs") ]));
  run "a premise may bind several variables under several guards" (fun () ->
      check_ok "a function of two arguments equal on the members of two lists zips them alike"
        (checked {|lemma zip_with_cong:
  assumes ∀x y. x ∈ xs ⇒ y ∈ ys ⇒ f x y = g x y
    shows zip_with f xs ys = zip_with g xs ys
using assms
proof (induct xs arbitrary: ys)
  case Nil
  show ?case
    by simp
next
  case (Cons head tail others)
  show ?case
    using Cons.IH Cons.prems
    by (cases others) auto
qed

lemma zipped:
  assumes ∀x y. x ∈ xs ⇒ y ∈ ys ⇒ f x y = g x y
    shows total (zip_with f xs ys) = total (zip_with g xs ys)
by (simp cong: zip_with_cong add: assms)
|}));
  run "a derived container's congruence law is cited, not registered" (fun () ->
      check "a hypothesis about the members of a list does not rewrite under its map unasked"
        (Result.is_error (checked {|lemma probe:
  assumes ∀x. x ∈ xs ⇒ f x = g x
    shows total (map f xs) = total (map g xs)
by (simp add: assms)
|})));
  run "a function's universal predicate reads no universal fact" (fun () ->
      (* A function nested in a datatype has the universal predicate
         [∀i. P (v i)], which is no constant's: a law with that left side
         would match every universal fact, a nested quantifier only up to
         beta, and the reading must not take it apart. *)
      check_ok "a fact of nested quantifiers beside a datatype nesting functions"
        (checked {|data branching = Leaf | Node (ℕ → branching)

lemma read_nested:
    fixes P Q : ℕ → ℕ → prop
  assumes h: ∀n m. P n m ⇔ Q n m
    shows P 0 1 ⇔ Q 0 1
by (simp add: h)
|}));
  finish ()
