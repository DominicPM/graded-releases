(** [iprover] closes [A ⇔ B] from the facts [A ⇒ B] and [B ⇒ A] at once,
    whatever [A] and [B] are made of: each direction of the goal is one of
    the facts.  Here [B] is an existential over nested bounded universals,
    [∃N. ∀m ≥ N. ∀n ≥ N. P (m, n)], and [A] an eventually over a product
    filter, which once sent the search through every instance of the
    universal [B ⇒ A] becomes, until its step budget ran out. *)
open Graded
open Check

let theories =
  ["Topology.Filter.Basic"; "Topology.Filter.Order"; "Arithmetic.Natural.Comparison"; "Sets.Set.Basic";
   "Sets.Set.Product"; "Data.Product.Basic"]

module Fixture = Fixture.Make (struct
    let theories = theories @ ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"] end)

let initial = Theory.import ~name:(Theory_name.of_string "IproverIff") Fixture.theory []

let preamble = String.concat "" (List.map (fun t -> "open " ^ t ^ "\n") theories)

let checked body = check_theory initial "IproverIff" (preamble ^ body)

let eventually = "(∀ᶠ p in at_top ×ᶠ at_top. P p)"

let bounded = "(∃N. ∀m ≥ N. ∀n ≥ N. P (m, n))"

(* [shows] states [lhs ⇔ rhs] from the facts in either order. *)
let probe lhs rhs = Printf.sprintf {|
lemma probe:
  fixes P : ℕ × ℕ → prop
  assumes forward: %s ⇒ %s
      and backward: %s ⇒ %s
  shows %s ⇔ %s
using forward backward
by iprover
|} lhs rhs rhs lhs lhs rhs

(* The library load proves such equivalences; what is pinned here is the
   cost.  Kernel work, unlike elapsed time, does not depend on the machine,
   and a search through the instances of [B ⇒ A] exceeds the bound many
   times over. *)
let () =
  List.iter (fun (order, lhs, rhs) ->
      run ("iprover splits an equivalence " ^ order ^ " in few steps") (fun () ->
          let result, used = work (fun () -> checked (probe lhs rhs)) in
          check_ok "iprover" result;
          check (Printf.sprintf "%s: %d kernel steps" order used) (used < 150_000)))
    ["from eventually to nested bounded quantifiers", eventually, bounded;
     "stated the other way round", bounded, eventually];
  finish ()
