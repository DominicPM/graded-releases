(** An assumption equating a constant with a closed compound term is read
    from the term to the constant. Read the other way, [Zero = height Leaf]
    rewrote [Zero] to [height Leaf], which the definition rewrites to [0]
    and numeral normalisation back to [Zero]: a cycle through the simpset's
    own rules that the check against a single rule's reverse does not see,
    and the simplifier ran until its work budget was exhausted.  Induction
    on [rebalance_left] of the red–black trees reaches that assumption when
    it splits a subtree into a leaf. *)
open Check

module Trees = Fixture.Make (struct let theories = ["Arithmetic.Natural.Basic"; "Data.Tree.Basic"] end)

(* The definitions of [Data.Tree.Search.RedBlack] that the lemmas below use. *)
let header = {|theory AssumptionCycle where
open import Arithmetic.Natural.Basic
open import Data.Tree.Basic

data colour = Red | Black

alias rb_tree α = tree (α × colour)

fun paint : colour → rb_tree α → rb_tree α where
  paint c Leaf = Leaf |
  paint c (Node l (x, _) r) = Node l (x, c) r

fun balance_right : rb_tree α → α → rb_tree α → rb_tree α where
  balance_right t₁ a (Node t₂ (b, Red) (Node t₃ (c, Red) t₄)) =
    Node (Node t₁ (a, Black) t₂) (b, Red) (Node t₃ (c, Black) t₄) |
  balance_right t₁ a (Node (Node t₂ (b, Red) t₃) (c, Red) t₄) =
    Node (Node t₁ (a, Black) t₂) (b, Red) (Node t₃ (c, Black) t₄) |
  balance_right l a r = Node l (a, Black) r

fun rebalance_left : rb_tree α → α → rb_tree α → rb_tree α where
  rebalance_left (Node t₁ (a, Red) t₂) b t₃ = Node (Node t₁ (a, Black) t₂) (b, Red) t₃ |
  rebalance_left t₁ a (Node t₂ (b, Black) t₃) = balance_right t₁ a (Node t₂ (b, Red) t₃) |
  rebalance_left t₁ a (Node (Node t₂ (b, Black) t₃) (c, Red) t₄) =
    Node (Node t₁ (a, Black) t₂) (b, Red) (balance_right t₃ c (paint Red t₄)) |
  rebalance_left t₁ a t₂ = Node t₁ (a, Red) t₂

fun colour_of : rb_tree α → colour where
  colour_of Leaf = Black |
  colour_of (Node _ (_, c) _) = c

fun black_height : rb_tree α → ℕ where
  black_height Leaf = 0 |
  black_height (Node l (_, Black) _) = Suc (black_height l) |
  black_height (Node l (_, Red) _) = black_height l

fun red_invariant : rb_tree α → prop where
  red_invariant Leaf = ⊤ |
  red_invariant (Node l (_, Black) r) = red_invariant l ∧ red_invariant r |
  red_invariant (Node l (_, Red) r) =
    colour_of l = Black ∧ colour_of r = Black ∧ red_invariant l ∧ red_invariant r

fun black_invariant : rb_tree α → prop where
  black_invariant Leaf = ⊤ |
  black_invariant (Node l _ r) = black_invariant l ∧ black_invariant r ∧ black_height l = black_height r

lemma black_invariant_paint [simp]:
  shows black_invariant (paint c t) ⇔ black_invariant t
by (induct t rule: black_invariant.induct) auto

lemma black_invariant_balance_right:
  assumes black_invariant l
      and black_invariant r
      and black_height l = black_height r
    shows black_invariant (balance_right l a r) ∧ black_height (balance_right l a r) = Suc (black_height l)
using assms
by (induct l a r rule: balance_right.induct) auto
|}

let checked body = check_document ~imports:Trees.imports Trees.theory (header ^ body)

let () =
  run "an assumed constant is not rewritten to a closed term that returns to it" (fun () ->
      check_ok "the other assumption is simplified without a cycle" (checked {|
lemma zero_height:
    fixes P : ℕ → prop
  assumes P Zero
      and Zero = black_height (Leaf : rb_tree ℕ)
    shows P Zero
using assms
by simp
|}));
  run "rebalancing against a red right subtree is proved by induction" (fun () ->
      check_ok "the leaf cases of the induction do not exhaust the budget" (checked {|
lemma black_invariant_rebalance_left_red:
  assumes black_invariant l
      and black_invariant r
      and Suc (black_height l) = black_height r
      and red_invariant r
    shows black_invariant (rebalance_left l a r) ∧ black_height (rebalance_left l a r) = black_height r
using assms
by (induct l a r rule: rebalance_left.induct) (auto simp: black_invariant_balance_right)
|}));
  finish ()
