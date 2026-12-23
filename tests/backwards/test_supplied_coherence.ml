(** A fact supplied by [OF] meets a premise whose dictionary reaches the same
    ancestor along another route of a class diamond, at a type of the
    premise that only the fact's own type variable can take.  Unifying the
    two would settle the type but does not read dictionaries, and matching
    reads them but instantiates the premise alone: the fact is taken at the
    premise's types first and then matched through the dictionaries.
    Coherence joins only routes from one dictionary, so a fact about another
    dictionary of the class is still refused.  The premise may keep a type
    variable of the rule's own beside the one the fact's type variable is
    to take, which only matching the fact settles at the fact's type. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)

let initial = Theory.import ~name:(Theory_name.of_string "SuppliedCoherence") Fixture.theory []

(* [both_marked] reaches [marked] through [left_marked] and through
   [right_marked]; the left route is the one the elaborator writes.
   [regular] reads a family through [marked]. [constant_regular], over
   [right_marked], states a constant family regular at an index type [ι] of
   its own, and [consume], over [both_marked], has its dictionary fixed by
   [pinned] and its index type by [labels] before [valid] is met. *)
let classes = {|class marked α where
  mark : α → prop
  satisfying
    marked_law: mark x ⇒ mark x
class marked α ⇒ left_marked α where satisfying
  left_law: mark x ⇒ mark x
class marked α ⇒ right_marked α where satisfying
  right_law: mark x ⇒ mark x
class (left_marked α, right_marked α) ⇒ both_marked α where satisfying
  both_law: mark x ⇒ mark x
def regular : marked α ⇒ (ι → α) → prop where regular f = (∀i. mark (f i))
def chosen : ι → prop where chosen i = ⊤
lemma constant_regular:
    fixes α : {right_marked}
      and a : α
  assumes holds: mark a
    shows regular (λ_ : ι. a)
by (simp add: regular.def holds)
lemma consume:
    fixes α : {both_marked}
      and a : α
      and f : ι → α
      and i : ι
  assumes pinned: mark a
      and labels: chosen i
      and valid: regular f
    shows mark (f i)
using valid
by (simp add: regular.def)
|}

(* [valid] is noted from [constant_regular] at [holds], which writes the
   dictionary [source] along the right route, and keeps its own [ι]; the
   premise it meets is at [κ], along the left route from [pinned]'s
   dictionary [d]. *)
let consumer ~source = Printf.sprintf {|lemma use:
    fixes d e : both_marked α
      and a : α
      and k : κ
  assumes pinned: @mark (@left_marked.super_marked (@both_marked.super_left_marked d)) a
      and labels: chosen k
      and holds: @mark (@right_marked.super_marked (@both_marked.super_right_marked %s)) a
    shows @mark (@left_marked.super_marked (@both_marked.super_left_marked d)) ((λ_ : κ. a) k)
proof -
  note valid = constant_regular[OF holds]
  note result = consume[OF pinned labels valid]
  show ?thesis
    by (rule result)
qed
|} source

let checked body = check_theory initial "SuppliedCoherence" (classes ^ body)

(* The routes of the ring classes. A field's dictionary reaches a
   semiring's by the shorter route, through a nontrivial semiring, which
   the elaborator writes; a commutative semiring's is reached through a
   commutative ring. [regular] reads a price through [nought], [numbered]
   through [semiringed]. [numbered_regular], over [comm_semiringed], keeps
   an index type [ι] of its own beside the sites [σ] of its price, and
   [consume], over [fielded], has its dictionary fixed by [pinned] and its
   index type by [labels], but its sites by nothing before [valid]. *)
let ring_classes = {|class zeroed α where
  nought : α
  satisfying
    zeroed_law: nought = nought
class zeroed α ⇒ semiringed α where satisfying
  semiring_law: nought = nought
class semiringed α ⇒ comm_semiringed α where satisfying
  comm_semiring_law: nought = nought
class semiringed α ⇒ nontrivial_semiringed α where satisfying
  nontrivial_semiring_law: nought = nought
class comm_semiringed α ⇒ comm_ringed α where satisfying
  comm_ring_law: nought = nought
class (comm_ringed α, nontrivial_semiringed α) ⇒ domain α where satisfying
  domain_law: nought = nought
class domain α ⇒ fielded α where satisfying
  field_law: nought = nought
alias price σ ι α = (σ → ι → α) → prop
def regular : zeroed α ⇒ price σ ι α → prop where regular p = p (λ_ _. nought)
def numbered : semiringed α ⇒ price σ ν α → price σ ι α where numbered p g = p (λ_ _. nought)
def flexible : comm_semiringed α ⇒ price σ ν α → prop where flexible p = p (λ_ _. nought)
def chosen : ι → prop where chosen i = ⊤
def ringed : comm_ringed α ⇒ α → prop where ringed a = (a = nought)
lemma numbered_regular:
    fixes α : {comm_semiringed}
      and p : price σ ν α
  assumes laws: flexible p
    shows regular (numbered p : price σ ι α)
using laws
by (simp add: regular.def numbered.def flexible.def)
lemma consume:
    fixes α : {fielded}
      and a : α
      and p : price σ ι α
      and k : ι
  assumes pinned: ringed a
      and labels: chosen k
      and valid: regular p
    shows regular p
by (rule valid)
|}

(* [valid] is noted from [numbered_regular] at [laws], whose dictionary
   [source] reaches [zeroed] through [comm_ringed], and keeps its own [ι];
   the premise it meets is at [κ] and at sites the rule has not yet
   settled, along the route through [nontrivial_semiringed] from [pinned]'s
   dictionary [d]. *)
let ring_consumer ~source = Printf.sprintf {|lemma use:
    fixes d e : fielded α
      and a : α
      and p : price σ ν α
      and k : κ
  assumes pinned: @ringed (@domain.super_comm_ringed (@fielded.super_domain d)) a
      and labels: chosen k
      and laws: @flexible (@comm_ringed.super_comm_semiringed (@domain.super_comm_ringed (@fielded.super_domain %s))) p
    shows @regular (@semiringed.super_zeroed (@nontrivial_semiringed.super_semiringed (@domain.super_nontrivial_semiringed (@fielded.super_domain d)))) (@numbered (@comm_semiringed.super_semiringed (@comm_ringed.super_comm_semiringed (@domain.super_comm_ringed (@fielded.super_domain d)))) p : price σ κ α)
proof -
  note valid = numbered_regular[OF laws]
  note result = consume[OF pinned labels valid]
  show ?thesis
    by (rule result)
qed
|} source

let ring_checked body = check_theory initial "SuppliedCoherence" (ring_classes ^ body)

(* A diamond closed by an instance with a context. [completed] and
   [archimedean] both extend [ordered], which reaches [inverted]'s [inv]
   through [fielded]; [archimedean] is not a superclass of [completed], but
   every completed carrier is Archimedean by an instance, as a complete
   ordered field is an Archimedean field. A fact over [archimedean] then
   reaches [inv] through the instance's projection to [ordered], and a
   premise over [ordered], settled at a [completed] dictionary, through
   [completed]'s own. [consume]'s dictionary is pinned by [pinned] and the
   term its [valid] premise speaks of by [known] before the fact is met. *)
let instance_classes = {|class inverted α where
  inv : α → α
  satisfying
    inverted_law: inv x = inv x
class inverted α ⇒ fielded α where satisfying
  fielded_law: inv x = inv x
class fielded α ⇒ ordered α where satisfying
  ordered_law: inv x = inv x
class ordered α ⇒ completed α where satisfying
  completed_law: inv x = inv x
class ordered α ⇒ archimedean α where satisfying
  archimedean_law: inv x = inv x
instance completed α ⇒ archimedean α where
by simp
def nulled : ordered α ⇒ α → prop where nulled x = (inv x = inv x)
def chosen : α → prop where chosen x = ⊤
lemma inverse_nulled:
    fixes α : {archimedean}
      and x : α
    shows nulled (inv x)
by (simp add: nulled.def)
lemma inverse_twice:
    fixes α : {archimedean}
      and x : α
    shows nulled (inv (inv x))
by (simp add: nulled.def)
lemma consume:
    fixes α : {ordered}
      and a b : α
  assumes pinned: nulled a
      and known: chosen b
      and valid: nulled (inv b)
    shows nulled (inv b)
by (rule valid)
|}

(* [law] supplied to [consume] at a completed carrier, as a noted
   fact, as a fact chained by [using], and as a method's argument. *)
let instance_consumer law = Printf.sprintf {|lemma noted:
    fixes α : {completed}
      and a b : α
  assumes pinned: nulled a
      and known: chosen b
    shows nulled (inv b)
proof -
  note result = consume[OF pinned known %s]
  show ?thesis
    by (rule result)
qed
lemma chained:
    fixes α : {completed}
      and a b : α
  assumes pinned: nulled a
      and known: chosen b
    shows nulled (inv b)
using consume[OF pinned known %s]
by assumption
lemma argument:
    fixes α : {completed}
      and a b : α
  assumes pinned: nulled a
      and known: chosen b
    shows nulled (inv b)
by (rule consume[OF pinned known %s])
|} law law law

let instance_checked body = check_theory initial "SuppliedCoherence" (instance_classes ^ body)

let () =
  run "a supplied fact takes the premise's type before its route is compared" (fun () ->
      check_ok "the right route meets the left at κ" (checked (consumer ~source:"d")));
  run "a supplied fact about another dictionary is refused" (fun () ->
      rejected "a route from e does not meet one from d" ~code:"proof.fact_transformation"
        ~message:"OF: the 3rd supplied fact does not match the fact's next premise: the fact is stated at another \
                  dictionary than the premise: they differ in @left_marked.super_marked (@both_marked.super_left_marked d) \
                  against @right_marked.super_marked (@both_marked.super_right_marked e)"
        (checked (consumer ~source:"e")));
  run "a supplied fact takes the premise's index type while the rule's sites stay open" (fun () ->
      check_ok "a commutative semiring's route meets a field's at κ" (ring_checked (ring_consumer ~source:"d")));
  run "a supplied fact about another field dictionary is refused" (fun () ->
      rejected "a route from e does not meet one from d" ~code:"proof.fact_transformation"
        ~message:"OF: the 3rd supplied fact does not match the fact's next premise: the fact is stated at another \
                  dictionary than the premise: they differ in @semiringed.super_zeroed\n\
                  (@nontrivial_semiringed.super_semiringed\n \
                  (@domain.super_nontrivial_semiringed (@fielded.super_domain d))) against @semiringed.super_zeroed\n\
                  (@comm_semiringed.super_semiringed\n \
                  (@comm_ringed.super_comm_semiringed\n  \
                  (@domain.super_comm_ringed (@fielded.super_domain e))))"
        (ring_checked (ring_consumer ~source:"e")));
  run "a supplied fact meets a premise through an instance with a context" (fun () ->
      check_ok "an Archimedean law meets a completed carrier's premise" (instance_checked (instance_consumer "inverse_nulled")));
  run "a supplied fact through an instance about another term is refused" (fun () ->
      rejected "inv (inv x) does not meet inv b" ~code:"proof.fact_transformation"
        ~message:"OF: the 3rd supplied fact does not match the fact's next premise"
        (instance_checked (instance_consumer "inverse_twice")));
  finish ()
