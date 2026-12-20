(* Class-generic laws at an instance that has a context.  An instance such as
   [comm_semiring α ⇒ additive_comm_monoid (map β α)] is a function of the
   dictionary its context asks for, so the equations it supplies, that the
   superclass dictionary of [additive_comm_monoid_map d] is the instance's own
   [additive_monoid_map d] and that the addition of that is [plus_map d], hold
   for every [d].  A generic law reaches its operations through a dictionary
   and a concrete term names the instance's, so the law is applied to the term
   only by matching through those equations, used backwards and instantiated
   at the dictionary the term carries: a dictionary variable of the goal, or
   the dictionary of a type the goal is at.  The tests build the instances in
   their own source, the pointwise algebra of functions, and use the laws
   through [rule], [simp] and [ring].  The functions are those of a structure
   [map β α] of their own: the library already has pointwise instances at the
   function type, and a theory may not declare a second. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Field.Complete"; "Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring";
     "Algebra.Repetition"; "Algebra.Ring.Basic"; "Algebra.Semiring"; "Arithmetic.Complex.Basic";
     "Arithmetic.Complex.Field"; "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Cast"; "Arithmetic.Natural.Addition";
     "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic"] end)

let theory = Fixture.theory

(* Every instance takes the dictionary of the range's semiring. *)
let pointwise = {|theory ContextInstances where

open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
open Arithmetic.Integer.Basic
open Arithmetic.Integer.Cast

/// Functions from β to α, as a type of their own.
structure map β α =
  apply : β → α

instance comm_semiring α ⇒ zero (map β α) where
  def zero_value : map β α where
    zero_value = mk_map (λb. 0)
by truth

instance comm_semiring α ⇒ plus (map β α) where
  def add : map β α → map β α → map β α where
    add f g = mk_map (λb. apply f b + apply g b)
by truth

instance comm_semiring α ⇒ one (map β α) where
  def one_value : map β α where
    one_value = mk_map (λb. 1)
by truth

instance comm_semiring α ⇒ times (map β α) where
  def multiply : map β α → map β α → map β α where
    multiply f g = mk_map (λb. apply f b ⋅ apply g b)
by truth

instance comm_semiring α ⇒ additive_monoid (map β α) where
by (auto simp: zero_map.unfoldings plus_map.unfoldings additive_monoid.assoc)

instance comm_semiring α ⇒ additive_comm_monoid (map β α) where
by (auto simp: plus_map.unfoldings additive_comm_monoid.comm)

instance comm_semiring α ⇒ multiplicative_monoid (map β α) where
by (auto simp: one_map.unfoldings times_map.unfoldings multiplicative_monoid.assoc)

instance comm_semiring α ⇒ multiplicative_comm_monoid (map β α) where
by (auto simp: times_map.unfoldings multiplicative_comm_monoid.comm)

instance comm_semiring α ⇒ semiring (map β α) where
by (auto simp: zero_map.unfoldings plus_map.unfoldings times_map.unfoldings semiring.left_distrib semiring.right_distrib)

instance comm_semiring α ⇒ comm_semiring (map β α) where
by (auto simp: multiplicative_comm_monoid_map.unfoldings)

instance comm_ring α ⇒ uminus (map β α) where
  def negate : map β α → map β α where
    negate f = mk_map (λb. -apply f b)
by truth

instance comm_ring α ⇒ minus (map β α) where
  def subtract : map β α → map β α → map β α where
    subtract f g = mk_map (λb. apply f b - apply g b)
by truth

instance comm_ring α ⇒ additive_group (map β α) where
by (auto simp: zero_map.unfoldings plus_map.unfoldings uminus_map.unfoldings minus_map.unfoldings subtraction)

instance comm_ring α ⇒ additive_comm_group (map β α) where
by (auto simp: additive_group_map.unfoldings additive_comm_monoid_map.unfoldings)

instance comm_ring α ⇒ ring (map β α) where
by (auto simp: semiring_map.unfoldings additive_comm_group_map.unfoldings)

|}

(* Operation instances ask only for their operations; the monoid laws
   ask for monoids. Ambient semiring and ring dictionaries then reach those
   contexts along different, coherent superclass routes. *)
let minimal_pointwise = {|theory MinimalContextInstances where

open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.Repetition
open Algebra.Ring.Basic
open Algebra.Semiring

/// Functions from β to α, as a type of their own.
structure map β α =
  apply : β → α

instance zero α ⇒ zero (map β α) where
  def zero_value : map β α where
    zero_value = mk_map (λb. 0)
by truth

instance plus α ⇒ plus (map β α) where
  def add : map β α → map β α → map β α where
    add f g = mk_map (λb. apply f b + apply g b)
by truth

instance one α ⇒ one (map β α) where
  def one_value : map β α where
    one_value = mk_map (λb. 1)
by truth

instance times α ⇒ times (map β α) where
  def multiply : map β α → map β α → map β α where
    multiply f g = mk_map (λb. apply f b ⋅ apply g b)
by truth

instance additive_monoid α ⇒ additive_monoid (map β α) where
by (auto simp: zero_map.unfoldings plus_map.unfoldings additive_monoid.assoc)

instance additive_comm_monoid α ⇒ additive_comm_monoid (map β α) where
by (auto simp: plus_map.unfoldings additive_comm_monoid.comm)

instance multiplicative_monoid α ⇒ multiplicative_monoid (map β α) where
by (auto simp: one_map.unfoldings times_map.unfoldings multiplicative_monoid.assoc)

instance multiplicative_comm_monoid α ⇒ multiplicative_comm_monoid (map β α) where
by (auto simp: times_map.unfoldings multiplicative_comm_monoid.comm)

|}

(* The complex product draws on three independently constrained scalar
   operations, unlike a pointwise product with only a times dictionary. *)
let complex_definitions = {|theory ComplexContextInstances where

open Algebra.Field.Complete
open Algebra.Monoid
open Algebra.Repetition
open Algebra.Ring.Basic
open Arithmetic.Complex.Basic
open Arithmetic.Complex.Field
open Arithmetic.Integer.Basic

|}

(* A law of Archimedean fields, for use at a complete ordered field. *)
let archimedean_definitions = {|theory ArchimedeanContextInstances where

open Algebra.Field.Complete
open Algebra.Field.Ordered

lemma below_one:
  fixes α : {archimedean_field}
    and r : α
  assumes small: r < 1
  shows ¬(1 ≤ r)
by (rule less_not_le[OF small])

|}

(* A constant of commutative rings, a fact about it over two classes, and a
   laws to supply the fact to, for use at the complex numbers: one of fields,
   which the proof's own scalars also are, and one of a class only the
   complex numbers have, whose first premise another fact settles. *)
let two_class_definitions = {|theory TwoClassFacts where

open Algebra.Field.Basic
open Algebra.Field.Ordered
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
open Arithmetic.Complex.Basic
open Arithmetic.Complex.Field

def doubled_one : comm_ring α ⇒ α where
  doubled_one = 1 + 1

def special : comm_ring α ⇒ α → prop where
  special x = (x = 1 + 1)

lemma chosen:
  fixes α : {comm_ring, nontrivial_semiring}
  shows special (doubled_one : α)
by (simp add: special.def doubled_one.def)

lemma distinct:
  fixes α : {comm_ring, nontrivial_semiring}
  shows 0 ≠ (1 : α)
by (rule nontrivial_semiring.distinct_zero_one)

class field α ⇒ doubling α where
  satisfying
    doubled: (1 + 1) ⋅ (x : α) = x + x

instance linear_ordered_field α ⇒ doubling (complex α) where
by (auto simp: semiring.right_distrib)

def present : field α ⇒ α → prop where
  present x = (x ⋅ 1 = x)

lemma present_one:
  fixes α : {field}
  shows present (doubled_one : α)
by (simp add: present.def)

lemma split:
    fixes α : {field}
      and x : α
  assumes chosen: special x
  obtains r where x = r + r
proof -
  have x = 1 + 1
    using chosen
    by (simp add: special.def)
  then show ?thesis
    using that
    by blast
qed

lemma split_present:
    fixes α : {doubling}
      and x : α
  assumes present: present x
      and chosen: special x
  obtains r where x = r + r
by (rule split[OF chosen])

|}

(* A class can be provided by an instance rather than by extension: a
   grouping is associative by [instance grouping α ⇒ associative α], and the
   associative class's operation is the grouping's through that instance's
   equation.  A law stated for the weaker class reaches a goal's operation at
   a contextually instanced type only through that equation, used backwards
   after the pointwise instance's own. *)
let bridged = {|theory BridgedInstances where

class combining α where
  combine : α → α → α

class combining α ⇒ associative α where satisfying
  assoc: combine (combine x y) z = combine x (combine y z)

class associative α ⇒ commutative α where satisfying
  comm: combine x y = combine y x

class combining α ⇒ grouping α where satisfying
  assoc: combine (combine x y) z = combine x (combine y z)

class grouping α ⇒ comm_grouping α where satisfying
  comm: combine x y = combine y x

instance grouping α ⇒ associative α where
by (simp add: grouping.assoc)

instance comm_grouping α ⇒ commutative α where
by (simp add: comm_grouping.comm)

lemma left_comm:
  fixes α : {commutative}
  shows combine x (combine y z) = combine y (combine x z)
by (simp only: associative.assoc[symmetric] commutative.comm[of x y])

def combine_pointwise : comm_grouping α ⇒ (β → α) → (β → α) → β → α where
  combine_pointwise f g = (λb. combine (f b) (g b))

instance comm_grouping α ⇒ combining (β → α) where
  def combine : (β → α) → (β → α) → β → α where
    combine = combine_pointwise
by truth

instance comm_grouping α ⇒ grouping (β → α) where
by (auto simp: combining_fun.unfoldings combine_pointwise.def grouping.assoc)

instance comm_grouping α ⇒ comm_grouping (β → α) where
by (auto simp: combining_fun.unfoldings combine_pointwise.def comm_grouping.comm)

def conjoin : prop → prop → prop where
  conjoin p q = (p ∧ q)

instance combining prop where
  def combine : prop → prop → prop where
    combine = conjoin
by truth

instance grouping prop where
by (auto simp: combining_prop.unfoldings conjoin.def)

instance comm_grouping prop where
by (auto simp: combining_prop.unfoldings conjoin.def)

|}

let check_lemmas ?(definitions = pointwise) body = check_document theory (definitions ^ body ^ "\n")

let refuses ?definitions name ~message body =
  match check_lemmas ?definitions body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:message diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

let () =
  run "generic rules at actual complex instances do not identify distinct factors" (fun () ->
      refuses ~definitions:complex_definitions "complex operations do not identify distinct factors"
        ~message:"rule: the theorem's conclusion does not match the goal" {|lemma wrong_power:
  fixes α : {complete_ordered_field}
    and z w : complex α
  shows (z ⋅ w) ^ n = z ^ n ⋅ z ^ n
by (rule mul_power)|});
  (* A complete ordered field is Archimedean by an instance with a context,
     not by extension, so no superclass coercion leads from its dictionary
     to an Archimedean field's: a law of Archimedean fields meets its terms
     only at the instance applied to that dictionary, whose projections reach
     the field's operations by the instance's equations.  The order and the
     unit of the law take different routes from that instance, through its
     linear order and through its Archimedean ring. *)
  run "a law of a class an instance with a context provides refuses a mismatched premise" (fun () ->
      match check_lemmas ~definitions:archimedean_definitions {|lemma (at grade C) wrong:
  fixes α : {complete_ordered_field}
    and x : α
  assumes small: x ≤ 1
  shows ¬(1 ≤ x)
by (rule below_one[OF small])|} with
      | Error (diagnostic : Diagnostic.t) ->
          check ("a different comparison is refused: " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.fact_transformation")
      | Ok _ -> check "a different comparison is refused (accepted)" false);
  (* A fact over a sort of two classes has a premise equating the routes from
     their dictionaries to the shared ancestor.  Supplied to a law of a
     stronger class it is settled at projections of that law's dictionary,
     where the premise holds, so that no part of it stands between the fact
     and the law's premise; a fact about another term is still refused. *)
  run "a fact over two classes meets a premise over a stronger class" (fun () ->
      let use law = check_lemmas ~definitions:two_class_definitions ({|lemma use:
  fixes α : {linear_ordered_field}
  shows ∃r : complex α. (doubled_one : complex α) = r + r
proof -
  obtain r : complex α where (doubled_one : complex α) = r + r
    by (rule |} ^ law ^ {|)
  then show ?thesis
    by blast
qed|}) in
      List.iter (fun law ->
          match use law with
          | Ok _ -> ()
          | Error (diagnostic : Diagnostic.t) -> check (law ^ ": " ^ diagnostic.message) false)
        ["split[OF chosen]"; "split_present[OF present_one chosen]"];
      match use "split[OF distinct]" with
      | Error (diagnostic : Diagnostic.t) ->
          check ("another proposition is refused: " ^ Diagnostic.code_name diagnostic.code)
            (Diagnostic.code_name diagnostic.code = "proof.fact_transformation")
      | Ok _ -> check "another proposition is refused (accepted)" false);
  run "minimal contexts do not admit false applications of a generic law" (fun () ->
      List.iter (fun range ->
          refuses ~definitions:minimal_pointwise ("a repeated variable at " ^ range)
            ~message:"rule: the theorem's conclusion does not match the goal"
            ("lemma wrong:\n  fixes f g : " ^ range ^ "\n  shows f + g = g + g\nby (rule additive_comm_monoid.comm)"))
        ["map β α and α : {comm_semiring}"; "map β α and α : {comm_ring}"; "map ℕ ℕ"]);
  run "a law of a class provided by an instance does not fit a repeated variable at a contextual instance" (fun () ->
      List.iter (fun (range, fixes) ->
          let statement claim = "lemma law:\n  fixes " ^ fixes ^ "\n  shows " ^ claim ^ "\n" in
          refuses ~definitions:bridged ("a repeated variable at " ^ range)
            ~message:"rule: the theorem's conclusion does not match the goal"
            (statement "combine f (combine g h) = combine g (combine g h)" ^ "by (rule left_comm)");
          refuses ~definitions:bridged ("a repeated variable by commutativity at " ^ range)
            ~message:"rule: the theorem's conclusion does not match the goal"
            (statement "combine f g = combine g g" ^ "by (rule commutative.comm)"))
        ["an abstract range", "f g h : β → α and α : {comm_grouping}"; "propositions", "f g h : β → prop"]);
  (* The left side of a cast law names no operation at the carrier, so the
     match binds the carrier's ring dictionary and the right side keeps the
     route from it to each operation. *)
  run "simp only leaves a wrong goal after a law whose left side binds the carrier's dictionary" (fun () ->
      (match check_lemmas {|lemma cast_wrong:
  fixes x y : ℤ and α : {comm_ring}
  shows (of_int (x + y) : map β α) = of_int x + of_int y + of_int x
by (simp only: of_int_add)|} with
       | Error (diagnostic : Diagnostic.t) ->
           check ("a wrong statement is left: " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.incomplete")
       | Ok _ -> check "a wrong statement is left (accepted)" false));
  run "ring still refuses what does not hold at such an instance" (fun () ->
      refuses "not an identity of functions" ~message:"ring: the two sides differ, leaving" {|lemma wrong:
  fixes f g : map ℕ ℕ
  shows (f + g) ⋅ (f + g) = f ⋅ f + g ⋅ g
by ring|};
      refuses "nor of functions into an abstract range" ~message:"ring: the two sides differ, leaving" {|lemma wrong:
  fixes f g : map β α and α : {comm_semiring}
  shows (f + g) ⋅ (f + g) = f ⋅ f + g ⋅ g
by ring|});
  finish ()
