(** Derivations: registration by shape, structural equality at datatypes of
    each shape, placement, grades and the registry across imports. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Library_fixture.load (Foundation.create bootstrap) "Data.Boolean.Basic"

(* The naturals ordered decidably, for the order derivation. *)
let ordered = lazy (Library_fixture.load (Foundation.create bootstrap) "Arithmetic.Natural.Decision")

(* The library's order classes, with their derivation registered here. *)
let order_registration = {|theory Example where
open Data.Boolean.Basic
open Order.Linear

derivation decidable_order by lexicographic_order where
  truth = True,
  falsity = False,
  conjunction = conjunction,
  disjunction = disjunction,
  negation = negate,
  reflection = lift
using lift.simps lift_conjunction lift_disjunction lift_negate

|}

let ordered_document text = check_document (Lazy.force ordered) (order_registration ^ text)

(* The ordered naturals with lists registered as a container that records a
   comparison of its elements, for datatypes stored in lists, and options,
   which record none. *)
let listed_ordered = lazy (
  let foundation = Foundation.create bootstrap in
  Theory.import ~name:(Theory_name.of_string "Listed") foundation
    (Library_fixture.load_all foundation [ "Arithmetic.Natural.Decision"; "Data.Boolean.Basic"; "Data.List.Container"; "Data.Maybe.Container"; "Order.Linear" ]))

let listed_ordered_document text = check_document (Lazy.force listed_ordered) (order_registration ^ text)

(* The finite index types, with the derivation registered by their class,
   and the derivation of equality that unions and images need. *)
let indexed = lazy (
  let foundation = Foundation.create bootstrap in
  Theory.import ~name:(Theory_name.of_string "Indexed") foundation
    (Library_fixture.load_all foundation
       [ "Data.Nat.Equality"; "Foundations.DecidableEquality"; "Sets.Finite.Index"; "Sets.Finite.IndexInstances";
         "Sets.Finite.Set"; "Sets.Set.Basic" ]))

let indexed_document text = check_document (Lazy.force indexed) ({|theory Example where
open Data.Boolean.Basic
open Foundations.DecidableEquality
open Sets.Finite.Index
open Sets.Finite.IndexInstances
open Sets.Finite.Set
open Sets.Set.Basic

|} ^ text)

let class_declaration = {|theory Example where
open Data.Boolean.Basic

class decides α where
  test : α → α → bool
  satisfying
    reflects: lift (test x y) = (x = y)

|}

(* A class of decidable equality of its own, so that the derivation is
   reached through its shape and not through the library's class. *)
let registration = {|derivation decides by structural_equality where
  truth = True,
  falsity = False,
  conjunction = conjunction,
  reflection = lift
using lift.simps lift_conjunction

|}

(* The class at the numbers and the truth values, which most fields use. *)
let numbers = "deriving decides for nat\n\nderiving decides for bool\n\n"

let checked text = check_document base (class_declaration ^ registration ^ text)

(* The fixture with lists registered as a container that records a test of
   its elements, for datatypes stored in lists, and options, which record
   none. *)
let listed = lazy (
  let foundation = Foundation.create bootstrap in
  Theory.import ~name:(Theory_name.of_string "Listed") foundation
    (Library_fixture.load_all foundation [ "Data.Boolean.Basic"; "Data.List.Container"; "Data.Maybe.Container" ]))

let listed_document text = check_document (Lazy.force listed) (class_declaration ^ registration ^ numbers ^ text)

(* A statement on one line, as the printer lays it out in the theory. *)
let shown theory theorem =
  String.concat " " (List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n'
    (Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory)
       (Kernel.conclusion theorem)))))

(* A type with a written instance, declared before the derivation. *)
let marked = {|data mark = Mark

instance decides mark where
  def test : mark → mark → bool where
    test x y = True
by (cases x; cases y; simp add: test.def)

|}

let fact theory name = Theory.find_fact theory (Ident.of_string name)

let registry theory = Environment.derivations (Environment.create (Theory.environment theory))

let refused name expected text = fails_reporting name expected (fun () -> success (checked text))

let () =
  run "a derivation registers its checked vocabulary" (fun () ->
      let result = success (checked "") in
      match Derivation_registry.of_class (registry result.theory) (Ident.of_string "Example.decides") with
      | Some registration ->
          check "the handler is recorded" (registration.handler = "structural_equality");
          check "the method is recorded" (List.mem_assoc "method" registration.terms);
          check "the law is recorded" (List.mem_assoc "reflection" registration.facts)
      | None -> check "the class's derivation is registered" false);
  run "a registration is checked by the shapes of its vocabulary" (fun () ->
      let declared text = success (check_document base (class_declaration ^ text)) in
      fails_reporting "a term of the wrong type is refused" "conjunction must have type bool → bool → bool, not bool → bool"
        (fun () -> declared "derivation decides by structural_equality where\n  truth = True,\n  falsity = False,\n  conjunction = negate,\n  reflection = lift\nusing lift.simps lift_conjunction\n");
      fails_reporting "a missing fact is named by its shape" "no fact given rewrites lift (a && b) to lift a ∧ lift b"
        (fun () -> declared "derivation decides by structural_equality where\n  truth = True,\n  falsity = False,\n  conjunction = conjunction,\n  reflection = lift\nusing lift.simps\n");
      fails_reporting "an unbound role is named" "the role reflection, the proposition a test value reflects, is not bound"
        (fun () -> declared "derivation decides by structural_equality where\n  truth = True,\n  falsity = False,\n  conjunction = conjunction\nusing lift.simps lift_conjunction\n");
      fails_reporting "an unknown handler is refused" "there is no handler structural; the handlers are structural_equality"
        (fun () -> declared "derivation decides by structural\n"));
  run "an enumeration is compared by its index" (fun () ->
      refused "the index's instance is asked for"
        "deriving decides for suit: an enumeration is compared by its index: import the decides instance at ℕ"
        "data suit = Clubs | Diamonds | Hearts | Spades\n  deriving decides\n";
      let result = success (checked (numbers ^ {|data suit = Clubs | Diamonds | Hearts | Spades
  deriving decides
|})) in
      check "the test is defined through the index" (Option.is_some (fact result.theory "Example.decides_suit.test.def"));
      check "the comparisons of two constructors are a procedure evaluating each as it arises, not a quadratic list"
        (fact result.theory "Example.decides_suit.simps" = None
         && Theory.resolve_procedure result.theory (Ident.of_string "Example.decides_suit.simps") <> None));
  run "a datatype stored in a container without a test is refused" (fun () ->
      fails_reporting "the container is named"
        "deriving decides for shrub α: the container of Data.Maybe.Basic.maybe (shrub α) records no test of its elements"
        (fun () -> success (listed_document "data shrub α = Twig α (Data.Maybe.Basic.maybe (shrub α))\n  deriving decides\n")));
  run "a parameter's instance becomes the instance's context" (fun () ->
      let result = success (checked (numbers ^ {|data box α = Box α | Empty
  deriving decides

data tag α = Tag bool
  deriving decides

lemma boxes: shows test (Box Zero) (Box Zero) = True by simp
|})) in
      let syntax = Theory.syntax result.theory in
      let shown name = Printer.string_of_type (Printer.options syntax) (Kernel.constant_type (Theory.signature result.theory) name) in
      check "a field at the parameter asks for its instance" (shown "Example.decides_box" = "Example.decides α → Example.decides (Example.box α)"
                                                             || (prerr_endline (shown "Example.decides_box"); false));
      check "a phantom parameter asks for nothing" (shown "Example.decides_tag" = "Example.decides (Example.tag α)"
                                                    || (prerr_endline (shown "Example.decides_tag"); false)));
  run "a field without an instance is refused" (fun () ->
      refused "the field and its type are named"
        "deriving decides for function: Apply has a field of type ℕ → ℕ"
        (numbers ^ "data function = Apply (nat → nat)\n  deriving decides\n"));
  run "an instance is derived once" (fun () ->
      refused "a second derivation is refused" "decides is already derived for nat"
        (numbers ^ "deriving decides for nat\n");
      fails_reporting "an instance is not adopted" "an instance of decides is derived, not adopted"
        (fun () -> success (check_document base (class_declaration ^ marked ^ registration
                                                 ^ "deriving decides for mark where\n  decides = negate\n")));
      fails_reporting "a written instance is not replaced" "the instance Example.decides_mark is already declared" (fun () ->
          success (check_document base (class_declaration ^ marked ^ registration ^ "deriving decides for mark\n"))));
  run "a derivation reaches no further than its grade" (fun () ->
      (* The written instance tests through a specification of grade C,
         and so records that grade. *)
      let classical = {|data secret = Secret

lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast

specification hidden : secret → bool where hidden s = True ∧ (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; auto; witness (λs : secret. True); auto)

instance (at grade C) decides secret where
  def test : secret → secret → bool where
    test x y = hidden x
by (cases x; cases y; simp add: test.def hidden.spec)

data wrapper = Wrap secret
|} in
      let declared text = success (check_document base (class_declaration ^ classical ^ registration ^ text)) in
      fails_reporting "a classical field instance is named" "decides_secret (C) is beyond the bound I; derive it at a stronger grade"
        (fun () -> declared "deriving decides for wrapper\n");
      ignore (declared "deriving (at grade C) decides for wrapper\n"));
  run "a type declared together with others derives nothing" (fun () ->
      fails_reporting "the group is named" "deriving decides for up: up is declared together with down; types declared together derive nothing"
        (fun () -> success (check_document base (class_declaration ^ "data up = Up down | Top and down = Down up | Bottom\n\n"
                                                 ^ registration ^ "deriving decides for up\n"))));
  run "a datatype declared after its derivation asks for it in its declaration" (fun () ->
      refused "the standalone form is refused"
        "colour is declared in this theory after decides is registered; write deriving decides at the end of its declaration"
        "data colour = Red | Green\n\nderiving decides for colour\n");
  run "the registries of imports are joined" (fun () ->
      let result = success (checked "") in
      let state = registry result.theory in
      check "a registration joins with itself"
        (List.length (Derivation_registry.registrations (Derivation_registry.merge [ state; state ]))
         = List.length (Derivation_registry.registrations state));
      let original = Option.get (Derivation_registry.of_class state (Ident.of_string "Example.decides")) in
      let signature = Theory.signature result.theory in
      let different = Derivation_registry.registration signature ~name:original.name ~type_class:original.type_class
          ~handler:original.handler ~terms:(List.filter (fun (role, _) -> role <> "method") original.terms)
          ~facts:original.facts in
      let other = Derivation_registry.register Derivation_registry.empty different in
      check "two registrations of one name conflict"
        (match Derivation_registry.merge [ state; other ] with
         | _ -> false
         | exception Context_merge.Conflict _ -> true));
  run "a datatype stored in a list is ordered through the list's comparison" (fun () ->
      let result = success (listed_ordered_document {|open Data.List.Basic

data rose α = Node α (list (rose α))
  deriving decidable_order

lemma fewer_children: shows Node Zero Nil ≤ Node Zero (Cons (Node Zero Nil) Nil) by simp

lemma more_children: shows ¬Node Zero (Cons (Node Zero Nil) Nil) ≤ Node Zero Nil by simp

lemma antisymmetric_rose: fixes x y : rose nat assumes x ≤ y and y ≤ x shows x = y
  using assms by (rule order.antisym)

lemma total_rose: fixes x y : rose nat shows x ≤ y ∨ y ≤ x by (rule le_total)
|}) in
      (match fact result.theory "Example.decidable_order_rose.lexicographic.simps" with
       | Some fact ->
           check "the equations are published closed and intuitionistic" (List.for_all closed_constructive fact.theorems);
           check_eq "the equation compares the children through the list's comparison" ~show:(String.concat "\n")
             [ "∀(decidable_order_a : decidable_order α) x1 x2 y s. decidable_order_rose.lexicographic (Node x1 x2) y s = (case y of Node z1 z2 ⇒ notb z1 ≤? x1 || x1 ≤? z1 && Data.List.Container.compare_by decidable_order_rose.lexicographic x2 z2 s)" ]
             (List.map (shown result.theory) fact.theorems)
       | None -> check "the equations are published" false));
  run "a datatype stored in a container without a comparison is refused" (fun () ->
      fails_reporting "the container is named"
        "deriving decidable_order for shrub α: the container of Data.Maybe.Basic.maybe (shrub α) records no comparison of its elements"
        (fun () -> success (listed_ordered_document "data shrub α = Twig α (Data.Maybe.Basic.maybe (shrub α))\n  deriving decidable_order\n")));
  run "an order is derived only where it can be" (fun () ->
      fails_reporting "a field without an order is refused" "deriving decidable_order for function: Apply has a field of type ℕ → ℕ"
        (fun () -> success (ordered_document "data function = Apply (nat → nat)\n  deriving decidable_order\n"));
      fails_reporting "a written part of the chain is refused" "the instance Example.preorder_mark is already declared"
        (fun () -> success (check_document (Lazy.force ordered) {|theory Example where
open Data.Boolean.Basic
open Order.Linear

data mark = Mark

instance preorder mark where
  def le : mark → mark → prop where
    le x y = ⊤
by (simp add: le.def)

derivation decidable_order by lexicographic_order where
  truth = True,
  falsity = False,
  conjunction = conjunction,
  disjunction = disjunction,
  negation = negate,
  reflection = lift
using lift.simps lift_conjunction lift_disjunction lift_negate

deriving decidable_order for mark
|})));
  run "a parameter's index becomes the instance's context" (fun () ->
      let result = success (indexed_document {|data box α = Box α | Nothing
  deriving (eq, finite_index)
|}) in
      let syntax = Theory.syntax result.theory in
      let shown =
        Printer.string_of_type (Printer.options syntax) (Kernel.constant_type (Theory.signature result.theory) "Example.finite_index_box")
        |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      check "the instance asks for an index at the parameter"
        (shown = "Sets.Finite.Index.finite_index α → Sets.Finite.Index.finite_index (Example.box α)"
         || (prerr_endline shown; false)));
  run "an index is derived only where the values are finitely many" (fun () ->
      fails_reporting "a recursive datatype is refused" "deriving finite_index for numbers: it is recursive"
        (fun () -> success (indexed_document "data numbers = Empty | Push bool numbers\n  deriving (eq, finite_index)\n"));
      fails_reporting "a field without an index is refused"
        "deriving finite_index for counter: Count has a field of type ℕ"
        (fun () -> success (indexed_document "data counter = Count nat\n  deriving finite_index\n"));
      fails_reporting "an image needs the datatype's equality" "deriving finite_index for flags: its values form a union or an image"
        (fun () -> success (indexed_document "data flags = Flags bool bool\n  deriving finite_index\n")));
  finish ()
