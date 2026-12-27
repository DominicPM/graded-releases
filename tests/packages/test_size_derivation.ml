(** The size of a datatype's values: its equations and the comparison of
    each child with its parent, at recursive, parametric and non-recursive
    datatypes; its use as a termination measure; and the refusals of a
    registration whose facts or terms do not have the expected shapes. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base, imports =
  match Library_fixture.load_all (Foundation.create bootstrap) [ "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.WellFounded" ] with
  | base :: imports -> base, imports
  | [] -> assert false

(* The registration of Arithmetic.Natural.Bounds, made in the example
   theory, which does not open the library's. *)
let registered = {|derivation size by structural_size where
  plus = ((+) : ℕ → ℕ → ℕ),
  less = ((<) : ℕ → ℕ → prop)
using Arithmetic.Natural.Comparison.less_suc_iff Arithmetic.Natural.Basic.le_add_left
  Arithmetic.Natural.Bounds.le_add_right Prelude.Order.le_trans Prelude.Order.le_refl

|}

let declared text = check_document ~imports base ("theory Example where\n\n" ^ text)

(* The fixture with lists registered as a container that records the total
   of its elements, for datatypes stored in lists. *)
let listed = lazy (match Library_fixture.load_all (Foundation.create bootstrap)
                           [ "Arithmetic.Natural.Bounds"; "Data.List.Basic"; "Data.List.Container"; "Data.Maybe.Container" ] with
  | base :: imports -> base, imports
  | [] -> assert false)

let checked text = declared (registered ^ text)

let fact theory name = Option.map (fun (fact : Theory.fact) -> fact.theorems) (Theory.find_fact theory (Ident.of_string name))

(* A statement on one line, as the printer lays it out in the theory. *)
let shown theory theorem =
  String.concat " " (List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n'
    (Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory)
       (Kernel.conclusion theorem)))))

let states theory name expected =
  match fact theory name with
  | Some theorems ->
      check (name ^ " is closed and intuitionistic") (List.for_all closed_constructive theorems);
      check_eq (name ^ " states its facts") ~show:(String.concat "\n") expected (List.map (shown theory) theorems)
  | None -> check (name ^ " is published") false

let tree = {|data tree α = Leaf | Node (tree α) α (tree α)
  deriving size

|}

let () =
  run "a recursive datatype with a parameter" (fun () ->
      let theory = (success (checked (tree ^ {|lemma smaller: shows tree.size l < tree.size (Node l x r)
by (rule tree.size_child(1))
|}))).theory in
      states theory "Example.tree.size.simps"
        [ "tree.size Leaf = Suc Zero";
          "∀x1 x2 x3. tree.size (Node x1 x2 x3) = Suc (tree.size x1 + tree.size x3)" ];
      states theory "Example.tree.size_child"
        [ "∀x1 x2 x3. tree.size x1 < tree.size (Node x1 x2 x3)";
          "∀x1 x2 x3. tree.size x3 < tree.size (Node x1 x2 x3)" ]);
  run "three recursive fields and one" (fun () ->
      let theory = (success (checked {|data ternary = Tip | Branch ternary ternary ternary | Step ternary
  deriving size
|})).theory in
      states theory "Example.ternary.size.simps"
        [ "ternary.size Tip = Suc Zero";
          "∀x1 x2 x3. ternary.size (Branch x1 x2 x3) = Suc (ternary.size x1 + (ternary.size x2 + ternary.size x3))";
          "∀x1. ternary.size (Step x1) = Suc (ternary.size x1)" ];
      check "each child of each constructor is compared"
        (Option.map List.length (fact theory "Example.ternary.size_child") = Some 4));
  run "a datatype without recursion has size one and no children" (fun () ->
      let theory = (success (checked "data pair_of α = Both α α\n  deriving size\n")).theory in
      states theory "Example.pair_of.size.simps" [ "∀x1 x2. pair_of.size (Both x1 x2) = Suc Zero" ];
      check "no child fact is published" (fact theory "Example.pair_of.size_child" = None));
  run "the size measures a recursion that descends two levels" (fun () ->
      let theory = (success (checked (tree ^ {|fun left_spine : tree α → ℕ where
  left_spine Leaf = Zero |
  left_spine (Node Leaf x r) = Suc Zero |
  left_spine (Node (Node l y m) x r) = Suc (Suc (left_spine l))
termination relation (Arithmetic.Natural.WellFounded.measure tree.size)
by (auto intro: Prelude.Order.less_trans tree.size_child)
|}))).theory in
      (* The equations are one closed theorem, a conjunction of the three
         clauses: the recursion through the grandchild was accepted. *)
      check "the three equations are proved, closed and intuitionistic"
        (match fact theory "Example.left_spine.simps" with
         | Some [theorem] ->
             closed_constructive theorem && List.length (Syntax.strip_conjunctions (Kernel.conclusion theorem)) = 3
         | Some _ | None -> false));
  run "an adopted size is refused" (fun () ->
      fails_reporting "adoption" "deriving size for tree α: the size is defined by the derivation, not adopted"
        (fun () -> success (declared ("data tree α = Leaf | Node (tree α) α (tree α)\n\nfun count : tree α → ℕ where\n"
                                      ^ "  count Leaf = Zero |\n  count (Node l x r) = count l\n\n" ^ registered
                                      ^ "deriving size for tree where\n  size = count\nusing count.simps\n"))));
  run "a datatype stored in a list counts the sizes of the values it stores" (fun () ->
      let base, imports = Lazy.force listed in
      let nested text = check_document ~imports base ("theory Example where\n\nimport Data.List.Basic as List\n\n" ^ registered ^ text) in
      let theory = (success (nested {|data rose α = Node α (List.list (rose α)) | Pair (rose α) (List.list (rose α)) (rose α)
  deriving size

lemma below: assumes List.member t ts shows rose.size t < rose.size (Node x ts)
using assms by (rule rose.size_member(1))
|})).theory in
      states theory "Example.rose.size.simps"
        [ "∀x1 x2. rose.size (Node x1 x2) = Suc (Data.List.Container.total (List.map rose.size x2))";
          "∀x1 x2 x3. rose.size (Pair x1 x2 x3) = Suc (rose.size x1 + (Data.List.Container.total (List.map rose.size x2) + rose.size x3))" ];
      states theory "Example.rose.size_child"
        [ "∀x1 x2 x3. rose.size x1 < rose.size (Pair x1 x2 x3)";
          "∀x1 x2 x3. rose.size x3 < rose.size (Pair x1 x2 x3)" ];
      states theory "Example.rose.size_member"
        [ "∀x1 x2 t. List.member t x2 ⇒ rose.size t < rose.size (Node x1 x2)";
          "∀x1 x2 x3 t. List.member t x2 ⇒ rose.size t < rose.size (Pair x1 x2 x3)" ];
      fails_reporting "a container without a total is refused"
        "deriving size for shrub α: the container of Data.Maybe.Basic.maybe (shrub α) records no total of its elements"
        (fun () -> success (nested "data shrub α = Twig α (Data.Maybe.Basic.maybe (shrub α))\n  deriving size\n")));
  run "a registration is checked by the shapes of its vocabulary" (fun () ->
      fails_reporting "a missing fact is named by its statement"
        "structural_size: the facts cited do not prove ∀m n. m < Suc (m + n)"
        (fun () -> success (declared "derivation size by structural_size where\n  plus = ((+) : ℕ → ℕ → ℕ),\n  less = ((<) : ℕ → ℕ → prop)\nusing Prelude.Order.le_refl\n"));
      fails_reporting "an order of the wrong type is refused"
        "structural_size: less must have type ℕ → ℕ → prop, not ℕ → ℕ → ℕ"
        (fun () -> success (declared "derivation size by structural_size where\n  plus = ((+) : ℕ → ℕ → ℕ),\n  less = ((+) : ℕ → ℕ → ℕ)\n")));
  finish ()
