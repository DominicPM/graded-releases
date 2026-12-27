(** Constructor views of codata: their registry, and the match interface
    through which their constructors are taken apart like a datatype's.

    A view is assembled here from a datatype's own constructors, exhaustion,
    distinctness and case analysis, which have exactly the shapes a view
    records; the interface reads only those, so it treats the stand-in as it
    treats a view. *)
open Graded
open Check
open Kernel

let bootstrap = Bootstrap.create ()

(* The synthetic prelude, whose natural numerals number the enumerations
   a codatatype's layers declare. *)
let base = Numeral_prelude.over (Foundation.create bootstrap)

let theory =
  (success (check_document base "theory Example where\n\ndata shade = Light | Dark | Mixed shade shade\n")).theory

let syntax = Theory.syntax theory

let shades = Datatype_registry.datatype_of_constructor syntax.datatypes (Ident.of_string "Example.Light")

let eliminator = shades.eliminator

let constructors = List.map (fun (c : Datatype_registry.constructor) -> c.constant) shades.constructors

let view ?(codata = "Example.shade") ?(exhaust = shades.cases) ?(constructors = constructors) () =
  Codata_view.make ~codata:(Ident.of_string codata) ~ty:shades.ty ~observation:eliminator.combinator
    ~layer:(Ident.of_string "Example.shade") ~constructors ~case:eliminator.combinator ~view_constructors:[] ~exhaust
    ~distinct:(Datatype_registry.distinct shades) ~injective:shades.injective ~case_simps:eliminator.equations
    ~case_view:shades.cases ~extensional:shades.induct

let with_view view = { syntax with views = Codata_view.register syntax.views view }

let () =
  run "a view's constructors are taken apart through the view" (fun () ->
      let view = view () in
      let interface = Match_tree.interface_syntax (with_view view) shades.ty "Example.Mixed" in
      check "the interface is the view's" (match interface.source with Match_tree.View _ -> true | Datatype _ -> false);
      check_eq "the constructors in declared order" ~show:(String.concat " ") [ "Example.Light"; "Example.Dark"; "Example.Mixed" ]
        (List.map (fun c -> fst (Syntax.destruct_constant c)) interface.constructors);
      check "the case analysis is the view's" (interface.operator = Some (fst (Syntax.destruct_constant eliminator.combinator)));
      check "the arity is read from the constructor's type" (Match_tree.arity interface (List.nth constructors 2) = 2);
      check "the exhaustion is the view's" (Syntax.compare_thm interface.exhaustion shades.cases = 0);
      let facts = Match_tree.case_facts interface shades.ty in
      check "a view's case facts state its distinctness, injectivity and exhaustion"
        (List.length facts.rules = List.length (Datatype_registry.distinct shades) + List.length shades.injective + 1
         && Option.is_none facts.distinctness);
      refused_with "structural recursion over a view is refused"
        "Example.shade is codata, which has no structural recursion: define the function by cofun"
        (fun () -> ignore (Match_tree.datatype interface));
      let plain = Match_tree.interface_syntax syntax shades.ty "Example.Mixed" in
      check "without a view the datatype is analysed" (match plain.source with Match_tree.Datatype _ -> true | View _ -> false));
  run "a view is checked when it is made" (fun () ->
      refused_reporting "exhaustion over the constructors in another order"
        "view of Example.shade: exhaust must state that every value is one of the constructors, in order"
        (fun () -> ignore (view ~constructors:(List.rev constructors) ()));
      let hypothesis = assume (conclusion shades.cases) in
      refused_reporting "a fact with a hypothesis" "view of Example.shade: its facts must be closed and free of hypotheses"
        (fun () -> ignore (view ~exhaust:hypothesis ())));
  run "the registry keeps one view per codata type and per constructor" (fun () ->
      let first = view () in
      let state = Codata_view.register Codata_view.empty first in
      check "the view is found by its codata" (Option.is_some (Codata_view.find state (Ident.of_string "Example.shade")));
      check "the view is found by a constructor"
        (Option.is_some (Codata_view.of_constructor state (Ident.of_string "Example.Dark")));
      refused_reporting "a second view of the type" "codata Example.shade already has a view"
        (fun () -> ignore (Codata_view.register state first));
      refused_reporting "a constructor of two views" "the constructor Example.Light already belongs to the view of Example.shade"
        (fun () -> ignore (Codata_view.register state (view ~codata:"Example.other" ())));
      check "identical imports coalesce"
        (List.length (Codata_view.entries (Codata_view.merge [ state; Codata_view.register Codata_view.empty (view ()) ])) = 1));
  run "codata observed only by a datatype's layer is declared with constructors" (fun () ->
      fails_reporting "the observation form of a layer"
        "codata lazy_list observes only a layer of the datatype Lists.step: declare it with constructors instead, \
         as codata lazy_list α = Done | More …, whose layer the declaration makes"
        (fun () -> ignore (success (check_document base {|theory Lists where
data step α σ = Done | More α σ
codata lazy_list α where view : step α (lazy_list α)
|})));
      ignore (success (check_document base {|theory Lists where
data step α σ = Done | More α σ
codata nested α where view : step α (step α (nested α))
codata loop where next : loop
|})));
  run "a constructor's field holds the codata only directly" (fun () ->
      fails_reporting "the codata inside another type"
        "codata: a constructor's field may hold Lists.rose only directly, not inside another type"
        (fun () -> ignore (success (check_document base {|theory Lists where
data pair α = Pair α α
codata rose α = Leaf | Node α (pair (rose α))
|}))));
  run "codata of empty fields is inhabited through its first constructor" (fun () ->
      (* The search finds no layer of the codata, whose every constructor
         holds an empty field: the first constructor's recursive field needs
         no inhabitant, which corecursion supplies, and its other a premise. *)
      let checked = success (check_document base {|theory Lists where
type empty = {p : prop | ⊥} via represent
codata waiting = Wait empty waiting | Stop empty empty
|}) in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "Lists.waiting.inhabited")).theorems in
      let empty = Kernel.make_type (Theory.signature checked.theory) ("Lists.empty", []) in
      check "the empty field of the first constructor is the only premise"
        (match Syntax.strip_implications (conclusion theorem) with
         | [ premise ], inhabited ->
             type_equal (type_of (fst (Syntax.destruct_exists premise))) empty && Syntax.is_exists inhabited
         | _ -> false);
      check "the inhabitance is closed and constructive"
        (hypotheses theorem = [] && grade theorem = World.intuitionistic));
  run "case takes a view apart by its constructors" (fun () ->
      let checked = success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)

def head : α → lazy_list α → α where
  head default xs = (case xs of Done ⇒ default | More x rest ⇒ x)

def second : α → lazy_list α → α where
  second default xs = (case xs of More x (More y rest) ⇒ y | _ ⇒ default)

fun first : α → lazy_list α → α where
  first d Done = d |
  first d (More x xs) = x

lemma first_more: shows first d (More x xs) = x by simp

lemma head_more: shows head d (More x xs) = x by (simp add: head.def)
lemma head_done: shows head d Done = d by (simp add: head.def)
lemma second_more: shows second d (More x (More y ys)) = y by (simp add: second.def)
lemma second_one: shows second d (More x Done) = d by (simp add: second.def)
|}) in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "Lists.second_one")).theorems in
      check "the equations hold constructively" (grade theorem = World.intuitionistic));
  run "cofun equations in constructor form" (fun () ->
      let checked = success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)

cofun repeat : α → lazy_list α where
  repeat x = More x (repeat x)

cofun map : (α → β) → lazy_list α → lazy_list β where
  map f xs = (case xs of Done ⇒ Done | More x rest ⇒ More (f x) (map f rest))

cofun append : lazy_list α → lazy_list α → lazy_list α where
  append xs ys = (case xs of Done ⇒ ys | More x rest ⇒ More x (append rest ys))

cofun seconds : lazy_list α → lazy_list α where
  seconds xs = (case xs of More x (More y rest) ⇒ More y (seconds rest) | _ ⇒ Done)

cofun copy : lazy_list α → lazy_list α where
  copy Done = Done |
  copy (More x xs) = More x (copy xs)

cofun skip : lazy_list α → lazy_list α where
  lazy_list.view (skip Done) = lazy_list.layer.Done |
  lazy_list.view (skip (More x xs)) = lazy_list.view xs

lemma map_unfolds:
  shows map f xs = (case xs of Done ⇒ Done | More x rest ⇒ More (f x) (map f rest))
by (rule map.equations)

lemma repeat_unfolds: shows repeat x = More x (repeat x) by (rule repeat.equations)
lemma append_done: shows append Done ys = ys by (auto intro: lazy_list.extensional)
|}) in
      let theory = checked.theory in
      let fact name = (Theory.fact theory (Ident.of_string ("Lists." ^ name))).theorems in
      let show theorem =
        Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory) (conclusion theorem) in
      check_eq "the observation is the simplification rule" ~show:Fun.id
        "∀x. lazy_list.view (repeat x) = lazy_list.layer.More x (repeat x)" (show (List.hd (fact "repeat.simps")));
      check_eq "the equation as written is restated" ~show:Fun.id "∀x. repeat x = More x (repeat x)"
        (show (List.hd (fact "repeat.equations")));
      check_eq "a case analysis is restated, and printed as a case expression" ~show:Fun.id
        "∀f xs.\n  map f xs = (case xs of Done ⇒ Done | More x rest ⇒ More (f x) (map f rest))"
        (show (List.hd (fact "map.equations")));
      check "every equation is constructive" (List.for_all (fun theorem ->
          hypotheses theorem = [] && grade theorem = World.intuitionistic)
          (List.concat_map fact [ "copy.equations"; "repeat.equations"; "map.equations"; "append.equations"; "seconds.equations" ])));
  run "a cofun clause may return its codata input unchanged" (fun () ->
      let checked = success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)

cofun keep : lazy_list α → lazy_list α → lazy_list α where
  keep (More x r) (More y s) = More x (keep r s) |
  keep r s = r
|}) in
      let fact name = (Theory.fact checked.theory (Ident.of_string ("Lists." ^ name))).theorems in
      let equations = List.concat_map Logic.conjuncts (fact "keep.equations") in
      check "the fallthrough is restated constructively for every completed pattern"
        (List.length equations = 3 && List.for_all (fun theorem ->
             hypotheses theorem = [] && grade theorem = World.intuitionistic) equations);
      fails_reporting "a fallthrough that calls the function unguarded is still refused"
        "cofun: recursive calls must be guarded by certified layer constructors or maps"
        (fun () -> ignore (success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)

cofun swap : lazy_list α → lazy_list α → lazy_list α where
  swap (More x r) (More y s) = More x (swap r s) |
  swap r s = swap s r
|}))));
  run "a productivity proof specifies equations in constructor form by their observations" (fun () ->
      let checked = success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)
cofun same : lazy_list α → lazy_list α where
  same xs = xs
productivity
proof (unique)
  show ∃f : lazy_list α → lazy_list α. ∀xs. lazy_list.view (f xs) = lazy_list.view xs
    by (witness (λxs : lazy_list α. xs); simp)
next
  show ∀f g : lazy_list α → lazy_list α.
      (∀xs. lazy_list.view (f xs) = lazy_list.view xs) ∧ (∀xs. lazy_list.view (g xs) = lazy_list.view xs) ⇒ f = g
    by (intro; ext; auto intro: lazy_list.extensional)
qed
lemma same_is: shows same xs = xs by (rule same.equations)
|}) in
      let fact name = (Theory.fact checked.theory (Ident.of_string ("Lists." ^ name))).theorems in
      check "the specified equation proves a closed constructive theorem"
        (List.for_all closed_constructive (fact "same_is") && fact "same_is" <> []);
      check "the equation as written follows from the proved observations"
        (List.for_all (fun theorem -> hypotheses theorem = []) (fact "same.equations")
         && fact "same.equations" <> []));
  run "a fun recursing over a view is refused" (fun () ->
      fails_reporting "structural recursion over codata"
        "Lists.lazy_list is codata, which has no structural recursion: define the function by cofun"
        (fun () -> ignore (success (check_document base {|theory Lists where
codata lazy_list α = Done | More α (lazy_list α)
fun last : α → lazy_list α → α where
  last d Done = d |
  last d (More x xs) = last x xs
|}))));
  run "constructor form needs codata with constructors" (fun () ->
      fails_reporting "constructor form into observational codata"
        "cofun: an equation in constructor form needs codata declared with constructors, which Lists.stream is not"
        (fun () -> ignore (success (check_document base {|theory Lists where
codata stream α where head : α, tail : stream α
cofun repeat : α → stream α where
  repeat x = repeat x
|}))));
  finish ()
