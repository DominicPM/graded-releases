(** Codata types without an external contract are native lazy types: a
    layer of their observations computed on demand. An observation forces
    one layer and reads one field. A corecursive construction is presented
    by one checked equation for each observation of its result. *)
open Graded
open Graded_codegen
open Check
open Codegen_check

let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "CodataCodegen" {|theory CodataCodegen where

import Arithmetic.Natural.Subtraction
import Data.List.Basic as List
import Data.List.Container
import Data.Maybe.Basic as Maybe
import Language.Extraction.Recursion

/// An infinite sequence.
codata stream α where
  /// The first element.
  head : α,
  /// The remaining elements.
  tail : stream α

/// An infinite tree with one child for each index.
codata tree α ι where
  /// The label at the root.
  label : α,
  /// The subtree at an index.
  child : ι → tree α ι

/// The second element of a stream.
def second : stream α → α where
  second s = head (tail s)

/// The label of the child at an index.
def child_label : tree α ι → ι → α where
  child_label t i = label (child t i)

/// A stream with one more element in front.
cofun prepend : α → stream α → stream α where
  head (prepend x s) = x |
  tail (prepend x s) = s

/// A tree with a new root label over the children of another.
cofun graft : α → tree α ι → tree α ι where
  label (graft x t) = x |
  child (graft x t) i = child t i

/// No children, or a pair of them.
data branches α
  /// No children.
  = Tip
  /// A left and a right child.
  | Fork α α

/// A labelled tree, each node a leaf or with two children.
codata binary α where
  /// The label at the root.
  node_label : α,
  /// The children of the root.
  children : branches (binary α)

/// The same tree with every pair of children exchanged.
cofun mirror : binary α → binary α where
  node_label (mirror t) = node_label t |
  children (mirror t) = (case children t of Tip ⇒ Tip | Fork l r ⇒ Fork (mirror r) (mirror l))

/// The label of the left child, or the root's label at a leaf.
def left_label : binary α → α where
  left_label t = (case children t of Tip ⇒ node_label t | Fork l r ⇒ node_label l)

/// Apply a function at every position.
cofun map : (α → β) → stream α → stream β where
  head (map f s) = f (head s) |
  tail (map f s) = map f (tail s)

/// The tree with one label everywhere.
cofun everywhere : α → tree α ι where
  label (everywhere x) = x |
  child (everywhere x) i = everywhere x

/// A sequence that may stop.
codata sequence α
  /// The sequence has stopped.
  = Stop
  /// One element and the rest.
  | Next α (sequence α)

/// The first element, or a default once the sequence has stopped.
fun first_or : α → sequence α → α where
  first_or d Stop = d |
  first_or d (Next x rest) = x

/// The rest of a sequence, which stays stopped.
fun rest : sequence α → sequence α where
  rest Stop = Stop |
  rest (Next x more) = more

/// Apply a function to each element, stopping where the sequence stops.
cofun transform : (α → β) → sequence α → sequence β where
  transform f Stop = Stop |
  transform f (Next x more) = Next (f x) (transform f more)

/// A tree with a finite list of children at every node.
codata rose α where
  /// The label at the root.
  rose_label : α,
  /// The children, in order.
  offspring : List.list (rose α)

/// Grow a rose tree from a state, labelling and branching each node by it.
cofun grow : (σ → α) → (σ → List.list σ) → σ → rose α where
  rose_label (grow output transition s) = output s |
  offspring (grow output transition s) = List.map (grow output transition) (transition s)

/// A tree with an optional child at every index.
codata shrub α ι where
  /// The label at the root.
  shrub_label : α,
  /// The child at an index, if present.
  sprout : ι → Maybe.maybe (shrub α ι)

/// A final answer, or a question continued by its reply.
data move α ρ σ
  /// A final answer.
  = Answer α
  /// A question, continued by its reply.
  | Ask (ρ → σ)

/// An exchange that may ask questions without end.
codata exchange α ρ where
  /// The next move.
  move_of : move α ρ (exchange α ρ)

/// A finite dialogue: an answer, or a question continued by its reply.
data prompt α ρ
  /// A final answer.
  = Done α
  /// A question, continued by its reply.
  | Query (ρ → prompt α ρ)

/// A finite dialogue as an exchange, each continuation calling the
/// construction again.
cofun play : prompt α ρ → exchange α ρ where
  move_of (play (Done x)) = Answer x |
  move_of (play (Query next)) = Ask (λreply. play (next reply))

/// The same exchange, copied one move at a time.
cofun copy : exchange α ρ → exchange α ρ where
  move_of (copy e) = (case move_of e of Answer x ⇒ Answer x | Ask next ⇒ Ask (λreply. copy (next reply)))

/// An exchange that asks forever.
cofun ask_forever : α → exchange α ρ where
  move_of (ask_forever x) = Ask (λreply. ask_forever x)

/// A sequence with the number of values its prefix holds.
data counted α = Counted ℕ (sequence α)

/// The counted sequence without its first value, if any.
fun drop_counted : counted α → counted α where
  drop_counted (Counted n Stop) = Counted n Stop |
  drop_counted (Counted n (Next x more)) = Counted (n - 1) more

/// Keep one value of the sequence for each two of the list; once either
/// runs short, skip one value and keep the rest.
cofun pair_up : sequence α → List.list β → sequence α where
  pair_up (Next x more) (List.Cons y (List.Cons z others)) = Next x (pair_up more others) |
  pair_up s l = rest s
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let generate profile roots =
  let configuration = chosen (Profile.parse (Source.make ~uri:"file:///codata.toml" ~version:1 (Printf.sprintf
      "version = 1\ntheories = [\"CodataCodegen\"]\nroots = [%s]\n[targets.native]\nprofile = %S\n"
      (String.concat ", " (List.map (Printf.sprintf "\"CodataCodegen.%s\"") roots)) profile))) in
  let target = List.hd configuration.targets in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory configuration.roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  match generated.candidate with
  | Some candidate when Generation.successful generated -> candidate
  | _ -> failwith (String.concat "\n" (List.map Problem.text generated.problems))
let source candidate =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.Native.artifacts).contents

let declared name =
  List.find_map (fun (entry : Code_registry.entry) ->
      if String.ends_with ~suffix:("." ^ name) entry.symbol.name then Some entry.constant else None)
    (Code_registry.entries (Theory.environment theory).code) |> Option.get
let presented constant = match Source_corecursion.find theory constant with
  | Some (Ok corecursion) -> corecursion
  | Some (Error problems) -> failwith (String.concat "\n" (List.map Problem.text problems))
  | None -> failwith "no corecursive presentation"
let well_formed (corecursion : Source_corecursion.t) =
  Kernel.alpha_equal (Source_corecursion.statement corecursion) (Kernel.conclusion corecursion.equations) &&
  Kernel.hypotheses corecursion.equations = []

let () =
  run "a corecursive construction is presented by its observation equations" (fun () ->
      let map = presented (declared "map") in
      check "map states both observations" (List.length map.fields = 2 && well_formed map);
      check "map's tail calls map again"
        (Kernel.term_equal (fst (Syntax.strip_applications (List.nth map.fields 1).body)) map.constant);
      let everywhere = presented (declared "everywhere") in
      check "an indexed observation keeps its index" (well_formed everywhere &&
        List.length (List.nth everywhere.fields 1).indices = 1);
      let stream = (presented (declared "map")).codata in
      let unfold = presented stream.unfold in
      check "the corecursor is presented by its computation laws"
        (well_formed unfold && List.length unfold.parameters = 2);
      check "an observation is not a corecursive construction"
        (Option.is_none (Source_corecursion.find theory (List.hd stream.observations).constant)));
  run "a corecursive construction reifies as a construction of its fields" (fun () ->
      let map = presented (declared "map") in
      match Functional_ir.lower_corecursive theory map with
      | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
      | Ok code ->
          check "the body constructs one field for each observation" (match code.body.node with
            | Construct [head; tail] -> head.selector.position = 0 && tail.selector.position = 1
            | _ -> false);
          check "the construction calls itself" (List.exists (Kernel.term_equal map.constant) code.globals);
          check "the correspondence is the observation equations"
            (code.correspondence == map.equations));
  run "an export selects a corecursive construction by its observation equations" (fun () ->
      let configuration = chosen (Profile.parse (Source.make ~uri:"file:///codata.toml" ~version:1
          (Printf.sprintf "version = 1\ntheories = [\"CodataCodegen\"]\nroots = [\"CodataCodegen.prepend\"]\n[targets.native]\nprofile = %S\n"
             Compatibility.ocaml.id))) in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory configuration.roots in
      check "the plan selects prepend without its corecursor" (Plan.successful plan);
      let program = Functional_program.build theory (Plan.functional_selection plan) in
      check "prepend reifies as a construction" (List.exists (fun (definition : Functional_program.definition) ->
          match definition.code.body.node with Construct _ -> true | _ -> false) program.order));
  (* A continuation that a field stores calls the construction only when
     it is applied, as [bind] continues a request; [play] is unfolded by
     the codata's corecursor, whose layer map applies the function layer's
     map to each reply. *)
  run "a stored continuation may call the construction" (fun () ->
      let roots = ["play"; "copy"; "ask_forever"; "move_of"] in
      succeeds "the OCaml client's assertions hold" (fun () -> Native_client.ocaml ~client:{|let rec after n : (int, int) prompt = if n = 0 then Done 7 else Query (fun _ -> after (n - 1))
let rec settle e replies = match move_of e with Answer x -> (x, replies) | Ask next -> settle (next replies) (replies + 1)
let () =
  assert (settle (play (after 3)) 0 = (7, 3));
  assert (settle (copy (play (after 2))) 0 = (7, 2));
  (match move_of (ask_forever 5) with
   | Ask next -> (match move_of (next 1) with Ask _ -> () | Answer _ -> assert false)
   | Answer _ -> assert false)
|} (generate Compatibility.ocaml.id roots));
      succeeds "the Rust client's assertions hold" (fun () -> Native_client.rust ~client:{|fn after(n: u64) -> Prompt<u64, u64> {
    if n == 0 { Prompt::Done(7) } else { Prompt::Query(Rc::new(move |_: u64| after(n - 1))) }
}
fn settle(e: Exchange<u64, u64>, replies: u64) -> (u64, u64) {
    match move_of(e) {
        Move::Answer(x) => (x, replies),
        Move::Ask(next) => settle(next(replies), replies + 1),
    }
}
fn main() {
    assert_eq!(settle(play(after(3)), 0), (7, 3));
    assert_eq!(settle(copy(play(after(2))), 0), (7, 2));
    match move_of(ask_forever::<u64, u64>(5)) {
        Move::Ask(next) => assert!(matches!(move_of(next(1)), Move::Ask(_))),
        Move::Answer(_) => panic!(),
    }
}
|} (generate Compatibility.rust.id roots)));
  run "OCaml presents codata as a lazy layer of its observations" (fun () ->
      let candidate = generate Compatibility.ocaml.id ["second"; "child_label"; "prepend"; "graft"; "map"; "everywhere"; "head"; "child";
                                                 "mirror"; "left_label"; "first_or"; "rest"; "Next"; "Stop"; "transform";
                                                 "grow"; "rose_label"; "offspring"; "unfold_shrub"; "shrub_label"; "sprout"] in
      let text = source candidate in
      check "a stream is its layer under Lazy.t" (contains text "type 'a stream = 'a stream_layer Lazy.t");
      check "the layer has a field for each observation" (contains text "and 'a stream_layer = { head : 'a; tail : 'a stream }");
      check "an indexed observation is a function field" (contains text "child : 'b -> ('a, 'b) tree");
      check "an observation forces one layer" (contains text "Lazy.force");
      check "a construction delays its layer" (contains text "lazy ({ head = x; tail = s } : 'a stream_layer)");
      check "laziness is a named assumption" (List.exists (String.starts_with ~prefix:"A codata value is a Lazy.t layer")
        candidate.assumptions);
      check "the productivity of a construction calling itself is a named assumption, naming it"
        (List.exists (fun text -> String.starts_with ~prefix:"Guarded corecursion is admitted by a syntactic check" text
                                  && contains text "everywhere" && not (contains text "second"))
           candidate.assumptions);
      check "a match on view constructors matches the forced view"
        (contains text "match (Lazy.force sequence : 'a sequence_layer).view with");
      Native_client.ocaml ~client:{|let rec from n : int stream = lazy ({ head = n; tail = from (n + 1) } : int stream_layer)
let rec grid n : (int, bool) tree =
  lazy ({ label = n; child = (fun b -> grid (if b then 2 * n else 2 * n + 1)) } : (int, bool) tree_layer)
let () =
  assert (second (from 0) = 1);
  assert (second (from 41) = 42);
  assert (child_label (grid 1) true = 2);
  assert (child_label (grid 1) false = 3);
  assert (second (prepend 7 (from 0)) = 0);
  assert (child_label (graft 9 (grid 1)) true = 2);
  assert (second (map (fun n -> n * 10) (from 4)) = 50);
  assert (child_label (everywhere 5) false = 5);
  assert (head (from 3) = 3);
  assert (child_label (child (grid 1) true) false = 5);
  let rec tree n : int binary = lazy ({ node_label = n; children = Fork (tree (2 * n), tree (2 * n + 1)) } : int binary_layer) in
  assert (left_label (mirror (tree 1)) = 3);
  let forced = ref false in
  let pending : int stream = lazy (forced := true; Lazy.force (from 0)) in
  ignore (prepend 1 pending);
  assert (not !forced);
  let s = next 1 (next 2 stop) in
  assert (first_or 0 s = 1);
  assert (first_or 0 (rest s) = 2);
  assert (first_or 5 (rest (rest (rest s))) = 5);
  assert (first_or 0 (rest (transform (fun n -> n * 10) s)) = 20);
  assert (first_or 5 (rest (rest (transform (fun n -> n * 10) s))) = 5);
  let rec ones = lazy ({ view = Next (1, ones) } : int sequence_layer) in
  assert (first_or 0 (rest (rest (transform (fun n -> n + 1) ones))) = 2);
  let grown = grow (fun n -> n * 10) (fun n -> Cons (2 * n, Cons (2 * n + 1, Nil))) 1 in
  (match offspring grown with
   | Cons (left, Cons (right, Nil)) ->
       assert (rose_label left = 20 && rose_label right = 30);
       (match offspring right with Cons (grandchild, _) -> assert (rose_label grandchild = 60) | Nil -> assert false)
   | _ -> assert false);
  let shrub = unfold_shrub (fun n -> Pair (n, fun b -> if b then Just (n + 1) else Nothing)) 0 in
  (match sprout shrub true with
   | Just child -> assert (shrub_label child = 1);
       (match sprout child true with Just grandchild -> assert (shrub_label grandchild = 2) | Nothing -> assert false)
   | Nothing -> assert false);
  assert (sprout shrub false = Nothing)
|} candidate);
  run "Rust presents codata as a shared lazy cell of its observations" (fun () ->
      let candidate = generate Compatibility.rust.id ["second"; "child_label"; "prepend"; "graft"; "map"; "everywhere"; "head"; "child";
                                               "mirror"; "left_label"; "first_or"; "rest"; "Next"; "Stop"; "transform";
                                                 "grow"; "rose_label"; "offspring"; "unfold_shrub"; "shrub_label"; "sprout"] in
      let text = source candidate in
      check "a stream is a shared lazy cell of its layer"
        (contains text "pub type StreamCell<T> = Rc<LazyCell<StreamLayer<T>, Box<dyn FnOnce() -> StreamLayer<T>>>>;" &&
         contains text "pub struct Stream<T>(StreamCell<T>);");
      check "the layer has a field for each observation" (contains text "pub struct StreamLayer<T> {");
      check "an indexed observation is a callable field" (contains text "pub child: Rc<dyn Fn(U) -> Tree<T, U>>,");
      check "a nested observation reads in place and clones only its result" (contains text "s.tail.head.clone()");
      check "a match on view constructors matches the view in place" (contains text "match sequence.view.clone() {");
      check "the resumption of one corecursion is declared at its only instance"
        (contains text "    Continue(Product<Rc<dyn Fn(T) -> U>, Sequence<T>>)," &&
         contains text ") -> Layer<U, Resume<T, U>> {");
      check "laziness is a named assumption" (List.exists (String.starts_with ~prefix:"A codata value is a shared LazyCell")
        candidate.assumptions);
      check "the productivity of a construction calling itself is a named assumption, naming it"
        (List.exists (fun text -> String.starts_with ~prefix:"Guarded corecursion is admitted by a syntactic check" text
                                  && contains text "everywhere" && not (contains text "second"))
           candidate.assumptions);
      Native_client.rust ~client:{|fn from(n: u64) -> Stream<u64> {
    Stream::new(move || StreamLayer { head: n, tail: from(n + 1) })
}
fn grid(n: u64) -> Tree<u64, bool> {
    Tree::new(move || TreeLayer { label: n, child: Rc::new(move |b: bool| grid(if b { 2 * n } else { 2 * n + 1 })) })
}
fn main() {
    assert_eq!(second(from(0)), 1);
    assert_eq!(second(from(41)), 42);
    assert_eq!(child_label(grid(1), true), 2);
    assert_eq!(child_label(grid(1), false), 3);
    assert_eq!(second(prepend(7, from(0))), 0);
    assert_eq!(child_label(graft(9, grid(1)), true), 2);
    assert_eq!(second(map(|n: u64| n * 10, from(4))), 50);
    assert_eq!(child_label(everywhere::<u64, bool>(5), false), 5);
    assert_eq!(head(from(3)), 3);
    assert_eq!(child_label(child(grid(1), true), false), 5);
    fn tree(n: u64) -> Binary<u64> {
        Binary::new(move || BinaryLayer { node_label: n, children: Branches::Fork(tree(2 * n), tree(2 * n + 1)) })
    }
    assert_eq!(left_label(mirror(tree(1))), 3);
    let s = next(1u64, next(2, stop()));
    assert_eq!(first_or(0, s.clone()), 1);
    assert_eq!(first_or(0, rest(s.clone())), 2);
    assert_eq!(first_or(5, rest(rest(rest(s.clone())))), 5);
    assert_eq!(first_or(0, rest(transform(|n: u64| n * 10, s.clone()))), 20);
    assert_eq!(first_or(5, rest(rest(transform(|n: u64| n * 10, s)))), 5);
    let grown = grow(|n: &u64| n * 10,
        |n: u64| List::Cons(2 * n, link::Link::new(List::Cons(2 * n + 1, link::Link::new(List::Nil)))), 1);
    match offspring(grown) {
        List::Cons(left, rest) => {
            assert_eq!(rose_label(left), 20);
            match rest.into_inner() {
                List::Cons(right, _) => match offspring(right) {
                    List::Cons(grandchild, _) => assert_eq!(rose_label(grandchild), 60),
                    List::Nil => panic!(),
                },
                List::Nil => panic!(),
            }
        }
        List::Nil => panic!(),
    }
    let shrub = unfold_shrub(|&n: &u64| -> Product<u64, Rc<dyn Fn(bool) -> Maybe<u64>>> {
        Product::Pair(n, Rc::new(move |b: bool| if b { Maybe::Just(n + 1) } else { Maybe::Nothing }))
    }, 0);
    match sprout(shrub.clone(), true) {
        Maybe::Just(child) => match sprout(child.clone(), true) {
            Maybe::Just(grandchild) => {
                assert_eq!(shrub_label(child), 1);
                assert_eq!(shrub_label(grandchild), 2);
            }
            Maybe::Nothing => panic!(),
        },
        Maybe::Nothing => panic!(),
    }
    assert!(matches!(sprout(shrub, false), Maybe::Nothing));
}
|} candidate);
  (* A code equation may take a codata value apart by its view's
     constructors, as [drop_counted] does inside a datatype's: the
     equations are selected, and the view's case combinator analyses the
     value. A clause overlapping a later one with a nested pattern in
     another column, as [pair_up]'s does, is proved leaf by leaf from the
     disjoint equations, splitting each field they split in turn. *)
  run "equations take codata apart by view constructors, beside nested patterns" (fun () ->
      let roots = ["drop_counted"; "pair_up"; "Next"; "Stop"; "first_or"; "rest"] in
      succeeds "the OCaml client's assertions hold" (fun () -> Native_client.ocaml ~client:{|let rec take n s = match first_or 0 s with
  | x when n > 0 && x > 0 -> x :: take (n - 1) (rest s)
  | _ -> []
let s = next 1 (next 2 (next 3 (next 4 (next 5 stop))))
let () =
  (match drop_counted (Counted (Suc (Suc Zero), s)) with
   | Counted (n, more) -> assert (n = Suc Zero && take 9 more = [2; 3; 4; 5]));
  (match drop_counted (Counted (Suc Zero, stop)) with
   | Counted (n, more) -> assert (n = Suc Zero && take 9 more = []));
  assert (take 9 (pair_up s (Cons ('a', Cons ('b', Cons ('c', Nil))))) = [1; 3; 4; 5]);
  assert (take 9 (pair_up s (Cons ('a', Cons ('b', Cons ('c', Cons ('d', Nil)))))) = [1; 2; 4; 5]);
  assert (take 9 (pair_up s Nil) = [2; 3; 4; 5]);
  assert (take 9 (pair_up stop (Cons ('a', Cons ('b', Nil)))) = [])
|} (generate Compatibility.ocaml.id roots));
      succeeds "the Rust client's assertions hold" (fun () -> Native_client.rust ~client:{|fn take(n: usize, s: Sequence<u64>) -> Vec<u64> {
    if n == 0 { return vec![]; }
    match s.view.clone() {
        Layer::Stop => vec![],
        Layer::Next(x, more) => { let mut rest = take(n - 1, more); rest.insert(0, x); rest }
    }
}
fn list(values: &[char]) -> List<char> {
    values.iter().rev().fold(List::Nil, |tail, &x| List::Cons(x, link::Link::new(tail)))
}
fn main() {
    let s = next(1u64, next(2, next(3, next(4, next(5, stop())))));
    let two = Nat::Suc(link::Link::new(Nat::Suc(link::Link::new(Nat::Zero))));
    let Counted(n, more) = drop_counted(Counted(two, s.clone()));
    assert!(matches!(n, Nat::Suc(ref m) if matches!(**m, Nat::Zero)));
    assert_eq!(take(9, more), vec![2, 3, 4, 5]);
    let Counted(_, more) = drop_counted(Counted(Nat::Zero, stop::<u64>()));
    assert_eq!(take(9, more), Vec::<u64>::new());
    assert_eq!(take(9, pair_up(s.clone(), list(&['a', 'b', 'c']))), vec![1, 3, 4, 5]);
    assert_eq!(take(9, pair_up(s.clone(), list(&['a', 'b', 'c', 'd']))), vec![1, 2, 4, 5]);
    assert_eq!(take(9, pair_up(s, list(&[]))), vec![2, 3, 4, 5]);
    assert_eq!(take(9, pair_up(stop::<u64>(), list(&['a', 'b']))), Vec::<u64>::new());
}
|} (generate Compatibility.rust.id roots)));
  finish ()
