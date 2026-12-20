(** Which values holding arrays an OCaml export uses once, and which it
    would have to copy to update in place.

    Updating a structure through its own fields, field by field, nested or
    through a local, uses each array once. Aliasing an array through a
    record, a closure, a partial application, a callback or a shared array
    entry is a copy site: the candidate reports it, and the target option
    [forbid_clones] refuses it. The program then runs, so that the answers
    the aliasing sites must keep, such as an entry read before its array
    changes, hold however the target represents arrays.

    A program that copies nothing updates its arrays in place when each
    root's entry can copy the arrays it consumes from its caller and no
    array reaches it otherwise. Each use of a constant holding an array then
    builds its own, and a read of an array is ordered with the updates after
    it. A root the program also calls, a callback returning an array and a
    returned closure taking one keep the arrays persistent. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "OwnershipClient" {|theory OwnershipClient where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Array.Basic as Array
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
open import Function.Basic
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

/// Two arrays and a count, shaped like a solver's state.
structure state = State
  /// The marks.
  marks : array ℕ,
  /// The levels.
  levels : array ℕ,
  /// A count.
  count : ℕ

/// The state of `n` zero marks and levels.
def fresh_state : ℕ → state where
  fresh_state n = State (make n 0) (make n 0) 0

/// `n` zeros.
def zeros : ℕ → array ℕ where
  zeros n = make n 0

/// The entry at an index, zero outside the array.
def at : array ℕ → ℕ → ℕ where
  at a i = default 0 (get a i)

/// The mark at an index.
def mark_at : state → ℕ → ℕ where
  mark_at s i = at (marks s) i

/// The level at an index.
def level_at : state → ℕ → ℕ where
  level_at s i = at (levels s) i

/// The count.
def count_of : state → ℕ where
  count_of s = count s

/// Mark an index, updating the marks from themselves.
def mark : state → ℕ → state where
  mark s i = with_marks (set (marks s) i 1) s

/// Mark an index, then set its level in the marked state.
def mark_level : state → ℕ → state where
  mark_level s i = (let t = mark s i in with_levels (set (levels t) i 2) t)

/// Mark an index and set its level, one update nested in the other.
def nested : state → ℕ → state where
  nested s i = with_levels (set (levels s) i 2) (with_marks (set (marks s) i 1) s)

/// Exchange the marks and the levels.
def exchange : state → state where
  exchange s = State (levels s) (marks s) (count s)

/// The sum of the marks.
def total : state → ℕ where
  total s = fold (λn m. n + m) 0 (marks s)

/// Record the sum of the marks as the count, then mark an index.
def counted : state → ℕ → state where
  counted s i = (let n = total s in mark (with_count n s) i)

/// A function at an index.
def peek : (ℕ → ℕ) → ℕ → ℕ where
  peek f i = f i

/// Add one to a mark read through a callback.
def bump : state → ℕ → state where
  bump s i = (let n = peek (at (marks s)) i in with_marks (set (marks s) i (n + 1)) s)

/// Mark an index, or keep the state, each branch using it once.
def choose : bool → state → ℕ → state where
  choose b s i = (if b then mark s i else s)

/// Mark an index or record it as the count, then set its level in the
/// state chosen, each branch of the local definition using the state once.
def chosen_level : bool → state → ℕ → state where
  chosen_level b s i =
    (let t = (if b then mark s i else with_count i s) in with_levels (set (levels t) i 2) t)

/// Mark an index or keep the state, beside the mark the state had.
def branch_stale : bool → state → ℕ → state × ℕ where
  branch_stale b s i = (let t = (if b then mark s i else s) in (t, at (marks s) i))

/// Mark the index a pair adds up to, taking the pair apart by a pattern.
def unpacked : state → ℕ × ℕ → state where
  unpacked s p = (let (i, j) = p in mark s (i + j))

/// Mark two indices of one state by a closure called twice.
def called_twice : state → state × state where
  called_twice s = (let f = (λi. mark s i) in (f 1, f 2))

/// Mark an index, beside the mark it had.
def stale : state → ℕ → state × ℕ where
  stale s i = (mark s i, at (marks s) i)

/// Observe the original mark after updating a freshly allocated state.
def original_mark : ℕ → ℕ where
  original_mark n = (case stale (fresh_state n) 0 of (s, before) ⇒ before + mark_at s 0)

/// Mark an index, beside the mark it had read by a reader made before.
def kept_reader : state → ℕ → state × ℕ where
  kept_reader s i = (let f = at (marks s) in (mark s i, f i))

/// Mark an index, beside the mark it had read by a closure made before.
def closure_stale : state → ℕ → state × ℕ where
  closure_stale s i = (let f = (λj. at (marks s) j) in (mark s i, f i))

/// Mark an array's entry, then apply a function to the index.
def after : (ℕ → ℕ) → array ℕ → ℕ → array ℕ × ℕ where
  after f a i = (let b = set a i 1 in (b, f i))

/// Mark an index, beside the mark it had read by a callback that runs
/// after the marking.
def callback_stale : state → ℕ → array ℕ × ℕ where
  callback_stale s i = after (at (marks s)) (marks s) i

/// Mark two indices through one partial application, each call from the
/// state it captures.
def marked_twice : state → state × state where
  marked_twice s = (let f = mark s in (f 1, f 2))

/// A state beside a reader of its marks.
structure watched = Watched
  /// The state.
  watched_state : state,
  /// The reader.
  reader : ℕ → ℕ

/// A state beside a closure reading its marks.
def watch : state → watched where
  watch s = Watched s (λj. at (marks s) j)

/// Mark an index of a watched state, beside what its reader then reads.
def watched_mark : watched → ℕ → state × ℕ where
  watched_mark w i = (mark (watched_state w) i, reader w i)

/// The same state twice.
def twice : state → state × state where
  twice s = (s, s)

/// One array as both the marks and the levels.
def doubled : array ℕ → state where
  doubled a = State a a 0

/// A square of zeros, every row the same array.
def grid : ℕ → array (array ℕ) where
  grid n = make n (make n 0)

/// Mark the first entry of one row.
def write_row : array (array ℕ) → ℕ → array (array ℕ) where
  write_row g i = (case get g i of Nothing ⇒ g | Just row ⇒ set g i (set row 0 1))

/// The entry of a row.
def cell : array (array ℕ) → ℕ → ℕ → ℕ where
  cell g i j = (case get g i of Nothing ⇒ 0 | Just row ⇒ at row j)

/// A state of two zero marks and levels.
def blank : state where
  blank = State (make 2 0) (make 2 0) 0

/// The mark at an index of a marked blank state, plus that of a blank one.
def blank_marks : ℕ → ℕ where
  blank_marks i = mark_at (mark blank i) i + mark_at blank i

/// The first entry, read through the list of entries, or a default.
def first : array ℕ → ℕ → ℕ where
  first a d = (case to_list a of [] ⇒ d | x # xs ⇒ x)

/// The first entry of an array of fives, plus the entry an update then
/// writes there.
def first_then_written : ℕ → ℕ where
  first_then_written n = (let a = make (n + 1) 5 in first a n + at (set a 0 7) 0)

/// Mark each listed index in turn.
fun mark_all : state → list ℕ → state where
  mark_all s [] = s |
  mark_all s (i # is) = mark_all (mark s i) is

/// The number of distinct listed indices below four.
def marked : list ℕ → ℕ where
  marked is = total (mark_all (fresh_state 4) is)

/// An array with its first entry set to one.
def stamped : array ℕ → array ℕ where
  stamped a = set a 0 1

/// An array stamped twice.
def restamped : array ℕ → array ℕ where
  restamped a = stamped (stamped a)

/// The array a callback gives, stamped.
def stamped_from : (ℕ → array ℕ) → array ℕ where
  stamped_from f = set (f 0) 0 1

/// The function setting the entry after an index to one, made once the
/// index is known.
def stamper : ℕ → array ℕ → array ℕ where
  stamper i = (let j = i + 1 in λa. set a j 1)

/// Stamp the first entry of an array, then give the function adding the
/// stamped entry to its argument.
def stamp_then : array ℕ → ℕ → ℕ where
  stamp_then a = (let b = set a 0 1 in λc. c + at b 0)

/// The first entry of a fresh array of zeros, zero, passed beside the array
/// to a call that stamps it and adds the stamped entry, one: one.
def stamp_order : ℕ → ℕ where
  stamp_order n = (let x = make (n + 1) 0 in stamp_then x (at x 0))

/// Counts of indices beside a log of them.
structure ledger = Ledger
  /// The counts.
  counts : array ℕ,
  /// The log.
  log : array ℕ

/// A ledger of `n` zero counts and an empty log.
def blank_ledger : ℕ → ledger where
  blank_ledger n = Ledger (make n 0) (make 0 0)

/// Count an index and log it.
def note : ledger → ℕ → ledger where
  note l i = Ledger (set (counts l) i (at (counts l) i + 1)) (push (log l) i)

/// Count and log each listed index in turn.
fun note_all : ledger → list ℕ → ledger where
  note_all l [] = l |
  note_all l (i # is) = note_all (note l i) is

/// The count of an index.
def count_at : ledger → ℕ → ℕ where
  count_at l i = at (counts l) i

/// The number of entries logged.
def logged : ledger → ℕ where
  logged l = Array.length (log l)

/// Note an index, beside the number of entries logged before.
def noted_before : ledger → ℕ → ledger × ℕ where
  noted_before l i = (note l i, logged l)

/// The number of listed indices below `n`, counted in a fresh ledger.
def tally : ℕ → list ℕ → ℕ where
  tally n is = fold (λc m. c + m) 0 (counts (note_all (blank_ledger n) is))

/// The pair a function gives for a ledger.
def through : ledger → (ledger → ledger × ℕ) → ledger × ℕ where
  through l f = f l

/// Note an index, beside the number of entries logged before, through a
/// function given the ledger.
def noted_through : ledger → ℕ → ledger × ℕ where
  noted_through l i = through l (λm. (note m i, logged m))

/// For a ledger of `n` counts noted once, then noted again through
/// `noted_through`: the entries it logged before, and those logged after.
def through_fresh : ℕ → ℕ × ℕ where
  through_fresh n = (case noted_through (note (blank_ledger n) 0) 1 of (o, k) ⇒ (k, logged o))

/// For a ledger of `n` counts noted once, then noted again as a part of a
/// matched pair: the entries it logged before, and those logged after.
def again_fresh : ℕ → ℕ × ℕ where
  again_fresh n =
    (case noted_before (blank_ledger n) 0 of
       (m, _) ⇒ (case (note m 1, logged m) of (o, k) ⇒ (k, logged o)))

/// For a ledger of `n` counts noted once at zero, then noted there again
/// as a part of a matched pair: the count of zero before, and after.
def counted_again : ℕ → ℕ × ℕ where
  counted_again n =
    (case noted_before (blank_ledger n) 0 of
       (m, _) ⇒ (case (note m 0, count_at m 0) of (o, k) ⇒ (k, count_at o 0)))

/// For a blank ledger of `n` counts bound to a name, then noted at zero: the
/// count of zero before, and after.
def counted_built : ℕ → ℕ × ℕ where
  counted_built n =
    (let m = Ledger (make n 0) (make 0 0) in (case (note m 0, count_at m 0) of (o, k) ⇒ (k, count_at o 0)))

/// An array beside a callback.
structure hooked = Hooked
  /// The array.
  kept : array ℕ,
  /// The callback.
  hook : ℕ → ℕ

/// The entry a stored callback stamps, one, plus the first entry of the
/// array it stamps a copy of, zero: one.
def hook_order : ℕ → ℕ where
  hook_order n = (let x = make (n + 1) 0 in (let w = Hooked (make 1 0) (λj. at (set x j 1) j) in hook w 0 + at x 0))

/// The entry a stored callback reads of an array before it is stamped,
/// zero, plus the stamped entry, one: one.
def hook_read : ℕ → ℕ where
  hook_read n = (let x = make (n + 1) 0 in (let w = Hooked (make 1 0) (λj. at x j) in (let y = set x 0 1 in hook w 0 + at y 0)))

/// The entry a stored callback stamps in a copy of the caller's array, one,
/// plus the caller's first entry.
def hook_param : array ℕ → ℕ where
  hook_param x = (let w = Hooked (make 1 0) (λj. at (set x j 1) j) in hook w 0 + at x 0)

/// The callback of a structure at an index.
def call_hook : hooked → ℕ → ℕ where
  call_hook w i = hook w i

/// As `hook_order`, with the callback called by another definition.
def hook_across : ℕ → ℕ where
  hook_across n = (let x = make (n + 1) 0 in (let w = Hooked (make 1 0) (λj. at (set x j 1) j) in call_hook w 0 + at x 0))

/// A function at an index.
def apply_at : (ℕ → ℕ) → ℕ → ℕ where
  apply_at f i = f i

/// The function applying `f`, given after counting down from `n`: a
/// partial application that keeps `f` past the call.
fun applied_later : (ℕ → ℕ) → ℕ → ℕ → ℕ where
  applied_later f Zero = apply_at f |
  applied_later f (Suc n) = applied_later f n

/// The first entry of a fresh array of zeros, read by a function kept past
/// a call, zero, plus the entry stamped afterwards, one: one.
def late_read : ℕ → ℕ where
  late_read n = (let x = make (n + 1) 0 in (let g = applied_later (λj. at x j) 0 in (let y = set x 0 1 in g 0 + at y 0)))
|}

let linear = ["fresh_state"; "zeros"; "at"; "mark_at"; "level_at"; "count_of"; "mark"; "mark_level"; "nested"; "exchange";
              "total"; "counted"; "bump"; "choose"; "chosen_level"; "unpacked"; "after"; "watched_mark"; "cell"]
let aliasing = ["branch_stale"; "stale"; "kept_reader"; "closure_stale"; "callback_stale"; "marked_twice"; "called_twice"; "watch";
                "twice"; "doubled"; "grid"; "write_row"]
let in_place = ["blank_marks"; "first_then_written"; "marked"; "stamped"]
(* A ledger's log is read after it is updated, while its counts are used
   once. *)
let owning = ["blank_ledger"; "note"; "count_at"; "logged"; "noted_before"; "tally"]
(* R119: programs whose arrays a generated program once updated in place
   while a later read could still see them. Each group is exported alone,
   where it is the only possible copy site and so would use Linear_array,
   and beside the ledger, whose log is a copy site of its own, in the owned
   persistent mode. There each group's copy site holds the ledger's counts,
   as a part of a ledger or as an array of their type, and their class is
   then not owned. A value just built and bound to a name: *)
let rebound = ["through_fresh"; "again_fresh"; "counted_again"; "counted_built"]
(* A closure stored in a field of a built value that is never handed on: *)
let stored_hooks = ["hook_order"; "hook_read"; "hook_across"; "hook_param"]
(* A callback kept past an unsaturated call of a definition that only invokes
   it: *)
let kept_late = ["late_read"]
(* Roots whose arrays may be entered other than through a copying entry. *)
let entered = [["stamped"; "restamped"]; ["stamped_from"]; ["stamper"]]
let qualified = List.map (( ^ ) "OwnershipClient.")

let attempt ?(options = "") roots =
  let text = Printf.sprintf {|version = 1
theories = ["OwnershipClient"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.test]
profile = %S
[targets.test.natural]
type = ["Graded_rational", "natural"]
literal = ["Graded_rational", "natural_literal"]
small_literal = ["Graded_rational", "natural_of_small"]
successor = ["Graded_rational", "successor_natural"]
predecessor = ["Graded_rational", "predecessor_natural"]
add = ["Graded_rational", "add_natural"]
subtract = ["Graded_rational", "subtract_natural"]
equal = ["Graded_rational", "equal_natural"]
index = ["Graded_rational", "natural_index"]
of_index = ["Graded_rational", "natural_of_index"]
contract = "Exact unbounded naturals under the documented runtime contract"
%s|} (String.concat ", " (List.map (Printf.sprintf "%S") (qualified roots))) Compatibility.ocaml.id options in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///ownership.toml" ~version:0 text)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd config.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
      (qualified roots) in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~registry:Backend.defaults ~target theory plan

let forbidden = "[targets.test.options]\nforbid_clones = true\n"

let selected name =
  Printf.sprintf "[targets.test.options]\nlinear_roots = [\"OwnershipClient.%s\"]\n" name

let generated generation =
  if not (Generation.successful generation) then
    failwith (String.concat "\n" (List.map Problem.text generation.problems));
  Option.get generation.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

(* Whether a reported copy is made by the named definition. *)
let made_by name (clone : Native.clone) =
  List.nth_opt (List.rev (String.split_on_char '.' clone.item)) 0 = Some name

let () =
  run "linear roots reject consumed inputs, callbacks and reachable copies" (fun () ->
      List.iter (fun name ->
          let generation = attempt ~options:(selected name) [name; "marked"] in
          check (name ^ " cannot promise linear ownership")
            (not (Generation.successful generation) && List.exists (fun (problem : Problem.t) ->
                problem.code = Problem.OwnershipClone) generation.problems))
        ["stamped"; "mark"; "apply_at"; "through_fresh"; "late_read"; "original_mark"];
      check "a dependency is not an entry point"
        (not (Generation.successful (attempt ~options:(selected "fresh_state") ["marked"]))));
  run "linear and persistent calls share the same state constructor" (fun () ->
      let candidate = generated (attempt ~options:(selected "marked")
          ["marked"; "fresh_state"; "stale"; "mark_at"; "original_mark"]) in
      check "only the selected path takes ownership"
        (contains (source candidate) "scoped_make" && List.exists (made_by "stale") candidate.clones);
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  let original = fresh_state (n 3) in
  assert (v (marked [n 0; n 2; n 2]) = 2);
  assert (v (original_mark (n 3)) = 1);
  let updated, before = stale original (n 1) in
  assert (v before = 0 && v (mark_at updated (n 1)) = 1);
  assert (v (mark_at original (n 1)) = 0)
|} candidate);
  run "an array returned by a linear call can be borrowed or retained" (fun () ->
      let options = "[targets.test.options]\nlinear_roots = [\"OwnershipClient.fresh_state\", \"OwnershipClient.total\"]\n" in
      let candidate = generated (attempt ~options ["fresh_state"; "total"; "stale"]) in
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  let original = fresh_state (n 3) in
  let updated, before = stale original (n 1) in
  assert (v before = 0 && v (total updated) = 1);
  assert (v (total original) = 0 && v (total updated) = 1)
|} candidate);
  run "linear updates through a structure's fields are no copies" (fun () ->
      let candidate = generated (attempt ~options:forbidden linear) in
      check "nothing is copied" (candidate.clones = []);
      check "roots taking their caller's arrays keep them persistent"
        (contains (source candidate) "module Persistent_array"));
  run "every aliasing definition is a copy site, and only those" (fun () ->
      let candidate = generated (attempt (linear @ aliasing)) in
      List.iter (fun name ->
          check (name ^ " is reported") (List.exists (made_by name) candidate.clones)) aliasing;
      List.iter (fun name ->
          check (name ^ " is not reported") (not (List.exists (made_by name) candidate.clones))) linear;
      check "every reported copy concerns an array" (List.for_all (fun (clone : Native.clone) -> clone.array) candidate.clones));
  run "forbid_clones refuses each aliasing definition" (fun () ->
      List.iter (fun name ->
          let generation = attempt ~options:forbidden [name] in
          check (name ^ " is refused") (not (Generation.successful generation) && List.exists (fun (problem : Problem.t) ->
              problem.code = Problem.OwnershipClone && contains problem.message name) generation.problems)) aliasing);
  run "the aliasing definitions keep the values they read before an update" (fun () ->
      let candidate = generated (attempt (linear @ aliasing)) in
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  let s = fresh_state (n 3) in
  let t = mark s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v (mark_at s (n 1)) = 0);
  let t = mark_level s (n 2) in
  assert (v (mark_at t (n 2)) = 1 && v (level_at t (n 2)) = 2 && v (level_at s (n 2)) = 0);
  let t = nested s (n 0) in
  assert (v (mark_at t (n 0)) = 1 && v (level_at t (n 0)) = 2 && v (mark_at s (n 0)) = 0);
  let t = exchange (mark s (n 0)) in
  assert (v (level_at t (n 0)) = 1 && v (mark_at t (n 0)) = 0);
  let t = counted (mark s (n 0)) (n 1) in
  assert (v (count_of t) = 1 && v (mark_at t (n 1)) = 1 && v (total t) = 2);
  let t = bump (mark s (n 1)) (n 1) in
  assert (v (mark_at t (n 1)) = 2);
  let t, before = stale s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v before = 0);
  let t, before = kept_reader s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v before = 0);
  let t, before = closure_stale s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v before = 0);
  let a, before = callback_stale s (n 1) in
  assert (v (at a (n 1)) = 1 && v before = 0);
  let t = choose true s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v (mark_at (choose false s (n 1)) (n 1)) = 0);
  let t = chosen_level true s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v (level_at t (n 1)) = 2 && v (count_of t) = 0);
  let t = chosen_level false s (n 2) in
  assert (v (mark_at t (n 2)) = 0 && v (level_at t (n 2)) = 2 && v (count_of t) = 2 && v (level_at s (n 2)) = 0);
  let t, before = branch_stale true s (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v before = 0);
  let t = unpacked s (n 1, n 1) in
  assert (v (mark_at t (n 2)) = 1 && v (mark_at s (n 2)) = 0);
  let t, u = called_twice s in
  assert (v (mark_at t (n 2)) = 0 && v (mark_at u (n 1)) = 0 && v (mark_at u (n 2)) = 1);
  let t, u = marked_twice s in
  assert (v (mark_at t (n 1)) = 1 && v (mark_at t (n 2)) = 0 && v (mark_at u (n 1)) = 0 && v (mark_at u (n 2)) = 1);
  let t, before = watched_mark (watch s) (n 1) in
  assert (v (mark_at t (n 1)) = 1 && v before = 0);
  let t, u = twice s in
  let t = mark t (n 2) in
  assert (v (mark_at t (n 2)) = 1 && v (mark_at u (n 2)) = 0);
  let d = mark (doubled (zeros (n 2))) (n 0) in
  assert (v (mark_at d (n 0)) = 1 && v (level_at d (n 0)) = 0);
  let g = write_row (grid (n 2)) (n 0) in
  assert (v (cell g (n 0) (n 0)) = 1 && v (cell g (n 1) (n 0)) = 0)
|} candidate);
  run "a program using every array once updates it in place" (fun () ->
      let candidate = generated (attempt ~options:forbidden in_place) in
      let text = source candidate in
      check "its arrays are updated in place"
        (contains text "module Linear_array" && not (contains text "Persistent_array"));
      check "a constant holding arrays is built at each use" (contains text "let blank () =");
      check "a root's entry copies the array it updates" (contains text "Linear_array.copy");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  assert (v (blank_marks (n 1)) = 1);
  assert (v (first_then_written (n 2)) = 12);
  assert (v (marked [n 0; n 2; n 2; n 7]) = 2);
  let a = Linear_array.of_list [n 0; n 0] in
  let b = stamped a in
  assert (Linear_array.to_list b = [n 1; n 0] && Linear_array.to_list a = [n 0; n 0])
|} candidate);
  run "the arrays of a class no copy site reaches are updated in place within a root's call" (fun () ->
      let candidate = generated (attempt owning) in
      let text = source candidate in
      check "the log is a copy site" (List.exists (made_by "noted_before") candidate.clones);
      check "the arrays stay persistent otherwise" (contains text "module Persistent_array");
      check "the counts are built owned" (contains text "Persistent_array.owned_make");
      check "an update of the counts claims an array the call does not own"
        (contains text "Persistent_array.owned_set");
      check "the log is built and appended to persistently"
        (contains text "Persistent_array.make" && contains text "Persistent_array.push"
         && not (contains text "Persistent_array.owned_push"));
      check "each root runs its body as one call" (contains text "Persistent_array.owning" && contains text "note_body");
      let owned field = List.exists (fun notice -> contains notice "single holder" && contains notice field) candidate.notices in
      check "the counts' class is reported owned, and the log's is not"
        (owned "Ledger field 0" && not (owned "Ledger field 1"));
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  let l = blank_ledger (n 3) in
  let m = note l (n 1) in
  assert (v (count_at m (n 1)) = 1 && v (count_at l (n 1)) = 0 && v (logged m) = 1 && v (logged l) = 0);
  let o = note m (n 1) in
  assert (v (count_at o (n 1)) = 2 && v (count_at m (n 1)) = 1 && v (logged o) = 2);
  let p, before = noted_before o (n 2) in
  assert (v (count_at p (n 2)) = 1 && v before = 2 && v (logged p) = 3 && v (count_at o (n 2)) = 0);
  assert (v (tally (n 3) [n 0; n 2; n 2; n 7]) = 3);
  assert (v (tally (n 2) []) = 0)
|} candidate);
  (* R119 analysis. *)
  let clients = [
    rebound, {|  pair "through_fresh" (through_fresh (n 2)) (1, 2);
  pair "again_fresh" (again_fresh (n 2)) (1, 2);
  pair "counted_again" (counted_again (n 2)) (1, 2);
  pair "counted_built" (counted_built (n 2)) (0, 1)
|};
    stored_hooks, {|  one "hook_order" (hook_order (n 2)) 1;
  one "hook_read" (hook_read (n 2)) 1;
  one "hook_across" (hook_across (n 2)) 1;
  let a = of_list [n 0; n 0] in
  one "hook_param" (hook_param a) 1;
  one "the caller's first entry after hook_param" (List.hd (to_list a)) 0
|};
    kept_late, {|  one "late_read" (late_read (n 2)) 1
|}] in
  let client (candidate : Native.candidate) body =
    let arrays = if contains (source candidate) "module Linear_array" then "Linear_array" else "Persistent_array" in
    Printf.sprintf {|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let of_list = %s.of_list
let to_list = %s.to_list
let failed = ref []
let differs name got expected =
  if got <> expected then failed := Printf.sprintf "%%s = %%s, not %%s" name got expected :: !failed
let one name value expected = differs name (string_of_int (v value)) (string_of_int expected)
let pair name (before, after) (b, a) =
  differs name (Printf.sprintf "(%%d,%%d)" (v before) (v after)) (Printf.sprintf "(%%d,%%d)" b a)
let () =
%s;
  if !failed <> [] then failwith ("R119: " ^ String.concat ", " (List.rev !failed))
|} arrays arrays body in
  List.iter (fun (roots, body) ->
      let group = String.concat ", " roots in
      run ("R119 " ^ group ^ ", exported alone, keep the arrays a later read sees") (fun () ->
          let candidate = generated (attempt roots) in
          Native_client.exact_ocaml ~client:(client candidate body) candidate;
          check (group ^ " report a copy site") (candidate.clones <> []));
      run ("R119 " ^ group ^ ", beside the ledger, keep the arrays a later read sees") (fun () ->
          let candidate = generated (attempt (roots @ owning)) in
          let owned field = List.exists (fun notice -> contains notice "single holder" && contains notice field)
              candidate.notices in
          check (group ^ " are exported with persistent arrays") (contains (source candidate) "module Persistent_array");
          check (group ^ " make a copy site holding the ledger's counts, which are then not owned")
            (not (owned "Ledger field 0"));
          Native_client.exact_ocaml ~client:(client candidate body) candidate)) clients;
  (* The target option arrays = "persistent". *)
  let persistent = "[targets.test.options]\narrays = \"persistent\"\n" in
  let kept_persistent name (candidate : Native.candidate) =
    let text = source candidate in
    check (name ^ " keep every array persistent, owning none")
      (contains text "module Persistent_array" && not (contains text "module Linear_array")
       && not (contains text "Persistent_array.owned_") && not (contains text "Persistent_array.owning"));
    check (name ^ " report no copy site") (candidate.clones = []);
    check (name ^ " say the option keeps the arrays persistent")
      (List.exists (fun notice -> contains notice "stay persistent" && contains notice "option arrays") candidate.notices) in
  run "arrays = \"persistent\" keeps arrays persistent where the analysis would update them in place" (fun () ->
      let candidate = generated (attempt ~options:persistent in_place) in
      kept_persistent "programs using every array once" candidate;
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  assert (v (blank_marks (n 1)) = 1);
  assert (v (first_then_written (n 2)) = 12);
  assert (v (marked [n 0; n 2; n 2; n 7]) = 2);
  let a = Persistent_array.of_list [n 0; n 0] in
  let b = stamped a in
  assert (Persistent_array.to_list b = [n 1; n 0] && Persistent_array.to_list a = [n 0; n 0])
|} candidate);
  run "arrays = \"persistent\" keeps the arrays the R119 programs read after an update" (fun () ->
      List.iter (fun (roots, body) ->
          let candidate = generated (attempt ~options:persistent (roots @ owning)) in
          kept_persistent (String.concat ", " roots ^ " beside the ledger") candidate;
          Native_client.exact_ocaml ~client:(client candidate body) candidate) clients);
  run "arrays takes only \"persistent\", and excludes forbid_clones" (fun () ->
      let accepted options = Result.is_ok (Ocaml_backend.settings options) in
      check "arrays = \"persistent\" is accepted" (accepted ["arrays", Graded_wire.Json.String "persistent"]);
      check "another representation is refused" (not (accepted ["arrays", Graded_wire.Json.String "linear"]));
      check "forbid_clones beside it is refused"
        (not (accepted ["arrays", Graded_wire.Json.String "persistent"; "forbid_clones", Graded_wire.Json.Bool true])));
  run "arrays entering a root otherwise stay persistent" (fun () ->
      List.iter (fun roots ->
          let candidate = generated (attempt roots) in
          let name = String.concat ", " roots in
          check (name ^ " copies nothing") (candidate.clones = []);
          check (name ^ " keeps arrays persistent") (contains (source candidate) "module Persistent_array");
          check (name ^ " says which root keeps them") (List.exists (fun notice ->
              contains notice "stay persistent" && contains notice ("OwnershipClient." ^ List.hd roots)) candidate.notices))
        entered)

(* R119 lowering: the generated code evaluates in the order the ownership
   analysis assumes, whether its arrays are updated in place or a root's call
   owns them beside a copy site. A call evaluates its computed operands
   before its callee runs, even a callee taking fewer parameters than it is
   given, and a read of an array through its entries stays ordered with a
   later update of it. *)
let ordered = ["stamp_order"; "first_then_written"]

(* Whether the generated definition of a root, or its body run as one call,
   has a line containing a part. Generated definitions are separated by
   blank lines. *)
let defining text name part =
  let rec items found current = function
    | [] -> List.rev (List.rev current :: found)
    | line :: lines when String.trim line = "" -> items (List.rev current :: found) [] lines
    | line :: lines -> items found (String.trim line :: current) lines in
  let heads = List.concat_map (fun keyword -> [keyword ^ name ^ " "; keyword ^ name ^ "_body "])
      ["let "; "let rec "; "and "] in
  List.exists (fun lines ->
      List.exists (fun line -> List.exists (fun prefix -> String.starts_with ~prefix line) heads) lines
      && List.exists (fun line -> contains line part) lines) (items [] [] (String.split_on_char '\n' text))

let () =
  run "the lowering keeps the evaluation order the ownership analysis assumes" (fun () ->
      List.iter (fun (mode, roots, built) ->
          let candidate = generated (attempt roots) in
          check (mode ^ ": each root builds its array so")
            (List.for_all (fun root -> defining (source candidate) root built) ordered);
          Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let v x = Option.get (Graded_rational.natural_index x)
let () =
  assert (v (stamp_order (n 2)) = 1);
  assert (v (first_then_written (n 2)) = 12)
|} candidate)
        ["in place", ordered, "Linear_array.make";
         "owned", ordered @ owning, "Persistent_array.owned_make"]);
  finish ()
