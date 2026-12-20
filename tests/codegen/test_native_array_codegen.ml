(** Library arrays presented as Rust vectors and OCaml persistent arrays
    through the checked array presentation, or kept as their datatype in OCaml
    when no presentation is selected. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ArrayClient" {|theory ArrayClient where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Array.Basic as Array
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
open import Data.Nat.Equality
open import Foundations.DecidableEquality
open import Function.Basic
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

/// The array of the entries of a list.
def of_entries : list α → array α where of_entries xs = Array xs

/// The entries of an array, in index order.
def entries : array α → list α where entries a = to_list a

/// The number of entries.
def size : array α → ℕ where size a = Array.length a

/// The entry at an index.
def entry : array α → ℕ → maybe α where entry a i = get a i

/// Evaluate both supplied computations before reading an entry.
def requested : (unit → array α) → (unit → ℕ) → maybe α where
  requested provide position = get (provide ()) (position ())

/// A pure helper whose additional supplied operand prevents unary identity elimination.
def supplied : array α → bool → array α where supplied a ignored = a

/// Read after evaluating the helper even when the index is out of range.
def helper_entry : array α → ℕ → maybe α where helper_entry a i = get (supplied a True) i

/// The helper is evaluated before the supplied index computation.
def helped : array α → (unit → ℕ) → maybe α where
  helped a position = get (supplied a True) (position ())

/// A computed constant deferred until a monitored native request uses it.
def stored : array bool where stored = make 1 False

/// Evaluate the stored array before testing whether an index fits.
def stored_entry : ℕ → maybe bool where stored_entry i = get stored i

/// A function value whose body does not run until it receives its unit input.
def source_index : unit → ℕ where source_index = (λignored. 0)

/// Ignore a function value without invoking it.
def ignore_index : (unit → ℕ) → bool where ignore_index unused = True

/// Passing a function value preserves its delayed entry hook.
def keep_index : bool where keep_index = ignore_index source_index

/// A constructor used to test when a partially supplied field is evaluated.
data captured = Captured (array bool) bool

/// Evaluate the stored field before returning the remaining constructor input.
def partial_stored : bool → bool → captured where partial_stored ignored = Captured stored

/// Applying a supplied function is observable even without a work hook.
def invoke_array : (array α → array α) → array α → array α where invoke_array f a = f a

/// A pure helper may return a supplied function without invoking it.
def return_array : (array α → array α) → array α → array α where return_array f = f

/// Read after invoking a callback through a named helper.
def indirect_entry : (array α → array α) → array α → ℕ → maybe α where
  indirect_entry f a i = get (invoke_array f a) i

/// Read after applying the function returned by a pure helper.
def returned_entry : (array α → array α) → array α → ℕ → maybe α where
  returned_entry f a i = get (return_array f a) i

/// Callback application precedes a supplied index computation.
def indirect_position : (array α → array α) → array α → (unit → ℕ) → maybe α where
  indirect_position f a position = get (invoke_array f a) (position ())

/// Replace the entry at an index.
def write : array α → ℕ → α → array α where write a i x = set a i x

/// Append an entry.
def extend : array α → α → array α where extend a x = push a x

/// Copies of an entry.
def filled : ℕ → α → array α where filled n x = make n x

/// The sum of the entries.
def total : array ℕ → ℕ where total a = fold (λx y. x + y) 0 a

/// Prepend an entry to the list stored at an index, reading the slot and
/// then writing it back.
def prepend_at : array (list α) → ℕ → α → array (list α) where
  prepend_at a i x = (case get a i of Nothing ⇒ a | Just xs ⇒ set a i (x # xs))

/// An array beside itself.
def paired : array α → array α × array α where paired a = (a, a)

/// The results of a lookup at each listed index.
fun lookups : (ℕ → maybe α) → list ℕ → list (maybe α) where
  lookups f [] = [] |
  lookups f (i # is) = f i # lookups f is

/// The entries at the listed indices, beside the array itself.
def looked_up : array α → list ℕ → list (maybe α) × array α where
  looked_up a is = (lookups (entry a) is, a)

/// The entries at the listed indices of an array extended by an entry.
def looked_up_extended : array α → α → list ℕ → list (maybe α) where
  looked_up_extended a x is = lookups (entry (extend a x)) is

/// The entries at the listed indices, read through the partial lookup of
/// the array itself.
def partial_lookups : array α → list ℕ → list (maybe α) where partial_lookups a is = lookups (get a) is

/// The entries at the listed indices, read through the partial lookup of
/// the array, beside the array itself.
def partial_kept : array α → list ℕ → list (maybe α) × array α where partial_kept a is = (lookups (get a) is, a)

/// The array extended by each listed entry in turn, each from the array
/// itself, through the partial push of the array.
def partial_pushes : array α → list α → list (array α) where partial_pushes a xs = Data.List.Basic.map (push a) xs

/// The first entry of a list, or else the first entry of an array.
def first_of : array α → list α → maybe α where
  first_of a xs = (case xs of [] ⇒ get a 0 | x # ys ⇒ Just x)

/// The first entry of an array, read from the list of its entries.
def first_entry : array α → maybe α where first_entry a = first_of a (entries a)

/// Entries beside the number of them counted so far.
structure tally α = Tally
  /// The entries.
  slots : array α,
  /// How many entries were counted.
  counted : ℕ

/// The entry of a tally at an index.
def tally_entry : tally α → ℕ → maybe α where tally_entry t i = get (slots t) i

/// The count of a tally after one more entry.
def tally_next : tally α → ℕ where tally_next t = counted t + 1

/// The entries of a tally at two indices and its next count, beside the
/// tally itself.
def tally_read : tally α → ℕ → ℕ → (maybe α × maybe α) × ℕ × tally α where
  tally_read t i j = ((tally_entry t i, tally_entry t j), tally_next t, t)

/// Mark the entry at an index of a tally and count it, unless it is
/// already marked.
def tally_mark : tally α → ℕ → α → tally α where
  tally_mark t i x = (case tally_entry t i of
    Nothing ⇒ t |
    Just y ⇒ Tally (set (slots t) i x) (counted t + 1))

/// The entries of a tally at two indices, read in place, beside the tally.
def tally_peek : tally α → ℕ → ℕ → (maybe α × maybe α) × tally α where
  tally_peek t i j = ((get (slots t) i, entry (slots t) j), t)

/// The entries of a tally at the listed indices.
def tally_lookups : tally α → list ℕ → list (maybe α) where tally_lookups t is = lookups (entry (slots t)) is

/// The entries of a tally at the listed indices, beside the tally.
def tally_looked_up : tally α → list ℕ → list (maybe α) × tally α where
  tally_looked_up t is = (tally_lookups t is, t)

/// Mark an index of an array of flags when a flag is set, then append the
/// flag.
def flagged : array bool → ℕ → bool → array bool where
  flagged a i b = push (if b then set a i True else a) b

/// A tally with one more entry counted.
def tally_bump : tally α → tally α where tally_bump t = with_counted (counted t + 1) t

/// Two arrays with a count recording appends to the first array.
structure ledger α = Ledger
  /// Entries in insertion order.
  recorded : array α,
  /// A second array of entries, updated independently.
  recent : array α,
  /// The number of recorded entries.
  recorded_count : ℕ

/// Append to the first array and increment its count through two setters.
def append_recorded : ledger α → α → ledger α where
  append_recorded state x =
    with_recorded_count (recorded_count state + 1)
      (with_recorded (push (recorded state) x) state)

/// Update the other array beside the composed helper's field transfers.
def record_entry : ledger α → α → ledger α where
  record_entry state x = with_recent (push (recent state) x) (append_recorded state x)

/// Retain both results when a helper's input must genuinely be copied.
def record_both : ledger α → α → ledger α × ledger α where
  record_both state x = (record_entry state x, state)

/// A named constant used inside a composed update.
def recording_flag : bool where recording_flag = False

/// Append the named flag and increment its count.
def append_flag : ledger bool → ledger bool where
  append_flag state =
    with_recorded_count (recorded_count state + 1)
      (with_recorded (push (recorded state) recording_flag) state)

/// Update a separate array beside a helper that reads a global constant.
def record_flag : ledger bool → ledger bool where
  record_flag state = with_recent (push (recent state) True) (append_flag state)

/// The entries of a tally beside the tally itself.
def tally_slots : tally α → array α × tally α where tally_slots t = (slots t, t)

/// An array of flags with the optional flag appended, or unset when it is
/// absent, then a flag.
def padded : array bool → maybe bool → bool → array bool where
  padded a m b = push (case m of Nothing ⇒ push a False | Just c ⇒ push a c) b

/// A tally beside an array.
def beside : tally α → array α → tally α × array α where beside t a = (t, a)

/// A tally beside its own entries, paired by a call.
def tally_beside : tally α → tally α × array α where tally_beside t = beside t (slots t)

/// Whether every list of a list has an entry that a test relates to a value.
def related_throughout : (ℕ → ℕ → bool) → ℕ → list (list ℕ) → bool where
  related_throughout test m xss = allb (anyb (test m)) xss

/// The entries of a list of pairs with each pair's entries given by a
/// function, swapped and appended in turn.
fun swapped_entries : (ℕ → ℕ × ℕ) → list ℕ → list ℕ where
  swapped_entries f [] = [] |
  swapped_entries f (k # ks) = (let (x, y) = f k in y # x # swapped_entries f ks)

/// Two lookups at an index, beside each other.
def looked_up_both : (ℕ → maybe α) → (ℕ → maybe α) → ℕ → maybe α × maybe α where
  looked_up_both f g i = (f i, g i)

/// The entries of an array at an index and the next, read by two lookups,
/// or its first entry.
def read_twice : array α → ℕ → bool → maybe α × maybe α where
  read_twice a i b = (if b then looked_up_both (λj. entry a j) (λk. entry a (k + 1)) i else (first_entry a, Nothing))

/// An array beside a list of lookups.
def beside_lookups : array α → list (maybe α) → array α × list (maybe α) where beside_lookups a l = (a, l)

/// An array beside its entries at the indices of a list, paired by a call.
def kept_lookups : array α → list ℕ → array α × list (maybe α) where
  kept_lookups a is = beside_lookups a (lookups (λi. entry a i) is)

/// An array beside a lookup at an index.
def beside_lookup : array α → (ℕ → maybe α) → ℕ → array α × maybe α where beside_lookup a f i = (a, f i)

/// An array beside its entry at an index, read by a lookup passed after it.
def kept_entry : array α → ℕ → array α × maybe α where kept_entry a i = beside_lookup a (λj. entry a j) i

/// The entry of a tally at its count.
def tally_counted_entry : tally α → maybe α where tally_counted_entry t = tally_entry t (counted t)

/// The entry of a tally at its count, beside the tally.
def tally_counted_beside : tally α → maybe α × tally α where tally_counted_beside t = (tally_counted_entry t, t)

/// Two arrays side by side.
structure halves α = Halves
  /// The left array.
  left : array α,
  /// The right array.
  right : array α

/// The first entry of the left array of two.
def first_left : halves α → maybe α where first_left h = get (left h) 0

/// Two arrays, each extended: the left by an entry and the right by the
/// left's first entry, or that entry when the left is empty.
def halves_extended : halves α → α → halves α where
  halves_extended h x =
    with_right (push (right h) (case first_left h of Nothing ⇒ x | Just y ⇒ y)) (with_left (push (left h) x) h)

/// Whether a list has an entry.
def has_entries : list α → bool where has_entries xs = (case xs of [] ⇒ False | y # ys ⇒ True)

/// The entries of an array, tested before they are returned.
def tested_entries : array α → list α where
  tested_entries a = (if has_entries (entries a) then entries a else [])

/// An array extended by an entry, beside the size it had before.
def extended_beside_size : array α → α → array α × ℕ where
  extended_beside_size a x = (let b = push a x in (b, size a))

/// Whether a test accepts every indexed entry of a nonempty list, the array
/// extended by each entry in turn.
fun accepted_throughout : (ℕ → α → bool) → array α → list (ℕ × α) → bool where
  accepted_throughout f a [] = False |
  accepted_throughout f a ((i, x) # xs) = f i x && (case xs of [] ⇒ True | y # ys ⇒ accepted_throughout f (push a x) xs)

/// An optional value, kept only when a test accepts it.
def kept_when : (α → bool) → maybe α → maybe α where
  kept_when admit m = (case m of Nothing ⇒ Nothing | Just x ⇒ (if admit x then Just x else Nothing))

/// Whether an array has a first entry.
def has_first : array α → bool where has_first a = (case get a 0 of Nothing ⇒ False | Just x ⇒ True)

/// An optional array, kept only when it has a first entry.
def kept_nonempty : maybe (array α) → maybe (array α) where kept_nonempty m = kept_when (λa. has_first a) m

/// An optional array, kept only when a named test finds a first entry.
def kept_named : maybe (array α) → maybe (array α) where kept_named m = kept_when has_first m

/// Whether an array extended by an entry has a first entry.
def first_grown : α → array α → bool where first_grown x a = has_first (push a x)

/// An optional array, kept only when it has a first entry once extended.
def kept_grown : α → maybe (array α) → maybe (array α) where kept_grown x m = kept_when (first_grown x) m

/// A test applied to a value, taking the value as given.
def tested : (α → bool) → α → bool where tested admit x = admit x

/// An optional value kept by a test, and kept by the same test applied
/// through a helper that takes its argument as given.
def kept_twice : (α → bool) → maybe α → maybe α × maybe α where
  kept_twice admit m = (kept_when admit m, kept_when (tested admit) m)

/// Keeping by a test applied through a helper, as a function of the
/// optional value.
def kept_through : (α → bool) → maybe α → maybe α where kept_through admit = kept_when (tested admit)

/// Whether a test accepts a value with every index of a list's suffixes,
/// the value passed to the test only at a one-entry suffix.
fun all_accepted : (α → ℕ → bool) → α → list ℕ → bool where
  all_accepted test m [] = True |
  all_accepted test m [i] = test m i |
  all_accepted test m (i # j # is) = (all_accepted test m (j # is) && all_accepted test m is)

/// An array, kept when a test accepts it with each listed index.
def kept_accepted : (array α → ℕ → bool) → array α → list ℕ → maybe (array α) where
  kept_accepted test a is = (if all_accepted test a is then Just a else Nothing)

/// A tally counting each index of a list until one with no entry.
fun tally_restore : tally α → list ℕ → tally α where
  tally_restore t [] = t |
  tally_restore t (i # is) = (case tally_entry t i of
    Nothing ⇒ t |
    Just x ⇒ tally_restore (with_counted (counted t + 1) t) is)

/// An array with an entry replaced, beside the array as it was.
def updated_beside : array α → ℕ → α → array α × array α where updated_beside a i x = (write a i x, a)

/// The sum of the entries, each read back from a copy of the array whose
/// first entry the fold replaces by it.
def reread_total : array ℕ → ℕ where
  reread_total a = fold (λs x. s + (case get (set a 0 x) 0 of Nothing ⇒ 0 | Just y ⇒ y)) 0 a

/// A natural added to itself.
def twice : ℕ → ℕ where twice x = x + x

/// Each entry of a list doubled, as a present value.
def present_doubles : list ℕ → list (maybe ℕ) where present_doubles xs = Data.List.Basic.map (Just ∘ twice) xs

/// A tally of the same entries for each listed count.
def tallies : array α → list ℕ → list (tally α) where tallies a ns = Data.List.Basic.map (Tally a) ns

/// The entries of a tally at each listed index, each read through a lookup,
/// beside the tally.
def tally_each : tally α → list ℕ → list (list (maybe α)) × tally α where
  tally_each t is = (Data.List.Basic.map (λi. lookups (tally_entry t) [i]) is, t)

/// The count and entries of a tally, beside the number of listed indices,
/// each read through a lookup.
def tally_counts : tally α → list ℕ → ℕ × array α × ℕ where
  tally_counts t is = (counted t, slots t, Data.List.Basic.length (Data.List.Basic.map (λi. lookups (tally_entry t) [i]) is))

/// The sum of an array's entries, beside the array.
def summed : array ℕ → ℕ × array ℕ where summed a = (Data.Array.Basic.fold (λs x. s + x) 0 a, a)

/// A natural shifted by an amount.
def shifted : ℕ → ℕ → ℕ where shifted k x = x + k

/// Each entry shifted twice by an amount: once by the stored shift itself
/// and once by a closure calling it.
def shifted_twice : ℕ → list ℕ → list ℕ where
  shifted_twice k xs = (let f = shifted k in Data.List.Basic.map (λx. f x) (Data.List.Basic.map f xs))

/// The empty array of naturals.
def no_naturals : array ℕ where no_naturals = Array.empty

/// The empty array of flags.
def no_flags : array bool where no_flags = Array.empty

/// The entry at an index, or a default at or beyond the end.
def entry_or : α → array α → ℕ → α where entry_or d a i = default d (get a i)

/// The length of an array of the given length, which a target that cannot
/// hold it refuses to build.
def big : array ℕ → ℕ → ℕ where big a n = Array.length (make n (Array.length a))

/// The size of an array extended by an entry, or a big length when the
/// count is zero.
def guarded_early : array ℕ → ℕ → ℕ where
  guarded_early a n = (let b = push a 0 in (if n == 0 then big a n else Array.length b))

/// A big length, tested by the second operand of a conjunction and
/// returned by its branch.
def guarded_case : array ℕ → ℕ → ℕ where
  guarded_case a n = (if n == 0 && big a n == 0 then big a n else 7)

/// A test of a big length in the second operand of a conjunction, beside the
/// size of an extended array.
def guarded_conj : array ℕ → ℕ → bool where
  guarded_conj a n = (let b = push a 0 in (n == 0 && big a n == 0) || Array.length b == 0)

/// An array and a tag.
structure bin = Bin
  /// The items.
  items : array ℕ,
  /// The tag.
  tag : ℕ

/// Whether an array as long as the count holds no entry.
def big_bin : bin → ℕ → bool where big_bin r n = (Array.length (make n (tag r)) == 0)

/// A record rebuilt after a test of it in the second operand of a
/// conjunction.
def guarded_record : bin → ℕ → bin where
  guarded_record r n = (if n == 0 && big_bin r n then Bin (items r) 0 else Bin (push (items r) 1) (tag r))

/// The size of an extended array for the empty list, and a big length
/// otherwise.
def guarded_list : array ℕ → list ℕ → ℕ → ℕ where
  guarded_list a xs n = (let b = push a 0 in (case xs of [] ⇒ Array.length b | y # ys ⇒ big a n))

/// The size of an extended array for no value, and a big length otherwise.
def guarded_maybe : array ℕ → maybe ℕ → ℕ → ℕ where
  guarded_maybe a m n = (let b = push a 0 in (case m of Nothing ⇒ Array.length b | Just y ⇒ big a n))

/// A big length, tested by the second operand of a disjunction and
/// returned by its branch.
def guarded_disj : array ℕ → ℕ → ℕ where
  guarded_disj a n = (if notb (n == 0) || big a n == 0 then 1 else big a n)

/// A big length, tested in a branch of a condition and returned by the
/// branch that condition selects.
def guarded_nested : array ℕ → ℕ → ℕ where
  guarded_nested a n = (if (if n == 0 then big a n == 0 else False) then big a n else 7)

/// A big length, tested in the zero case of the count and returned by the
/// branch that case selects.
def guarded_zero : array ℕ → ℕ → ℕ where
  guarded_zero a n = (if (case n of Zero ⇒ big a n == 0 | Suc m ⇒ False) then big a n else 7)

/// An array with its first entry replaced by the size of another.
def sized_by : array ℕ → array ℕ → array ℕ where sized_by a b = set a 0 (Array.length b)

/// An array with its first entry replaced by its own size: an operand that
/// only lends the array beside one that takes it.
def self_sized : array ℕ → array ℕ where self_sized a = sized_by a a

/// Two arrays side by side.
structure duo = Duo
  /// The first array.
  first : array ℕ,
  /// The second array.
  second : array ℕ

/// A pair of arrays beside a depth.
structure nest = Nest
  /// The pair.
  inner : duo,
  /// A depth.
  depth : ℕ

/// The nest with the first entry of its first array set to nine, beside
/// that array as it was.
def nest_update : nest → nest × array ℕ where
  nest_update s = (with_inner (with_first (set (first (inner s)) 0 9) (inner s)) s, first (inner s))

/// The sum of a starting count and the length of every proper tail of a list.
fun tail_lengths : list ℕ → ℕ → ℕ where
  tail_lengths [] n = n |
  tail_lengths (x # xs) n = tail_lengths xs (n + Data.List.Basic.length xs)

/// The size of an array after counting down from `n`, each step replacing the
/// array by a fresh one of two entries.
fun refreshed : array ℕ → ℕ → ℕ where
  refreshed p Zero = Array.length p |
  refreshed p (Suc m) = refreshed (make 2 m) m

/// A function applied to an array twice.
def apply_twice : (array ℕ → array ℕ) → array ℕ → array ℕ × array ℕ where
  apply_twice f a = (f a, f a)

/// An array extended by five, twice over.
def extended_twice : array ℕ → array ℕ × array ℕ where extended_twice a = apply_twice (λb. push b 5) a

/// The sum, over the entries of an array, of the size of the array extended
/// by each entry.
def extended_sizes : array ℕ → ℕ where extended_sizes a = fold (λs x. s + Array.length (push a x)) 0 a
|}

let roots = List.map (( ^ ) "ArrayClient.") ["of_entries"; "entries"; "size"; "entry"; "write"; "extend"; "filled"; "total"; "prepend_at"; "paired"; "looked_up";
  "looked_up_extended"; "first_entry"; "tally_read"; "tally_mark"; "tally_peek"; "tally_looked_up"; "flagged"; "tally_bump"; "tally_slots"; "padded"; "tally_restore"; "tally_beside"]

let attempt ?(roots = roots) ?(arrays = true) ?(indices = true) ?(slots = false) ?(additions = true) ?(options = "") backend =
  let profile, module_name, type_name = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let text = Printf.sprintf {|version = 1
theories = ["ArrayClient"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list"%s]
[targets.test]
profile = %S
[targets.test.natural]
type = [%S, %S]
literal = [%S, "natural_literal"]
small_literal = [%S, "natural_of_small"]
successor = [%S, "successor_natural"]
predecessor = [%S, "predecessor_natural"]
%ssubtract = [%S, "subtract_natural"]
equal = [%S, "equal_natural"]
%scontract = "Exact unbounded naturals under the documented runtime contract"
%s%s|} (String.concat ", " (List.map (Printf.sprintf "%S") roots))
      (if arrays then {|, "Language.Extraction.Mappings.Array.array"|} else "") profile module_name type_name
      module_name module_name module_name module_name
      (if additions then Printf.sprintf "add = [%S, \"add_natural\"]\n" module_name else "")
      module_name module_name
      (if indices then Printf.sprintf "index = [%S, \"natural_index\"]\nof_index = [%S, \"natural_of_index\"]\n%s"
           module_name module_name (if slots then Printf.sprintf "slot = [%S, \"natural_slot\"]\n" module_name else "")
       else "")
      (* A record's updates are called from another module. *)
      (if backend = "rust" && List.mem "ArrayClient.tally_restore" roots then "[targets.test.symbols.\"ArrayClient.tally_restore\"]\nmodules = [\"restore\"]\n" else "")
      options in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///native-array.toml" ~version:0 text)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd config.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~registry:Backend.defaults ~target theory plan

let generate ?roots ?arrays ?slots ?options backend =
  let generated = attempt ?roots ?arrays ?slots ?options backend in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

(* The definitions a generation names as refused by their own lowering. *)
let refused (generated : Generation.t) =
  List.filter_map (fun (event : Functional_native.event) ->
      if event.state = Functional_native.Failed then Some (Symbol_reference.name event.constant) else None)
    generated.native_states

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

let run name test =
  if not (Array.exists (( = ) "--ocaml-lookup") Sys.argv)
     || name = "OCaml array operations are the persistent array's own"
     || name = "OCaml array reads avoid getter closures without skipping operand effects"
     || name = "OCaml reads and updates test the natural model's slot against the length"
     || name = "monitored array operands charge only array traversals"
     || name = "unmonitored helpers cannot hide callback application effects"
  then Check.run name test

let () =
  run "OCaml presents arrays as persistent arrays" (fun () ->
      let roots = List.map (( ^ ) "ArrayClient.") ["of_entries"; "entries"; "paired"; "tested_entries"] in
      let candidate = generate ~roots "ocaml" in
      let text = source candidate in
      check "the support module is declared" (contains text "module Persistent_array : sig");
      check "the array type abbreviates a persistent array" (contains text "type 'a array = 'a Persistent_array.t");
      check "the constructor converts from the list" (contains text "Persistent_array.of_list xs");
      check "a match converts back to the list" (contains text "Persistent_array.to_list a");
      check "the interface exposes the support module"
        (contains (List.find (fun (artifact : Native.artifact) -> artifact.role = Interface) candidate.artifacts).contents
           "val of_list : 'a list -> 'a t");
      check "the persistence assumption is stated" (List.exists (fun assumption ->
          contains assumption "Persistent_array" && contains assumption "two domains") candidate.assumptions);
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let naturals = Stdlib.List.map n
let same = Stdlib.List.equal Graded_rational.equal_natural
let () =
  let a = of_entries (naturals [1; 2; 3]) in
  assert (same (entries a) (naturals [1; 2; 3]));
  let b, c = paired a in
  assert (same (entries b) (entries c));
  assert (same (tested_entries a) (naturals [1; 2; 3]));
  assert (tested_entries (of_entries []) = [])
|} candidate);
  run "unmonitored helpers cannot hide callback application effects" (fun () ->
      let candidate = generate ~roots:(List.map (( ^ ) "ArrayClient.")
          ["indirect_entry"; "returned_entry"; "indirect_position"]) "ocaml" in
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = Persistent_array.of_list [11; 22] in
  let beyond = Graded_rational.natural_literal "18446744073709551616" in
  let calls = ref 0 in
  let provide value = incr calls; value in
  assert (indirect_entry provide a beyond = None);
  assert (!calls = 1);
  assert (returned_entry provide a beyond = None);
  assert (!calls = 2);
  assert (returned_entry provide a (n 1) = Some 22);
  assert (!calls = 3);
  let events = ref [] in
  assert (indirect_position (fun value -> events := "array" :: !events; value) a
      (fun _ -> events := "index" :: !events; beyond) = None);
  assert (List.rev !events = ["array"; "index"]);
  List.iter (fun error ->
      (match indirect_entry (fun _ -> raise error) a beyond with
       | _ -> assert false | exception caught -> assert (caught == error));
      (match returned_entry (fun _ -> raise error) a beyond with
       | _ -> assert false | exception caught -> assert (caught == error)))
    [Failure "indirect callback fault"; Sys.Break; Out_of_memory]
|} candidate);
  run "monitored array operands charge only array traversals" (fun () ->
      let roots = List.map (( ^ ) "ArrayClient.")
          ["supplied"; "helper_entry"; "helped"; "stored"; "stored_entry"; "keep_index"; "partial_stored"] in
      let candidate = generate ~roots
          ~options:"[targets.test.options]\nstep = [\"Budget\", \"tick\"]\n" "ocaml" in
      let support = ["budget", {|exception Cancelled
val reset : unit -> unit
val calls : unit -> int
val fail_on : int -> exn -> unit
val tick : unit -> unit
|}, {|exception Cancelled
let count = ref 0
let failure = ref None
let reset () = count := 0; failure := None
let calls () = !count
let fail_on step error = failure := Some (step, error)
let tick () =
  incr count;
  match !failure with Some (step, error) when step = !count -> raise error | _ -> ()
|}] in
      Native_client.exact_ocaml ~support ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = Persistent_array.of_list [11; 22] in
  let beyond = Graded_rational.natural_literal "18446744073709551616" in
  (* Nonrecursive helpers and reads of the current version charge nothing. *)
  Budget.reset ();
  assert (helper_entry a beyond = None);
  assert (helper_entry a (n 1) = Some 22);
  assert (keep_index);
  assert (Budget.calls () = 0);
  (* The stored array is made, one entry, at each use of the constant. *)
  Budget.reset ();
  assert (stored_entry beyond = None);
  assert (Budget.calls () = 1);
  Budget.reset ();
  assert (stored_entry (n 0) = Some false);
  assert (Budget.calls () = 1);
  (* The stored field is made before the partial constructor is returned. *)
  Budget.reset ();
  let complete = partial_stored true in
  assert (Budget.calls () = 1);
  (match complete false with Captured (_, false) -> () | _ -> assert false);
  List.iter (fun index ->
      let result = helped a (fun _ -> index) in
      assert (result = (if Graded_rational.equal_natural index beyond then None else Some 11)))
    [beyond; n 0];
  let foreign = Failure "array traversal fault" in
  List.iter (fun error ->
      Budget.reset (); Budget.fail_on 1 error;
      (match stored_entry beyond with
       | _ -> assert false | exception caught -> assert (caught == error));
      Budget.reset (); Budget.fail_on 1 error;
      (match partial_stored true with
       | _ -> assert false | exception caught -> assert (caught == error))) [foreign; Budget.Cancelled; Out_of_memory];
  Budget.reset ();
  (match helped a (fun _ -> raise foreign) with
   | _ -> assert false | exception error -> assert (error == foreign))
|} candidate);
  run "OCaml array operations are the persistent array's own" (fun () ->
      let roots = List.map (( ^ ) "ArrayClient.") ["of_entries"; "entries"; "size"; "entry"; "write"; "extend"; "filled";
        "total"; "prepend_at"; "looked_up"; "looked_up_extended"; "first_entry"; "flagged"; "padded"] in
      let candidate = generate ~roots "ocaml" in
      let text = source candidate in
      check "indexing converts the index and reads the array"
        (contains text "match Graded_rational.natural_index i with"
         && contains text "Some index -> Persistent_array.get a index"
         && not (contains text "Option.bind"));
      check "the length converts back to a natural"
        (contains text "Graded_rational.natural_of_index (Persistent_array.length a)");
      check "an update writes the converted index, and leaves the array beyond it"
        (contains text "Persistent_array.set a index x" && contains text "| None -> a");
      check "a push appends" (contains text "Persistent_array.push a x");
      check "make fills a persistent array" (contains text "Persistent_array.make");
      check "a fold is the persistent array's" (contains text "Persistent_array.fold");
      check "no list helper computes an operation" (not (contains text "nth ") && not (contains text "replace "));
      check "a match only reading the list is the conversion" (contains text "let to_list array = Persistent_array.to_list array");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let naturals = Stdlib.List.map n
let same = Stdlib.List.equal Graded_rational.equal_natural
let entry_is a i expected = Stdlib.Option.equal Graded_rational.equal_natural (entry a (n i)) expected
let () =
  let a = of_entries (naturals [1; 2; 3]) in
  assert (Graded_rational.equal_natural (size a) (n 3));
  assert (entry_is a 1 (Some (n 2)));
  assert (entry_is a 3 None);
  assert (same (entries (write a (n 0) (n 9))) (naturals [9; 2; 3]));
  assert (same (entries (write a (n 7) (n 9))) (naturals [1; 2; 3]));
  assert (same (entries (extend a (n 4))) (naturals [1; 2; 3; 4]));
  assert (entries (filled (n 2) true) = [true; true]);
  assert (entries (filled (n 0) true) = []);
  let beyond = Graded_rational.natural_literal "18446744073709551616" in
  assert (entry a beyond = None);
  assert (same (entries (write a beyond (n 9))) (naturals [1; 2; 3]));
  assert (Graded_rational.equal_natural (total (extend a (n 4))) (n 10));
  let table = of_entries [[]; [n 1]] in
  let lists t = Stdlib.List.map (Stdlib.List.map Graded_rational.integer_of_natural) (entries t) in
  assert (lists (prepend_at table (n 1) (n 5)) = [[]; [Z.of_int 5; Z.of_int 1]]);
  assert (lists (prepend_at table (n 2) (n 5)) = lists table);
  let found, kept = looked_up a (naturals [2; 5]) in
  assert (Stdlib.List.length found = 2 && same (entries kept) (naturals [1; 2; 3]));
  assert (looked_up_extended a (n 4) (naturals [3]) <> [None]);
  assert (first_entry a <> None && first_entry (of_entries []) = None);
  assert (entries (flagged (of_entries [false; false]) (n 1) true) = [false; true; true]);
  assert (entries (padded (of_entries [true]) None false) = [true; false; false]);
  (* Every earlier version keeps its entries. *)
  assert (same (entries a) (naturals [1; 2; 3]))
|} candidate);
  run "OCaml array reads avoid getter closures without skipping operand effects" (fun () ->
      let candidate = generate ~roots:["ArrayClient.entry"; "ArrayClient.requested"] "ocaml" in
      check "reads introduce no partial getter"
        (not (contains (source candidate) "Option.bind"));
      check "an array a callback provides stays persistent"
        (contains (source candidate) "module Persistent_array");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = Persistent_array.of_list [11; 22; 33] in
  let events = ref [] in
  let provide _ = events := "array" :: !events; a in
  let position value _ = events := "index" :: !events; value in
  assert (requested provide (position (n 1)) = Some 22);
  assert (List.rev !events = ["array"; "index"]);
  events := [];
  assert (requested provide (position (Graded_rational.natural_literal "18446744073709551616")) = None);
  assert (List.rev !events = ["array"; "index"]);
  let foreign = Failure "array operand fault" in
  events := [];
  (match requested (fun _ -> raise foreign) (position (n 0)) with
   | _ -> assert false | exception error -> assert (error == foreign));
  assert (!events = []);
  events := [];
  (match requested provide (fun _ -> raise foreign) with
   | _ -> assert false | exception error -> assert (error == foreign));
  assert (!events = ["array"]);
  let index = n 1 in
  let count = 10000 in
  let before = Gc.allocated_bytes () in
  for _ = 1 to count do assert (entry a index = Some 22) done;
  let allocated = Gc.allocated_bytes () -. before in
  (* Two option blocks per lookup (index and result), without a getter
     closure. Leave room for boxed measurement counters. *)
  if allocated >= float_of_int (count * 6 * (Sys.word_size / 8) + 4096) then
    failwith (Printf.sprintf "array lookups allocated %.0f bytes for %d reads" allocated count)
|} candidate);
  run "OCaml reads and updates test the natural model's slot against the length" (fun () ->
      let candidate = generate ~slots:true ~roots:(List.map (( ^ ) "ArrayClient.") ["entry"; "entry_or"; "write"]) "ocaml" in
      let text = source candidate in
      check "an index converts by the slot" (contains text "Graded_rational.natural_slot" && not (contains text "natural_index"));
      check "a read matched at once takes its entry or the default in one call"
        (contains text "Linear_array.entry_or");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = Linear_array.of_list [11; 22; 33] in
  let huge = Graded_rational.natural_literal "18446744073709551616" in
  assert (entry a (n 1) = Some 22 && entry a (n 3) = None && entry a huge = None);
  assert (entry_or 0 a (n 2) = 33 && entry_or 0 a (n 3) = 0 && entry_or 0 a huge = 0);
  assert (Linear_array.to_list (write a (n 1) 5) = [11; 5; 33]);
  assert (Linear_array.to_list (write a huge 5) = [11; 22; 33]);
  assert (Linear_array.to_list a = [11; 22; 33]);
  let index = n 1 in
  let count = 10000 in
  let before = Gc.allocated_bytes () in
  for _ = 1 to count do assert (entry_or 0 a index = 22) done;
  let allocated = Gc.allocated_bytes () -. before in
  (* A read matched at once builds no option. *)
  if allocated >= float_of_int (count * (Sys.word_size / 8)) then
    failwith (Printf.sprintf "a matched read allocated %.0f bytes for %d reads" allocated count)
|} candidate;
      let candidate = generate ~slots:true ~roots:["ArrayClient.requested"] "ocaml" in
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = Persistent_array.of_list [11; 22; 33] in
  let events = ref [] in
  let provide _ = events := "array" :: !events; a in
  let position value _ = events := "index" :: !events; value in
  assert (requested provide (position (n 1)) = Some 22);
  assert (requested provide (position (Graded_rational.natural_literal "18446744073709551616")) = None);
  assert (List.rev !events = ["array"; "index"; "array"; "index"])
|} candidate);
  run "every version of an OCaml array keeps its entries" (fun () ->
      let roots = List.map (( ^ ) "ArrayClient.") ["of_entries"; "entries"; "write"; "extend"; "entry"; "updated_beside";
        "reread_total"] in
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let naturals = Stdlib.List.map n
let same = Stdlib.List.equal Graded_rational.equal_natural
let () =
  let a = of_entries (naturals [1; 2; 3]) in
  let b = write a (n 0) (n 9) in
  let c = extend b (n 4) in
  let d = write a (n 2) (n 7) in
  let e = extend a (n 5) in
  (* Each version is read after others were built from it and from each
     other, so the shared entries are rerooted back and forth. *)
  for _ = 1 to 3 do
    assert (same (entries c) (naturals [9; 2; 3; 4]));
    assert (same (entries a) (naturals [1; 2; 3]));
    assert (same (entries d) (naturals [1; 2; 7]));
    assert (same (entries b) (naturals [9; 2; 3]));
    assert (same (entries e) (naturals [1; 2; 3; 5]))
  done;
  let changed, kept = updated_beside a (n 1) (n 8) in
  assert (same (entries changed) (naturals [1; 8; 3]) && same (entries kept) (naturals [1; 2; 3]));
  assert (Graded_rational.equal_natural (reread_total a) (n 6));
  (* Updating only the latest version takes constant time. *)
  let size = 200_000 in
  let rec fill version i = if i = size then version else fill (extend version (n i)) (i + 1) in
  let rec bump version i = if i = size then version else bump (write version (n i) (n (i + 1))) (i + 1) in
  let large = bump (fill (of_entries []) 0) 0 in
  assert (entry large (n (size - 1)) = Some (n size))
|} (generate ~roots "ocaml"));
  (* The empty array is a computed value of a polymorphic type, which OCaml
     would fix at its first use; it takes the unit value instead, so both
     uses keep their own types. Updated in place, the constants holding
     arrays do too, so that each use, the caller's included, has its own. *)
  run "OCaml computes a polymorphic empty array at each of its types" (fun () ->
      let candidate = generate ~roots:(List.map (( ^ ) "ArrayClient.") ["no_naturals"; "no_flags"]) "ocaml" in
      check "the empty array takes the unit value" (contains (source candidate) "let empty () = Linear_array.of_list []");
      check "each use supplies it" (contains (source candidate) "let no_naturals () = Data.Array.Basic.empty ()");
      Native_client.exact_ocaml ~client:{|open Graded
let () =
  assert (Linear_array.length (no_naturals ()) = 0);
  assert (Linear_array.length (Linear_array.push (no_flags ()) true) = 1);
  assert (Linear_array.length (no_flags ()) = 0)|} candidate);
  run "OCaml array indexing needs the natural model's index conversions" (fun () ->
      let generated = attempt ~indices:false "ocaml" in
      check "generation is refused" (not (Generation.successful generated));
      check "the refusal names the missing role" (List.exists (fun (problem : Problem.t) ->
          problem.code = Problem.MappingNaturalOperation && contains problem.message "index") generated.problems);
      (* Lowering goes on past a refused definition, so that partial
         publication sets aside every root such a refusal reaches at once. *)
      check ("each definition refused on its own is named by the one generation: " ^ String.concat ", " (refused generated))
        (List.for_all (fun name -> List.mem name (refused generated)) ["ArrayClient.size"; "ArrayClient.entry"]));
  run "OCaml keeps arrays as their datatype" (fun () ->
      (* Only the operations the client uses: the arrays-as-records export
         of every root spends close to the default search budget. *)
      let roots = List.map (( ^ ) "ArrayClient.") ["of_entries"; "entries"; "size"; "extend"; "filled"; "total"] in
      let candidate = generate ~roots ~arrays:false "ocaml" in
      check "the array is a record of its entries" (contains (source candidate) "to_list :");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let () =
  let a = of_entries [n 1; n 2] in
  assert (Graded_rational.equal_natural (size a) (n 2));
  assert (Graded_rational.equal_natural (total (extend a (n 4))) (n 7));
  assert (Stdlib.List.length (entries (filled (n 3) true)) = 3)
|} candidate);
  run "Rust presents arrays as vectors" (fun () ->
      let candidate = generate "rust" in
      let text = source candidate in
      check "no array declaration is generated" (not (contains text "pub struct Array"));
      check "arrays are vectors in signatures" (contains text "Vec<T>");
      check "the constructor converts from the deque of entries" (contains text "Vec::from(");
      check "a match converts back to the deque" (contains text "VecDeque::from(");
      check "indexing reads the vector" (contains text ".get(index)).cloned()");
      check "the length is the vector's" (contains text ".len())");
      check "an update writes in place" (contains text ".get_mut(index)");
      check "a push appends in place" (contains text ".push(");
      check "make fills a vector" (contains text "vec![");
      check "a fold borrows its vector" (contains text "pub fn total(a: &[Natural])");
      check "a slot read and written back is taken out, not copied" (contains text "mem::take(slot)");
      check "a read borrows its array as a slice" (contains text "pub fn entry<T: Clone>(a: &[T]");
      check "a closure that only reads an array used later borrows it" (contains text "let a = &a;");
      check "a partial application evaluates its array argument first" (contains text "extend(a, x)");
      check "a value lent to a call is copied for a later argument that moves it"
        (contains text "first_of(&a, entries(a.clone()))");
      check "a record only read is borrowed" (contains text "fn tally_entry<T: Clone>(t: &Tally<T>");
      check "a field moved out of a borrowed record is copied" (contains text "fn tally_next<T>(t: &Tally<T>)"
          && contains text "counted_1.clone()");
      check "a record a branch reads only through its fields is taken apart there"
        (contains text "let Tally {\n                slots: slots_1,\n                counted: counted_1,\n            } = t;");
      check "a field only read is borrowed in place" (contains text "t.slots.get(index)" && contains text "entry(&t.slots, j)");
      check "a closure reads a field of a borrowed record through its reference"
        (contains text "fn tally_lookups<T: Clone>(t: &Tally<T>" && contains text "entry(slots_1, argument)");
      check "a Boolean case analysis in an argument evaluates only its branch taken"
        (contains text "let array = if b {");
      check "a record update reading the record is a construction from its fields"
        (contains text "        counted: add_natural(counted_1, ");
      check "a field read from a record used later copies only the field" (contains text "(t.slots.clone(), t)");
      check "a case analysis by an eliminator evaluates only its branch taken"
        (contains text "match m {" && not (contains text "a.clone(), false"));
      check "an update called from another module is a construction from the record's fields"
        (contains text "t = super::Tally {\n                        slots: slots_1,");
      check "a field read after its record is moved is read first"
        (contains text "let read = t.slots.clone();\n    beside(t, read)");
      check "no list helper computes an operation" (not (contains text "nth(") && not (contains text "replace("));
      check "the copies made are reported" (match candidate.clones with
          | [{kind = "array"; array = true; value = "a"; item}; {kind = "array"; array = true; value = "t.slots"; item = beside};
             {kind = "array"; array = true; value = "t.slots"; item = slots}; {kind = "array"; array = true; value = "a"; item = past}] ->
              contains item "paired" && contains beside "tally_beside" && contains slots "tally_slots" && contains past "first_entry"
          | _ -> false);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn naturals(values: &[u64]) -> Vec<Natural> {
    values.iter().copied().map(n).collect()
}
fn main() {
    let a: Vec<Natural> = of_entries(naturals(&[1, 2, 3]).into());
    assert_eq!(a, naturals(&[1, 2, 3]));
    assert_eq!(entries(a.clone()), VecDeque::from(naturals(&[1, 2, 3])));
    assert_eq!(size(&a), n(3));
    assert_eq!(entry(&a, n(1)), Some(n(2)));
    assert_eq!(entry(&a, n(3)), None);
    assert_eq!(write(a.clone(), n(0), n(9)), naturals(&[9, 2, 3]));
    assert_eq!(write(a.clone(), n(7), n(9)), naturals(&[1, 2, 3]));
    assert_eq!(extend(a.clone(), n(4)), naturals(&[1, 2, 3, 4]));
    assert_eq!(filled(n(2), true), vec![true, true]);
    assert_eq!(filled(n(0), true), Vec::<bool>::new());
    let beyond = graded_rational::natural_literal("18446744073709551616");
    assert_eq!(entry(&a, beyond.clone()), None);
    assert_eq!(write(a.clone(), beyond, n(9)), naturals(&[1, 2, 3]));
    assert_eq!(paired(a.clone()), (a.clone(), a.clone()));
    let table: Vec<VecDeque<Natural>> = vec![VecDeque::new(), VecDeque::from(naturals(&[1]))];
    assert_eq!(prepend_at(table.clone(), n(1), n(5)), vec![VecDeque::new(), VecDeque::from(naturals(&[5, 1]))]);
    assert_eq!(prepend_at(table.clone(), n(0), n(5)), vec![VecDeque::from(naturals(&[5])), VecDeque::from(naturals(&[1]))]);
    assert_eq!(prepend_at(table.clone(), n(2), n(5)), table);
    let (found, kept) = looked_up(a.clone(), VecDeque::from(naturals(&[2, 5])));
    assert_eq!((found, kept), (VecDeque::from(vec![Some(n(3)), None]), a.clone()));
    assert_eq!(looked_up_extended(a.clone(), n(4), VecDeque::from(naturals(&[3]))), VecDeque::from(vec![Some(n(4))]));
    assert_eq!(first_entry(a.clone()), Some(n(1)));
    let t = Tally { slots: a.clone(), counted: n(3) };
    let (found, (next, kept)) = tally_read(t, n(0), n(3));
    assert_eq!((found, next, kept.slots), ((Some(n(1)), None), n(4), a.clone()));
    let marked = tally_mark(Tally { slots: a.clone(), counted: n(0) }, n(1), n(7));
    assert_eq!((marked.slots, marked.counted), (naturals(&[1, 7, 3]), n(1)));
    let unmarked = tally_mark(Tally { slots: a.clone(), counted: n(0) }, n(5), n(7));
    assert_eq!((unmarked.slots, unmarked.counted), (a.clone(), n(0)));
    let (peeked, kept) = tally_peek(Tally { slots: a.clone(), counted: n(0) }, n(2), n(0));
    assert_eq!((peeked, kept.slots), ((Some(n(3)), Some(n(1))), a.clone()));
    let (found, kept) = tally_looked_up(Tally { slots: a.clone(), counted: n(0) }, VecDeque::from(naturals(&[1, 4])));
    assert_eq!((found, kept.slots), (VecDeque::from(vec![Some(n(2)), None]), a.clone()));
    assert_eq!(flagged(vec![false, false], n(1), true), vec![false, true, true]);
    assert_eq!(flagged(vec![false, false], n(1), false), vec![false, false, false]);
    let (beside, slots) = tally_beside(Tally { slots: a.clone(), counted: n(3) });
    assert_eq!((beside.slots, beside.counted, slots), (a.clone(), n(3), a.clone()));
    let restored = restore::tally_restore(
        Tally { slots: vec![Some(n(1)), None], counted: n(0) },
        ::std::collections::VecDeque::from(vec![n(0), n(1), n(2), n(0)]));
    assert_eq!(restored.counted, n(2));
    let bumped = tally_bump(Tally { slots: a.clone(), counted: n(2) });
    assert_eq!((bumped.slots, bumped.counted), (a.clone(), n(3)));
    assert_eq!(padded(vec![false], None, true), vec![false, false, true]);
    assert_eq!(padded(vec![false], Some(true), true), vec![false, true, true]);
    let (slots, kept) = tally_slots(Tally { slots: a.clone(), counted: n(2) });
    assert_eq!((slots, kept.counted), (a.clone(), n(2)));
    assert_eq!(total(&a), n(6));
}
|} candidate);
  run "a partial native array operation is the closure of the operation itself" (fun () ->
      let roots = ["ArrayClient.partial_lookups"; "ArrayClient.partial_pushes"] in
      let ocaml = generate ~roots:(roots @ ["ArrayClient.of_entries"; "ArrayClient.entries"]) "ocaml" in
      let text = source ocaml in
      check "a partial lookup is the closure reading the array, not the list of its entries"
        (contains text "(fun operand ->\n      match Graded_rational.natural_index operand with\n      | Some index -> Linear_array.get a index"
         && not (contains text "nth "));
      check "a partial push appends a copy of its array at each call"
        (contains text "(fun operand -> Linear_array.push (Linear_array.copy a) operand)");
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let naturals = Stdlib.List.map n
let same = Stdlib.List.equal Graded_rational.equal_natural
let () =
  let a = of_entries (naturals [11; 22; 33]) in
  assert (Stdlib.List.equal (Stdlib.Option.equal Graded_rational.equal_natural)
            (partial_lookups a (naturals [2; 0; 5])) [Some (n 33); Some (n 11); None]);
  let pushed = Stdlib.List.map entries (partial_pushes a (naturals [7; 8])) in
  assert (Stdlib.List.equal same pushed [naturals [11; 22; 33; 7]; naturals [11; 22; 33; 8]]);
  assert (same (entries a) (naturals [11; 22; 33]))
|} ocaml;
      let shared = source (generate ~roots:["ArrayClient.partial_kept"] "ocaml") in
      check "a partial lookup of an array kept beside it reads the persistent array"
        (contains shared "Some index -> Persistent_array.get a index" && not (contains shared "nth ")
         && not (contains shared "Persistent_array.to_list"));
      let rust = generate ~roots "rust" in
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let a = vec![n(11), n(22), n(33)];
    assert_eq!(partial_lookups(a.clone(), VecDeque::from(vec![n(2), n(0), n(5)])),
        VecDeque::from(vec![Some(n(33)), Some(n(11)), None]));
    assert_eq!(partial_pushes(a.clone(), VecDeque::from(vec![n(7), n(8)])),
        VecDeque::from(vec![vec![n(11), n(22), n(33), n(7)], vec![n(11), n(22), n(33), n(8)]]));
}
|} rust);
  run "a partial callback may supply an applied callback" (fun () ->
      let candidate = generate ~roots:["ArrayClient.related_throughout"; "ArrayClient.swapped_entries"; "ArrayClient.read_twice"; "ArrayClient.kept_lookups"; "ArrayClient.kept_entry"] "rust" in
      check "the applied callback is a closure within the outer one"
        (contains (source candidate) "move |argument: Natural| test(&m, argument)");
      check "an argument reading through a closure what an earlier one moves is evaluated first"
        (contains (source candidate) "beside_lookups(a, read)");
      check "a callback forwarded through a tuple pattern's case to the self call is received by shared reference"
        (contains (source candidate) "f: &F");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let lists = VecDeque::from(vec![VecDeque::from(vec![n(1), n(2)]), VecDeque::from(vec![n(2)])]);
    assert!(related_throughout(|a: &Natural, b: Natural| *a == b, n(2), &lists));
    assert!(!related_throughout(|a: &Natural, b: Natural| *a == b, n(1), &lists));
    assert_eq!(swapped_entries(&|k: Natural| (k.clone(), graded_rational::add_natural(k, n(1))), VecDeque::from(vec![n(1), n(5)])),
        VecDeque::from(vec![n(2), n(1), n(6), n(5)]));
    assert_eq!(read_twice(vec![n(4), n(7)], n(0), true), (Some(n(4)), Some(n(7))));
    assert_eq!(read_twice(vec![n(4), n(7)], n(0), false), (Some(n(4)), None));
    assert_eq!(kept_lookups(vec![n(4), n(7)], VecDeque::from(vec![n(1), n(2)])),
        (vec![n(4), n(7)], VecDeque::from(vec![Some(n(7)), None])));
    assert_eq!(kept_entry(vec![n(4), n(7)], n(1)), (vec![n(4), n(7)], Some(n(7))));
}
|} candidate);
  run "a constructor is a callback, bare or given some of its fields" (fun () ->
      let candidate = generate ~roots:["ArrayClient.present_doubles"; "ArrayClient.tallies"] "rust" in
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(present_doubles(VecDeque::from(vec![n(1), n(5)])), VecDeque::from(vec![Some(n(2)), Some(n(10))]));
    let made = tallies(vec![n(4), n(7)], VecDeque::from(vec![n(0), n(3)]));
    assert_eq!(made.len(), 2);
    assert!(made.iter().all(|t| t.slots == vec![n(4), n(7)]));
    assert!(made[0].counted == n(0) && made[1].counted == n(3));
}
|} candidate);
  run "an operand only lending an array beside one taking it is not bound first" (fun () ->
      let candidate = generate ~roots:["ArrayClient.self_sized"; "ArrayClient.nest_update"] "rust" in
      check "the lending operand stays in place and the taking one copies"
        (contains (source candidate) "sized_by(a.clone(), &a)");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(self_sized(vec![n(5), n(6), n(7)]), vec![n(3), n(6), n(7)]);
    let (s, old) = nest_update(Nest { inner: Duo { first: vec![n(5), n(6), n(7)], second: vec![n(8)] }, depth: n(4) });
    assert_eq!((s.inner.first, s.inner.second, s.depth, old),
        (vec![n(9), n(6), n(7)], vec![n(8)], n(4), vec![n(5), n(6), n(7)]));
}
|} candidate);
  run "a list read whole beside its walk is walked owned" (fun () ->
      let candidate = generate ~roots:["ArrayClient.tail_lengths"] "rust" in
      check "the list is owned and popped, so that its tail is a deque"
        (contains (source candidate) "pub fn tail_lengths(mut list: VecDeque<Natural>, mut n: Natural)"
         && contains (source candidate) "data::list::basic::length(&list)");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(tail_lengths(VecDeque::from(vec![n(1), n(2), n(3)]), n(0)), n(3));
    assert_eq!(tail_lengths(VecDeque::new(), n(4)), n(4));
}
|} candidate);
  run "an array a self call replaces is not lent" (fun () ->
      let candidate = generate ~roots:["ArrayClient.refreshed"] "rust" in
      check "the array is owned and assigned at each step of the loop"
        (contains (source candidate) "pub fn refreshed(mut p: Vec<Natural>, mut nat: Natural)"
         && contains (source candidate) "loop {");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(refreshed(vec![n(5)], n(0)), n(1));
    assert_eq!(refreshed(vec![n(5)], n(3)), n(2));
}
|} candidate);
  run "an array given to a callback that is lent it stays owned" (fun () ->
      let candidate = generate ~roots:["ArrayClient.extended_twice"] "rust" in
      check "the array is owned and lent to each call of the callback"
        (contains (source candidate) "a: Vec<Natural>,\n) -> (Vec<Natural>, Vec<Natural>) {\n    (f(&a), f(&a))");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(extended_twice(vec![n(5), n(6), n(7)]), (vec![n(5), n(6), n(7), n(5)], vec![n(5), n(6), n(7), n(5)]));
}
|} candidate);
  run "a fold's step does not move the array the fold borrows" (fun () ->
      let candidate = generate ~roots:["ArrayClient.extended_sizes"] "rust" in
      check "the step captures a copy of the array the fold iterates"
        (contains (source candidate) "a.iter().cloned().fold(" && contains (source candidate) "let a = a.clone();");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(extended_sizes(vec![n(5), n(6)]), n(6));
    assert_eq!(extended_sizes(vec![]), n(0));
}
|} candidate);
  run "a callback closure captures a stored callable" (fun () ->
      let candidate = generate ~roots:["ArrayClient.shifted_twice"] "rust" in
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(shifted_twice(n(2), VecDeque::from(vec![n(1), n(5)])), VecDeque::from(vec![n(5), n(9)]));
}
|} candidate);
  run "a record read through a selector beside a borrow is borrowed" (fun () ->
      let candidate = generate ~roots:["ArrayClient.tally_counted_beside"] "rust" in
      check "the record is borrowed and only the field read is copied"
        (contains (source candidate) "fn tally_counted_entry<T: Clone>(t: &Tally<T>)");
      check "the caller lends the record instead of copying it"
        (contains (source candidate) "(tally_counted_entry(&t), t)");
      check "a field read after the borrowed record is passed on stays in place"
        (contains (source candidate) "tally_entry(t, t.counted.clone())");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let t = Tally { slots: vec![n(4), n(7)], counted: n(1) };
    let (read, back) = tally_counted_beside(t.clone());
    assert_eq!(read, Some(n(7)));
    assert_eq!((back.slots, back.counted), (t.slots, t.counted));
}
|} candidate);
  run "a call borrowing a whole record is made before the record is taken apart" (fun () ->
      let candidate = generate ~roots:["ArrayClient.halves_extended"] "rust" in
      check "the borrowing call is made first"
        (contains (source candidate) "let read = first_left(&h);");
      check "nothing is copied" (candidate.clones = []);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let found = halves_extended(Halves { left: vec![n(4)], right: vec![n(7)] }, n(9));
    assert_eq!((found.left, found.right), (vec![n(4), n(9)], vec![n(7), n(4)]));
    let missing = halves_extended(Halves { left: vec![], right: vec![n(7)] }, n(9));
    assert_eq!((missing.left, missing.right), (vec![n(9)], vec![n(7), n(9)]));
}
|} candidate);
  run "a call a condition makes again in a branch is made once" (fun () ->
      let candidate = generate ~roots:["ArrayClient.tested_entries"] "rust" in
      check "the call is made once before the condition"
        (contains (source candidate) "let computed = entries(a);");
      check "no array is copied" (List.for_all (fun (clone : Native.clone) -> not clone.array) candidate.clones);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(tested_entries(vec![n(4), n(7)]), VecDeque::from(vec![n(4), n(7)]));
    assert_eq!(tested_entries(Vec::<graded_rational::Natural>::new()), VecDeque::new());
}
|} candidate);
  run "a read of an array that a binding moves is made before it" (fun () ->
      let candidate = generate ~roots:["ArrayClient.extended_beside_size"] "rust" in
      check "the read is made first" (contains (source candidate) "let read = size(&a);");
      check "nothing is copied" (candidate.clones = []);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(extended_beside_size(vec![n(4), n(7)], n(9)), (vec![n(4), n(7), n(9)], n(2)));
}
|} candidate);
  run "a call evaluated on some paths alone is made on those alone" (fun () ->
      let roots = List.map (( ^ ) "ArrayClient.") ["guarded_early"; "guarded_case"; "guarded_conj"; "guarded_record";
        "guarded_list"; "guarded_maybe"; "guarded_disj"; "guarded_nested"; "guarded_zero"] in
      let candidate = generate ~roots "rust" in
      check "no conditional call is made first" (not (contains (source candidate) "let read = big("));
      check "no conditional call is shared" (not (contains (source candidate) "let computed = big("));
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let huge = graded_rational::natural_literal("18446744073709551616");
    assert_eq!(guarded_early(vec![n(5)], huge.clone()), n(2));
    assert_eq!(guarded_early(vec![n(5)], n(0)), n(0));
    assert_eq!(guarded_case(&vec![n(5)], huge.clone()), n(7));
    assert_eq!(guarded_case(&vec![n(5)], n(0)), n(0));
    assert!(!guarded_conj(vec![n(5)], huge.clone()));
    assert!(guarded_conj(vec![n(5)], n(0)));
    let rebuilt = guarded_record(Bin { items: vec![n(5)], tag: n(3) }, huge.clone());
    assert_eq!((rebuilt.items, rebuilt.tag), (vec![n(5), n(1)], n(3)));
    let rebuilt = guarded_record(Bin { items: vec![n(5)], tag: n(3) }, n(0));
    assert_eq!((rebuilt.items, rebuilt.tag), (vec![n(5)], n(0)));
    assert_eq!(guarded_list(vec![n(5)], VecDeque::new(), huge.clone()), n(2));
    assert_eq!(guarded_list(vec![n(5)], VecDeque::from(vec![n(1)]), n(0)), n(0));
    assert_eq!(guarded_maybe(vec![n(5)], None, huge.clone()), n(2));
    assert_eq!(guarded_maybe(vec![n(5)], Some(n(1)), n(0)), n(0));
    assert_eq!(guarded_disj(&vec![n(5)], huge.clone()), n(1));
    assert_eq!(guarded_disj(&vec![n(5)], n(0)), n(1));
    assert_eq!(guarded_nested(&vec![n(5)], huge.clone()), n(7));
    assert_eq!(guarded_nested(&vec![n(5)], n(0)), n(0));
    assert_eq!(guarded_zero(&vec![n(5)], huge), n(7));
    assert_eq!(guarded_zero(&vec![n(5)], n(0)), n(0));
}
|} candidate;
      Native_client.exact_ocaml ~client:{|open Graded
let n = Graded_rational.natural_of_small
let huge = Graded_rational.natural_literal "18446744073709551616"
let same = Graded_rational.equal_natural
let of_list = Persistent_array.of_list
let () =
  assert (same (guarded_early (of_list [n 5]) huge) (n 2));
  assert (same (guarded_early (of_list [n 5]) (n 0)) (n 0));
  assert (same (guarded_case (of_list [n 5]) huge) (n 7));
  assert (same (guarded_case (of_list [n 5]) (n 0)) (n 0));
  assert (not (guarded_conj (of_list [n 5]) huge));
  assert (guarded_conj (of_list [n 5]) (n 0));
  let rebuilt = guarded_record {items = of_list [n 5]; tag = n 3} huge in
  assert (Stdlib.List.equal same (Persistent_array.to_list rebuilt.items) [n 5; n 1] && same rebuilt.tag (n 3));
  let rebuilt = guarded_record {items = of_list [n 5]; tag = n 3} (n 0) in
  assert (Stdlib.List.equal same (Persistent_array.to_list rebuilt.items) [n 5] && same rebuilt.tag (n 0));
  assert (same (guarded_list (of_list [n 5]) [] huge) (n 2));
  assert (same (guarded_list (of_list [n 5]) [n 1] (n 0)) (n 0));
  assert (same (guarded_maybe (of_list [n 5]) None huge) (n 2));
  assert (same (guarded_maybe (of_list [n 5]) (Some (n 1)) (n 0)) (n 0));
  assert (same (guarded_disj (of_list [n 5]) huge) (n 1));
  assert (same (guarded_disj (of_list [n 5]) (n 0)) (n 1));
  assert (same (guarded_nested (of_list [n 5]) huge) (n 7));
  assert (same (guarded_nested (of_list [n 5]) (n 0)) (n 0));
  assert (same (guarded_zero (of_list [n 5]) huge) (n 7));
  assert (same (guarded_zero (of_list [n 5]) (n 0)) (n 0))
|} (generate ~roots "ocaml"));
  run "a callback reads a record through a nested lookup without copying it" (fun () ->
      let generated = attempt ~roots:["ArrayClient.tally_each"] ~options:"[targets.test.options]\nforbid_clones = true\n" "rust" in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let t = Tally { slots: vec![n(4), n(7)], counted: n(2) };
    let (found, kept) = tally_each(t, VecDeque::from(vec![n(1), n(5)]));
    assert_eq!(found, VecDeque::from(vec![VecDeque::from(vec![Some(n(7))]), VecDeque::from(vec![None])]));
    assert!(kept.slots == vec![n(4), n(7)] && kept.counted == n(2));
}
|} (Option.get generated.candidate));
  run "a call whose callback reads a record is made before the record is taken apart" (fun () ->
      let generated = attempt ~roots:["ArrayClient.tally_counts"] ~options:"[targets.test.options]\nforbid_clones = true\n" "rust" in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let t = Tally { slots: vec![n(4), n(7)], counted: n(2) };
    let (counted, (slots, listed)) = tally_counts(t, VecDeque::from(vec![n(1), n(5), n(0)]));
    assert!(counted == n(2) && slots == vec![n(4), n(7)] && listed == n(3));
}
|} (Option.get generated.candidate));
  run "a callback a case's branch passes on to its own call is borrowed" (fun () ->
      let candidate = generate ~roots:["ArrayClient.accepted_throughout"] "rust" in
      check "the callback is received by reference" (contains (source candidate) "f: &F,");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let same = |i: Natural, x: &Natural| i == *x;
    assert!(accepted_throughout(&same, vec![], VecDeque::from(vec![(n(1), n(1)), (n(2), n(2))])));
    assert!(!accepted_throughout(&same, vec![], VecDeque::from(vec![(n(1), n(1)), (n(2), n(3))])));
    assert!(!accepted_throughout(&same, vec![], VecDeque::new()));
}
|} candidate);
  run "a fold borrows an array that is kept, cloning its entries" (fun () ->
      let generated = attempt ~roots:["ArrayClient.summed"] ~options:"[targets.test.options]\nforbid_clones = true\n" "rust" in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      check "the fold iterates the borrowed vector" (contains (source candidate) ".iter().cloned().fold(");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let (total, kept) = summed(vec![n(4), n(7), n(9)]);
    assert!(total == n(20) && kept == vec![n(4), n(7), n(9)]);
}
|} candidate);
  run "a callback is lent an argument used again after the call" (fun () ->
      let candidate = generate ~roots:["ArrayClient.kept_nonempty"] "rust" in
      check "the callback receives a reference" (contains (source candidate) "FnOnce(&T) -> bool");
      check "the argument is lent to the callback" (contains (source candidate) "admit(&x)");
      check "a closure only reading its argument reads it through the reference"
        (contains (source candidate) "|a: &Vec<T>| has_first(a)");
      check "nothing is copied" (candidate.clones = [] && not (contains (source candidate) ".clone()"));
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(kept_nonempty(Some(vec![n(4)])), Some(vec![n(4)]));
    assert_eq!(kept_nonempty(Some(Vec::<graded_rational::Natural>::new())), None);
    assert_eq!(kept_nonempty(None::<Vec<graded_rational::Natural>>), None);
}
|} candidate);
  run "a borrowed parameter given to a callback is lent to it" (fun () ->
      let candidate = generate ~roots:["ArrayClient.kept_accepted"] "rust" in
      check "the generic value is borrowed and lent on to the callback"
        (contains (source candidate) "fn all_accepted<T, F: Fn(&T, Natural) -> bool>(test: &F, m: &T,"
         && contains (source candidate) "None => test(m, i),");
      check "the caller lends the array" (contains (source candidate) "all_accepted(&test, &a, is)");
      check "no array is copied" (List.for_all (fun (clone : Native.clone) -> not clone.array) candidate.clones);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let within = |a: &Vec<Natural>, i: Natural| i < n(a.len() as u64);
    assert_eq!(kept_accepted(within, vec![n(4), n(7)], VecDeque::from(vec![n(0), n(1)])), Some(vec![n(4), n(7)]));
    assert_eq!(kept_accepted(within, vec![n(4)], VecDeque::from(vec![n(0), n(1)])), None);
}
|} candidate);
  run "a named callback consuming a lent argument is a closure copying it" (fun () ->
      let candidate = generate ~roots:["ArrayClient.kept_named"; "ArrayClient.kept_grown"] "rust" in
      check "a named function reading the argument reads it through the reference"
        (contains (source candidate) "kept_when(|argument: &Vec<T>| has_first(argument), m)");
      check "a named function consuming the argument is given a copy"
        (contains (source candidate) "kept_when(move |argument: &Vec<T>| first_grown(x, argument.clone()), m)");
      check "only the consumed argument's copy is reported" (match candidate.clones with
          | [] -> false
          | clones -> List.for_all (fun (clone : Native.clone) ->
              clone.array && clone.value = "argument" && contains clone.item "kept_grown") clones);
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(kept_named(Some(vec![n(4)])), Some(vec![n(4)]));
    assert_eq!(kept_named(Some(Vec::<graded_rational::Natural>::new())), None);
    assert_eq!(kept_grown(n(1), Some(Vec::<graded_rational::Natural>::new())), Some(vec![]));
    assert_eq!(kept_grown(n(1), None::<Vec<graded_rational::Natural>>), None);
}
|} candidate);
  run "a callable given where a callee lends different arguments is called through a closure" (fun () ->
      let candidate = generate ~roots:["ArrayClient.kept_twice"; "ArrayClient.kept_through"] "rust" in
      check "a callback parameter taking a reference is lent an argument passed by value"
        (contains (source candidate) "move |argument: T| admit(&argument)");
      check "a callable value is given an argument it is lent as a copy"
        (contains (source candidate) "move |argument_3: &T| argument_2(argument_3.clone())");
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    assert_eq!(kept_twice(|x: &graded_rational::Natural| *x == n(4), Some(n(4))), (Some(n(4)), Some(n(4))));
    assert_eq!(kept_twice(|x: &graded_rational::Natural| *x == n(4), Some(n(5))), (None, None));
    let kept = kept_through(|x: graded_rational::Natural| x == n(4));
    assert_eq!(kept(Some(n(4))), Some(n(4)));
    assert_eq!(kept(Some(n(5))), None);
}
|} candidate);
  run "a target forbidding copies refuses to copy an array" (fun () ->
      let generated = attempt ~options:"[targets.test.options]\nforbid_clones = true\n" "rust" in
      check "generation is refused" (not (Generation.successful generated));
      check "the refusal names the copy" (List.exists (fun (problem : Problem.t) ->
          problem.code = Problem.OwnershipClone && contains problem.message "paired") generated.problems));
  run "composed record setters expose independent array field transfers" (fun () ->
      let generated = attempt ~roots:["ArrayClient.record_entry"]
          ~options:{|[targets.test.options]
forbid_clones = true
[targets.test.symbols."ArrayClient.append_recorded"]
modules = ["storage"]
visibility = "public"
[targets.test.symbols."ArrayClient.record_entry"]
modules = ["journal"]
|} "rust" in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      check "nothing is copied" (candidate.clones = []);
      let client = {|use graded_rational::natural_of_small as n;
fn main() {
    let state = Ledger { recorded: vec![n(4)], recent: vec![n(7)], recorded_count: n(1) };
    let result = journal::record_entry(state, n(9));
    assert_eq!(result.recorded, vec![n(4), n(9)]);
    assert_eq!(result.recent, vec![n(7), n(9)]);
    assert_eq!(result.recorded_count, n(2));
    let flags = journal::record_entry(Ledger { recorded: vec![], recent: vec![false], recorded_count: n(0) }, true);
    assert_eq!((flags.recorded, flags.recent, flags.recorded_count), (vec![true], vec![false, true], n(1)));
}
|} in
      Native_client.exact_rust ~client candidate;
      let private_helper = attempt ~roots:["ArrayClient.record_entry"]
          ~options:{|[targets.test.symbols."ArrayClient.append_recorded"]
modules = ["storage"]
visibility = "public"
[targets.test.symbols."ArrayClient.with_recorded"]
modules = ["storage"]
visibility = "private"
[targets.test.symbols."ArrayClient.record_entry"]
modules = ["journal"]
|} "rust" in
      check "a private helper dependency keeps the ordinary call" (Generation.successful private_helper);
      let private_candidate = Option.get private_helper.candidate in
      check "retaining the opaque helper records the necessary copy"
        (List.exists (fun (clone : Native.clone) -> clone.array) private_candidate.clones);
      Native_client.exact_rust ~client private_candidate;
      let copied = attempt ~roots:["ArrayClient.record_both"]
          ~options:"[targets.test.options]\nforbid_clones = true\n" "rust" in
      check "retaining the input still requires a genuine array copy" (not (Generation.successful copied)
        && List.exists (fun (problem : Problem.t) -> problem.code = Problem.OwnershipClone) copied.problems));
  run "record-update templates rebase generated constant references" (fun () ->
      let generated = attempt ~roots:["ArrayClient.record_flag"]
          ~options:{|[targets.test.symbols."ArrayClient.recording_flag"]
modules = ["signals"]
visibility = "public"
[targets.test.symbols."ArrayClient.append_flag"]
modules = ["storage"]
visibility = "public"
[targets.test.symbols."ArrayClient.record_flag"]
modules = ["journal"]
|} "rust" in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      Native_client.exact_rust ~client:{|use graded_rational::natural_of_small as n;
fn main() {
    let state = Ledger { recorded: vec![true], recent: vec![false], recorded_count: n(1) };
    let result = journal::record_flag(state);
    assert_eq!((result.recorded, result.recent, result.recorded_count), (vec![true, false], vec![false, true], n(2)));
}
|} candidate);
  run "a natural operation missing from the model is named" (fun () ->
      let generated = attempt ~roots:["ArrayClient.tally_next"] ~additions:false "rust" in
      check "generation is refused" (not (Generation.successful generated));
      check "the refusal names the operation" (List.exists (fun (problem : Problem.t) ->
          problem.code = Problem.MappingNaturalOperation && contains problem.message "operation add") generated.problems));
  run "Rust array indexing needs the natural model's index conversions" (fun () ->
      let generated = attempt ~indices:false "rust" in
      check "generation is refused" (not (Generation.successful generated));
      check "the refusal names the missing role" (List.exists (fun (problem : Problem.t) ->
          problem.code = Problem.MappingNaturalOperation && contains problem.message "index") generated.problems);
      (* Lowering goes on past a refused definition, so that partial
         publication sets aside every root such a refusal reaches at once. *)
      check ("each definition refused on its own is named by the one generation: " ^ String.concat ", " (refused generated))
        (List.for_all (fun name -> List.mem name (refused generated)) ["ArrayClient.size"; "ArrayClient.entry"]));
  finish ()
