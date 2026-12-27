(* Nonuniform datatypes: recursive occurrences at other instances of the
   parameter, cut out of a uniform type of shapes by an invariant. *)

open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = [ "Data.List.Basic"; "Data.List.Container" ] end)
open Fixture

let alpha = make_type_variable "α"

let constructor name arguments = { Datatype_spec.name = Ident.of_string name; arguments }

let group ?(parameters = [ "α" ]) name constructors =
  { Datatype_spec.parameters; sorts = [ { name = Ident.of_string name; constructors } ] }

let pair ty = type_ "Prelude.Product.product" [ ty; ty ]
let _list ty = type_ "Data.List.Basic.list" [ ty ]

let at arguments = Datatype_spec.Instance { instance_of = 0; arguments }

let statement th =
  String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.concat " " (String.split_on_char '\n'
    (Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion th))))))

let same_statement name expected th = check_eq name ~show:Fun.id expected (statement th)

(* [data seq α = Nil | Cons α (seq (α × α))]. *)
let seq_spec = group "seq" [ constructor "Nil" []; constructor "Cons" [ Field alpha; at [ pair alpha ] ] ]

(* The library theories the checked documents below import, loaded once. *)
let library = lazy (
  let foundation = Foundation.create (Bootstrap.create ()) in
  foundation, Library_fixture.load_all foundation
    [ "Data.List.Basic"; "Data.List.Container"; "Function.Basic"; "Relation.Basic" ])

let document text =
  let foundation, imports = Lazy.force library in
  check_document ~imports foundation text

let header = {|theory Nonuniform where
open import Data.List.Basic
open import Data.List.Container
open import Function.Basic
open import Relation.Basic

|}

(* Random-access lists, finger trees with digits as fields and nodes as the
   layer, and queues whose recursive occurrence stores lists. *)
let declarations = {|/// Sequences of [2ⁿ] elements at depth [n].
data seq α = Nil | Cons α (seq (α × α))

/// One to four elements.
data digit α = One α | Two α α | Three α α α | Four α α α α
  deriving (map, member, every, related)

/// Two or three elements.
data node α = Node2 α α | Node3 α α α
  deriving (map, member, every, related)

/// Finger trees: nodes one level further down at each step.
data finger α = Empty | Single α | Deep (digit α) (finger (node α)) (digit α)

/// Queues of lists of elements.
data queue α = Idle | Queue (list α) (queue (list α)) (list α)

|}

let () =
  run "nonuniform declarations check in a document" (fun () ->
      check_ok "declarations and their simplification rules" (document (header ^ declarations ^ {|
/// Constructors are injective.
lemma cons_injective:
  fixes x y : α
    and s t : seq (α × α)
  shows Cons x s = Cons y t ⇔ x = y ∧ s = t
by simp

/// Constructors are distinct.
lemma deep_not_single:
  shows Deep front middle back ≠ Single x
by simp

/// Every sequence is empty or a construction.
lemma seq_cases:
  shows s = Nil ∨ (∃x t. s = Cons x t)
by (cases s) auto

/// Queues have the cases of their declaration.
lemma queue_cases:
  shows q = Idle ∨ (∃front rest back. q = Queue front rest back)
by (cases q) auto
|})));
  (* Each unsupported declaration is refused naming what it does. *)
  let refused name text expected =
    match document (header ^ text ^ "\n") with
    | Ok _ -> check (name ^ ": accepted") false
    | Error (diagnostic : Diagnostic.t) ->
        check (name ^ ": " ^ diagnostic.message) (Text.contains diagnostic.message expected) in
  run "unsupported nonuniform declarations are refused" (fun () ->
      refused "an occurrence inside another type" "data bush α = Leaf α | Bush (list (bush (list α)))"
        "the recursive occurrence Nonuniform.bush (list α) must use the declared parameters, as Nonuniform.bush α: \
         a nonuniform occurrence is supported only as a field of its own";
      refused "an occurrence varying two parameters" "data swap α β = Stop α β | Swap (swap β α)"
        "the recursive occurrence swap β α of swap varies more than one parameter";
      refused "an occurrence not mentioning the parameter" "data bad α = Stop α | Bad α (bad nat)"
        "replaces α by a type that does not mention it";
      refused "a group of types" "data even_seq α = Even α and odd_seq α = Odd (even_seq (α × α))"
        "types declared together cannot be nonuniform";
      refused "a field storing the parameter outside a container" "data weird α = Stop | Weird (α → bool) (weird (α × α))"
        "has a field of type α → bool, which must store α in a certified container");
  run "a constructor recursive at larger arguments, declared first, does not lead the inhabitance search astray" (fun () ->
      let spec = group "reversed_seq" [ constructor "Reversed_cons" [ Field alpha; at [ pair alpha ] ];
                                        constructor "Reversed_nil" [] ] in
      let group, charged = work (fun () -> Package.define_group environment spec) in
      check "the base case is found, without a premise" (Syntax.is_exists (conclusion (List.hd group.inhabited)));
      check "the declaration's work stays bounded" (charged < 20_000_000));
  run "a sequence of pairs of pairs" (fun () ->
      let seq = List.hd (Package.define_types environment seq_spec) in
      same_statement "cases" "∀d. d = Nil ∨ (∃x1 x2. d = Cons x1 x2)" seq.cases;
      (match seq.injective with
       | [ injective ] -> same_statement "injective" "∀x1 x2 x'1 x'2. Cons x1 x2 = Cons x'1 x'2 ⇔ x1 = x'1 ∧ x2 = x'2" injective
       | _ -> check "one injectivity" false);
      check "its theorems are closed and constructive"
        (List.for_all closed_constructive (seq.cases :: seq.recursion :: seq.induct :: seq.injective)));
  finish ()
