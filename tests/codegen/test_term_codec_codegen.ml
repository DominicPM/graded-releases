(** Term codecs in generated OCaml: an export with the [term_codec] option
    ends with a functor over [Term_view.S] that reads native values from a
    host's terms and writes them back, and calls each root on terms.

    A small source theory with a parametric tree, lists, an optional value, a
    product, a record, the booleans and the naturals is exported with codecs
    and compiled against a client whose terms are a toy datatype. The client
    calls a root on a forest and a function, both given as terms, and prints
    the term the root's result is written as; it reads and writes a tree
    through an exposed combinator, and has an ill-formed term refused. A
    function given as another root applied to a list is read whole, the list
    once, and any other function point by point; a forest given as a root
    applied to a label is computed natively rather than read as constructors;
    the client prints which. A profile refuses a carrier with only one of its
    numeral conversions. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts, inputs =
  let loader, entry = Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "TermCodec" {|theory TermCodec where
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

/// A binary tree with a label at each branch.
data tree α = Leaf | Branch (tree α) α (tree α)

/// Two shades, named as the generated codec's own fields are, so that its
/// codec takes another name.
data field_shade = Pale | Deep

/// What a forest weighs, the root label of its first tree, if any, each
/// tree mirrored, with whether it is a leaf, and a shade.
structure summary =
  total : ℕ,
  first : maybe ℕ,
  mirrored : list (tree ℕ × bool),
  shade : field_shade

/// The tree reflected left to right.
fun mirror : tree α → tree α where
  mirror Leaf = Leaf
| mirror (Branch left label right) = Branch (mirror right) label (mirror left)

/// Whether a tree is a leaf.
fun leaf : tree α → bool where
  leaf Leaf = True
| leaf (Branch left label right) = False

/// The sum of a tree's labels under a function.
fun weight : (ℕ → ℕ) → tree ℕ → ℕ where
  weight f Leaf = 0
| weight f (Branch left label right) = weight f left + f label + weight f right

/// The sum of a forest's weights.
fun total_weight : (ℕ → ℕ) → list (tree ℕ) → ℕ where
  total_weight f Nil = 0
| total_weight f (Cons tree rest) = weight f tree + total_weight f rest

/// The root label of a forest's first tree, if it has one.
fun first_root : list (tree ℕ) → maybe ℕ where
  first_root Nil = Nothing
| first_root (Cons Leaf rest) = Nothing
| first_root (Cons (Branch left label right) rest) = Just label

/// Each tree of a forest mirrored, with whether it is a leaf.
fun mirror_all : list (tree ℕ) → list (tree ℕ × bool) where
  mirror_all Nil = Nil
| mirror_all (Cons tree rest) = Cons (mirror tree, leaf tree) (mirror_all rest)

/// The value at a position of a list, zero past its end.
def lookup : list ℕ → ℕ → ℕ where
  lookup values position = (case nth values position of Nothing ⇒ 0 | Just value ⇒ value)

/// The forest of one tree, a branch of two leaves with the given label.
def plant : ℕ → list (tree ℕ) where
  plant label = Cons (Branch Leaf label Leaf) Nil

/// The summary of a forest under a function.
def summarise : (ℕ → ℕ) → list (tree ℕ) → summary where
  summarise f forest = mk_summary (total_weight f forest) (first_root forest) (mirror_all forest) Pale
|} in
  entry.theory,
  List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader),
  Source_inventory.of_loader loader

let profile = {|version = 1
theories = ["TermCodec"]
roots = ["TermCodec.summarise", "TermCodec.lookup", "TermCodec.plant"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.test]
profile = "ocaml-5.5-v1"
[targets.test.options]
term_codec = true
[targets.test.natural]
type = ["Graded_rational", "natural"]
literal = ["Graded_rational", "natural_literal"]
decimal = ["Graded_rational", "natural_decimal"]
successor = ["Graded_rational", "successor_natural"]
predecessor = ["Graded_rational", "predecessor_natural"]
add = ["Graded_rational", "add_natural"]
subtract = ["Graded_rational", "subtract_natural"]
multiply = ["Graded_rational", "multiply_natural"]
equal = ["Graded_rational", "equal_natural"]
compare = ["Graded_rational", "less_equal_natural"]
divrem = ["Graded_rational", "divide_remainder_natural"]
contract = "Exact unbounded naturals"
[targets.test.symbols."TermCodec.summarise"]
name = "summarise"
modules = []
[targets.test.symbols."TermCodec.lookup"]
name = "lookup"
modules = []
[targets.test.symbols."TermCodec.plant"]
name = "plant"
modules = []
|}

let parse text = Profile.parse (Source.make ~uri:"memory:///term-codec.toml" ~version:0 text)

let generate ?(profile = profile) () =
  let config = chosen (parse profile) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"ocaml" theory (List.hd config.targets)) in
  let plan = Plan.build ~inputs ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
      ["TermCodec.summarise"; "TermCodec.lookup"; "TermCodec.plant"] in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

(* Terms are constants at their types, applications, numerals and native
   functions; evaluation applies a function and leaves every other
   application as it is. *)
let client = {|
type ty = Type of string * ty list
type term = Constant of string * ty | Apply of term * term | Numeral of string | Function of (term -> term)

module View = struct
  type nonrec ty = ty
  type nonrec term = term
  let type_constructor name arguments = Type (name, arguments)
  let function_type domain range = Type ("→", [domain; range])
  let constant name ty = Constant (name, ty)
  let apply f x = Apply (f, x)
  let numeral _ decimal = Numeral decimal
  let rec evaluate = function
    | Apply (f, x) -> (match evaluate f with Function g -> evaluate (g x) | f -> Apply (f, x))
    | term -> term
  let head term =
    let rec spine arguments = function
      | Apply (f, x) -> spine (x :: arguments) f
      | Constant (name, _) -> Some (name, arguments)
      | Numeral _ | Function _ -> None in
    spine [] term
  let decimal = function Numeral decimal -> Some decimal | _ -> None
  let notes = ref []
  let note text = notes := text :: !notes
end

module Codec = Graded.Term_codec (View)

let short name = List.hd (List.rev (String.split_on_char '.' name))
let rec text = function
  | Constant (name, _) -> short name
  | Apply (f, x) -> "(" ^ text f ^ " " ^ text x ^ ")"
  | Numeral decimal -> decimal
  | Function _ -> "<function>"
let rec type_text (Type (name, arguments)) = match arguments with
  | [] -> short name
  | _ -> "(" ^ String.concat " " (short name :: List.map type_text arguments) ^ ")"

let natural = Type ("nat", [])
let tree = Type ("TermCodec.tree", [natural])
let leaf = Constant ("TermCodec.Leaf", tree)
let branch left label right =
  List.fold_left (fun f x -> Apply (f, x))
    (Constant ("TermCodec.Branch", Type ("→", [tree; Type ("→", [natural; Type ("→", [tree; tree])])])))
    [left; Numeral label; right]
let forest = List.fold_right (fun tree rest ->
    Apply (Apply (Constant ("Data.List.Basic.Cons", Type ("ℕ", [])), tree), rest))
    [branch leaf "3" (branch leaf "4" leaf); leaf]
    (Constant ("Data.List.Basic.Nil", Type ("ℕ", [])))
let double = Function (function
    | Numeral decimal -> Numeral (string_of_int (2 * int_of_string decimal))
    | _ -> failwith "not a numeral")

let notes () = List.iter print_endline (List.rev !View.notes); View.notes := []

let () =
  let root = List.find (fun (root : term Term_view.root) -> root.name = "TermCodec.summarise") Codec.roots in
  print_endline root.name;
  print_endline (string_of_int (String.length root.digest));
  let result = root.run [double; forest] in
  print_endline (text result);
  notes ();
  let values = List.fold_right (fun value rest ->
      Apply (Apply (Constant ("Data.List.Basic.Cons", Type ("ℕ", [])), Numeral value), rest))
      ["0"; "1"; "2"; "10"; "20"] (Constant ("Data.List.Basic.Nil", Type ("ℕ", []))) in
  let table = Apply (Constant ("TermCodec.lookup", Type ("→", [Type ("list", [natural]); Type ("→", [natural; natural])])), values) in
  (match root.run [table; forest] with
   | Apply (Apply (Apply (Apply (_, total), _), _), _) -> print_endline (text total)
   | _ -> print_endline "no record");
  notes ();
  let planted = Apply (Constant ("TermCodec.plant", Type ("→", [natural; Type ("list", [tree])])), Numeral "5") in
  (match root.run [double; planted] with
   | Apply (Apply (Apply (Apply (_, total), _), _), _) -> print_endline (text total)
   | _ -> print_endline "no record");
  notes ();
  (match result with
   | Apply (Apply (Apply (Apply (Constant (_, ty), _), _), _), _) -> print_endline (type_text ty)
   | _ -> print_endline "no record");
  let codec = Codec.tree Codec.natural in
  print_endline (text (codec.write (codec.read (branch leaf "5" leaf))));
  (try ignore (codec.read (Numeral "1")); print_endline "read" with Term_view.Refused reason -> print_endline reason);
  (try ignore (root.run [forest]); print_endline "ran" with Term_view.Refused reason -> print_endline reason)
|}

(* The forest weighs 2 · 3 + 2 · 4 under doubling, and the planted one
   2 · 5; the result record's constant is at the type from its fields' types
   to the record's. *)
let expected = String.concat "\n" [
    "TermCodec.summarise";
    "64";
    "((((mk_summary 14) (Just 3)) ((Cons ((pair (((Branch (((Branch Leaf) 4) Leaf)) 3) Leaf)) False)) \
     ((Cons ((pair Leaf) True)) Nil))) Pale)";
    "a function argument is read point by point";
    "30";
    "a function argument is read whole, as TermCodec.lookup applied to its arguments";
    "10";
    "an argument is computed natively, as TermCodec.plant applied to its arguments";
    "a function argument is read point by point";
    "(→ nat (→ (maybe nat) (→ (list (product (tree nat) bool)) (→ field_shade summary))))";
    "(((Branch Leaf) 5) Leaf)";
    "term codec: TermCodec.tree(α): a term that is no constructor application";
    "term codec: TermCodec.summarise takes 2 arguments";
    ""]

let contains text part =
  let rec find index = index + String.length part <= String.length text
    && (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0

let () =
  run "a root runs on terms through generated term codecs" (fun () ->
      let candidate = generate () in
      let interface = List.find (fun (artifact : Native.artifact) -> artifact.role = Interface) candidate.artifacts in
      check "the interface exposes the public datatypes' codecs"
        (List.for_all (contains interface.contents)
           ["val tree : 'a codec -> 'a tree codec"; "val summary : unit -> summary codec"; "val natural :";
            "val of_field_shade : unit -> field_shade codec"]);
      Native_client.exact_ocaml ~support:[Native_client.runtime_module "term_view"] ~client
        ~observe:(fun output -> check_eq "the client's output" ~show:Fun.id expected output) candidate);
  run "a carrier gives both numeral conversions or neither" (fun () ->
      let parsed = parse (profile ^ {|[targets.test.types."TermCodec.summary"]
path = ["Summary", "t"]
decimal = ["Summary", "decimal"]
contract = "A summary"
|}) in
      check "a decimal without its inverse is refused" (match parsed with
        | Error problems -> List.exists (fun problem -> contains (Problem.text problem) "decimal and of_decimal") problems
        | Ok _ -> false));
  run "an export without term codecs can record the equations it was generated for beside it" (fun () ->
      let option text = String.concat text (
          let part = "term_codec = true\n" in
          let rec find at = if String.sub profile at (String.length part) = part then at else find (at + 1) in
          let at = find 0 in
          [String.sub profile 0 at; String.sub profile (at + String.length part) (String.length profile - at - String.length part)]) in
      let candidate = generate ~profile:(option "equation_table = true\n") () in
      (match List.find_opt (fun (artifact : Native.artifact) -> artifact.path = "graded.equations") candidate.artifacts with
       | None -> check "the table is published under the unit's name" false
       | Some table ->
           let root = Kernel.make_constant (Theory.signature theory) ("TermCodec.lookup", []) in
           List.iter (fun (name, digest) ->
               check ("the table records " ^ name) (contains table.contents (digest ^ " " ^ name ^ "\n")))
             (Native_search.equation_digests (Theory.constant_equations theory) root));
      check "beside term codecs, which hold the same table, it is refused"
        (let config = chosen (parse (option "term_codec = true\nequation_table = true\n")) in
         match Ocaml_backend.settings (List.hd config.targets).options with
         | Error problems -> List.exists (fun problem -> contains (Problem.text problem) "exclude each other") problems
         | Ok _ -> false));
  finish ()
