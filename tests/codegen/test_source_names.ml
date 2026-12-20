(** Generated code keeps the names the source clauses give their binders. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Names" ({|theory Names where
open import Data.Boolean.Basic
open import Data.Maybe.Basic
|} ^ Presentations.imports ^ {|import Language.Extraction.Recursion
/// Binary trees whose nodes carry a label.
data tree α = Leaf | Node (tree α) α (tree α)
/// The mirror image of a tree.
fun mirror : tree α → tree α where
  mirror Leaf = Leaf |
  mirror (Node left label right) = Node (mirror right) label (mirror left)
/// The label at the root, if the tree has one.
fun root : tree α → maybe α where
  root Leaf = Nothing |
  root (Node _ label _) = Just label
/// Apply a function to the label at the root.
fun map_root : (α → α) → tree α → tree α where
  map_root change Leaf = Leaf |
  map_root change (Node left label right) = Node left (change label) right
/// The left tree's root label, or else the right one's.
fun first_label : tree α → tree α → maybe α where
  first_label (Node left label right) other = Just label |
  first_label Leaf (Node left label right) = Just label |
  first_label Leaf Leaf = Nothing
/// The clauses name the second tree differently.
fun pick : tree α → tree α → tree α where
  pick Leaf other = other |
  pick (Node left label right) fallback = fallback
/// The left subtree, or a default for a leaf: a case analysis whose handler
/// names the fields it binds.
def left_or : tree α → tree α → tree α where
  left_or tree fallback = case tree of Leaf ⇒ fallback | Node smaller label larger ⇒ Node smaller label fallback
/// Require a condition of the label at the root: a section, whose
/// variable is named as a hand-written binder would be.
def require : bool → tree bool → tree bool where
  require condition tree = map_root (· && condition) tree
/// A traffic light.
data light = Red | Amber | Green
/// Whether traffic may proceed.
fun go : light → bool where
  go Red = False |
  go Amber = False |
  go Green = True
|})
let theory = loaded.theory
let roots = ["mirror"; "root"; "map_root"; "first_label"; "pick"; "left_or"; "require"; "go"]
let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let plan = Plan.build ~mappings:(Presentations.mappings ~backend theory [Presentations.boolean; Presentations.option])
      ~registry:Backend.defaults ~profile ~contexts:(theory :: List.map snd loaded.dependencies) theory (List.map (fun name -> "Names." ^ name) roots) in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let target = chosen (Profile.parse (Source.make ~uri:"memory:///names.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["Names"]
roots = ["Names.mirror"]
[targets.test]
profile = %S
[targets.test.symbols."Names.mirror"]
modules = [%S]
|} profile (if backend = "rust" then "tree" else "Tree")))) |> fun configuration -> List.hd configuration.targets in
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  let candidate = Option.get generated.candidate in
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents
(* Each expected line, trimmed, begins one line of the generated source:
   these lines carry the names, whatever the surrounding layout. *)
let lines source = List.map String.trim (String.split_on_char '\n' source)
let expect source expected = List.for_all (fun prefix ->
    List.exists (String.starts_with ~prefix) (lines source)) expected
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let () =
  run "Rust keeps the source binder names" (fun () ->
      let source = generate "rust" in
      check "pattern variables name the fields they bind" (expect source [
          "Tree::Node(left, label, right) => Tree::Node(";
          "Tree::Node(_, label, _) => Some(label)"]);
      check "an unnamed parameter takes its type's name" (expect source [
          "pub fn root<T>(tree: Tree<T>) -> Option<T> {";
          "pub fn go(light: Light) -> bool {"]);
      check "a value keeps a name that a module also spells" (expect source [
          "pub fn mirror<T>(tree: super::Tree<T>) -> super::Tree<T> {"]);
      check "a parameter the clauses name keeps that name" (expect source [
          "pub fn map_root<T, F: FnOnce(T) -> T>(change: F, tree: Tree<T>) -> Tree<T> {";
          "pub fn first_label<T>(tree: Tree<T>, other: Tree<T>) -> Option<T> {"]);
      check "clauses that disagree leave the type's name, freshened against a clash"
        (expect source ["pub fn pick<T>(tree: Tree<T>, tree_1: Tree<T>) -> Tree<T> {"]);
      check "a case expression's later arm names the fields it binds"
        (expect source ["Tree::Node(smaller, label, _) => Tree::Node("]);
      check "sibling branches may bind the same name" (not (contains source "label_1"));
      check "a section's variable is named as a hand-written lambda's"
        (expect source ["map_root(move |x: bool| x && condition, tree)"]));
  run "OCaml keeps the source binder names" (fun () ->
      let source = generate "ocaml" in
      check "pattern variables name the fields they bind" (expect source [
          "| Node (left, label, right) -> Node (mirror right, label, mirror left)";
          "| Node (left, label, right) -> Node (left, change label, right)";
          "| Node (_, label, _) -> Some label"]);
      check "fields that need no sequencing are not captured" (not (contains source "captured"));
      check "an unnamed parameter takes its type's name" (expect source [
          "let rec mirror tree ="; "let root tree ="; "let go light ="]);
      check "a parameter the clauses name keeps that name" (expect source [
          "let map_root change tree ="; "let first_label tree other ="]);
      check "clauses that disagree leave the type's name, freshened against a clash"
        (expect source ["let pick tree tree_1 ="]);
      check "a case expression's later arm names the fields it binds"
        (expect source ["| Node (smaller, label, _) -> Node (smaller, label, fallback)"]);
      check "sibling branches may bind the same name" (not (contains source "label_1"));
      check "a section's variable is named as a hand-written lambda's"
        (expect source ["let require condition tree = map_root (fun x -> x && condition) tree"]));
  finish ()
