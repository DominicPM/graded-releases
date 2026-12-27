(** Array presentations are checked by their laws' meaning. *)
open Graded
open Check
module P = Native_array_package
(* Arrays wrapping a list, with the library's laws for indexing and length,
   and two laws that no array operation of these meets: a fold that stops at
   once and a length counting from one. *)
let header = {|theory ArrayMappingExample where
open import Arithmetic.Natural.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
import Language.Extraction.Array as Laws
import Language.Extraction.Mappings.Maybe
/// Finite sequences, viewed as the list they wrap.
data arr α = Arr (list α)
/// A fold that stops at the first entry, keeping its initial value.
def stopped_fold_law : (list α → σ) → ((β → α → β) → β → σ → β) → prop where
  stopped_fold_law wrap accumulate =
    (∃g. (∀f e. g f e [] = e) ∧ (∀f e h t. g f e (h # t) = e) ∧ (∀f e xs. accumulate f e (wrap xs) = g f e xs))
/// A length law counting from one.
def shifted_length_law : (list α → σ) → (σ → ℕ) → prop where
  shifted_length_law wrap size =
    (∃g. g [] = Suc Zero ∧ (∀h t. g (h # t) = Suc (g t)) ∧ (∀xs. size (wrap xs) = g xs))
/// The entry at an index.
def get : arr α → ℕ → maybe α where get a i = (case a of Arr xs ⇒ nth xs i)
/// The number of entries.
def size : arr α → ℕ where size a = (case a of Arr xs ⇒ length xs)
/// The initial value, whatever the entries.
def unchanged : (β → α → β) → β → arr α → β where unchanged f e a = e
/// One more than the number of entries.
def shifted_size : arr α → ℕ where shifted_size a = Suc (size a)
lemma array_index: shows Laws.index_law Arr get
  by (simp only: Laws.index_law.def; witness nth; auto simp: get.def)
lemma array_length: shows Laws.length_law Arr size
  by (simp only: Laws.length_law.def; witness length; auto simp: size.def)
lemma array_unchanged: shows stopped_fold_law Arr unchanged
  by (simp only: stopped_fold_law.def; witness (λf e xs. e); auto simp: unchanged.def)
lemma array_shifted_length: shows shifted_length_law Arr shifted_size
  by (simp only: shifted_length_law.def; witness (λxs. Suc (length xs)); auto simp: shifted_size.def size.def)
|}
let foundation = Foundation.create (Bootstrap.create ())
let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation)
let load text =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "ArrayMappingExample" -> Ok (Source.make ~uri:"memory:///ArrayMappingExample.grd" ~version:0 text)
    | _ -> Graded_editor.Workspace.read workspace name in
  let result = Theory_loader.load !loader ~read (Theory_name.of_string "ArrayMappingExample") in
  (match result with Ok (current, _) -> loader := current | Error _ -> ());
  result
let loaded_entry = function Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let entries theory = List.filter_map P.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let refused expected text = match load text with
  | Ok _ -> false
  | Error diagnostic ->
      let message = Diagnostic.to_string diagnostic in
      let rec includes at = at + String.length expected <= String.length message &&
        (String.sub message at (String.length expected) = expected || includes (at + 1)) in
      includes 0 || (Printf.printf "refused without %S: %s\n" expected message; false)
let name term = fst (Syntax.destruct_constant term)
let () =
  run "the library presentation binds every law for Rust" (fun () ->
      let checked = loaded_entry (load "theory ArrayMappingExample where\nimport Language.Extraction.Mappings.Array\n") in
      match entries checked.theory with
      | [entry] ->
          check "it is the library's array presentation"
            (Ident.to_string entry.name = "Language.Extraction.Mappings.Array.array");
          check "every role is bound" (List.map (fun (law : P.law) -> P.role_keyword law.role) entry.laws
              = List.map P.role_keyword Native_array_spec.roles);
          check "the laws are the library's own" (List.for_all (fun (law : P.law) ->
              String.starts_with ~prefix:"Language.Extraction.Array.array_" (Ident.to_string law.fact)) entry.laws);
          check "the array wraps the library list" (name entry.wrap = "Data.Array.Basic.Array"
              && name entry.nil = "Data.List.Basic.Nil" && name entry.cons = "Data.List.Basic.Cons");
          check "each law binds the library's operation" (List.map (fun (law : P.law) -> name (P.operation law)) entry.laws
              = List.map (( ^ ) "Data.Array.Basic.") ["get"; "length"; "set"; "push"; "make"; "fold"]);
          check "the index result is presented through the option"
            (Option.map name entry.none = Some "Data.Maybe.Basic.Nothing"
             && Option.map name entry.some = Some "Data.Maybe.Basic.Just");
          check "documentation is retained" (Option.is_some
              (Theory.documentation checked.theory {Documentation.kind = Mapping; name = entry.name}));
          check "the operations are found at an instance of the source type"
            ((match P.at entry entry.source_type with Some (_, operations) -> List.length operations = 6 | None -> false)
             && P.at entry Syntax.nat_type = None);
          check "Rust and OCaml are the targets"
            (List.map (fun (target : P.target) -> target.backend) entry.targets = ["rust"; "ocaml"]);
          check "the package revalidates in its signature"
            (try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false)
      | _ -> failwith "the library declares one array presentation");
  run "a presentation binds only the laws it lists" (fun () ->
      let checked = loaded_entry (load (header ^ "native_mapping array : arr α where\n  array Arr\n"
          ^ "  length array_length\n  target rust array\n")) in
      check "a single length law needs no option presentation" (match entries checked.theory with
        | [entry] -> List.length entry.laws = 1 && entry.none = None && entry.some = None
        | _ -> false));
  run "the laws are checked by their meaning" (fun () ->
      let mapping clauses = header ^ "native_mapping wrong : " ^ clauses in
      check "the constructor is the source datatype's"
        (refused "one constructor of the source datatype"
           (mapping "arr α where\n  array Cons\n  target rust array\n"));
      check "a law with another definition is refused"
        (refused "constructor-anchored definition"
           (mapping "arr α where\n  array Arr\n  length array_shifted_length\n  target rust array\n"));
      check "a fold law that is not the left fold is refused"
        (refused "constructor-anchored definition"
           (mapping "arr α where\n  array Arr\n  fold array_unchanged\n  target rust array\n"));
      check "a fold law needs a fold's type"
        (refused "different type" (mapping "arr α where\n  array Arr\n  fold array_length\n  target rust array\n"));
      check "a law stands in its own role"
        (refused "different type" (mapping "arr α where\n  array Arr\n  index array_length\n  target rust array\n"));
      check "roles are written in order"
        (refused "target" (mapping "arr α where\n  array Arr\n  length array_length\n  index array_index\n  target rust array\n"));
      check "a target restates the presentation"
        (refused "array" (mapping "arr α where\n  array Arr\n  target rust list\n")));
  finish ()
