(** Arbitrary-precision natural presentations are checked by their laws' meaning. *)
open Graded
open Check
module P = Native_natural_package
let header = {|theory NaturalMappingExample where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
open import Arithmetic.Natural.Division
open import Data.Boolean.Basic
open import Language.Extraction.Arithmetic
def backwards_law : (ℕ → ℕ → ℕ) → prop where
  backwards_law addition =
    ((∀n. addition n Zero = n) ∧ (∀m n. addition m (Suc n) = Suc (addition m n)))
lemma natural_backwards:
  shows backwards_law (+)
by (simp add: backwards_law.def)
def curried_division_law : (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ × ℕ) → prop where
  curried_division_law addition multiplication divide =
    (∀n d. uncurry (euclidean_division addition multiplication n d) (divide n d))
lemma natural_curried_division:
  shows curried_division_law (+) (⋅) divmod
proof -
  have bounded: ∃k. k + Suc (n mod d) = d if d ≠ Zero for n d : ℕ
    using remainder_less[OF that]
    by (simp add: less_iff_suc_le le_iff_add)
  show ?thesis
    using bounded
    by (auto simp: curried_division_law.def euclidean_division.def divmod_pair reconstruction)
qed
|}
let boolean = {|native_mapping boolean : bool where
  boolean False True
  reflection lift
  target rust boolean
|}
let tuple = {|native_mapping tuple : α × β where
  tuple pair
  target rust tuple
|}
let natural = {|/// Naturals are each target's arbitrary-precision naturals.
native_mapping natural : ℕ where
  arbitrary_precision
  addition natural_addition
  subtraction natural_subtraction
  multiplication natural_multiplication
  equality natural_equality
  comparison natural_comparison
  division natural_division
  numeral natural_numeral
  target rust arbitrary_precision
  target ocaml arbitrary_precision
|}
let foundation = Foundation.create (Bootstrap.create ())
let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation)
let load text =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "NaturalMappingExample" -> Ok (Source.make ~uri:"memory:///NaturalMappingExample.grd" ~version:0 text)
    | _ -> Graded_editor.Workspace.read workspace name in
  let result = Theory_loader.load !loader ~read (Theory_name.of_string "NaturalMappingExample") in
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
      (* A refusal for another reason is reported, so a failure is diagnosable. *)
      includes 0 || (Printf.printf "refused without %S: %s\n" expected message; false)
let name term = fst (Syntax.destruct_constant term)
let () =
  run "the natural presentation registers its checked laws" (fun () ->
      let checked = loaded_entry (load (header ^ boolean ^ tuple ^ natural)) in
      let entry = match entries checked.theory with
        | [entry] -> entry | _ -> failwith "one natural package is declared" in
      check "canonical package name" (Ident.to_string entry.name = "NaturalMappingExample.natural");
      check "every role is bound in order" (List.map (fun (law : P.law) -> P.role_keyword law.role) entry.laws
          = ["addition"; "subtraction"; "multiplication"; "equality"; "comparison"; "division"; "numeral"]);
      check "each law keeps its fact" (match P.find entry Division with
        | Some law -> Ident.to_string law.fact = "Language.Extraction.Arithmetic.natural_division"
                      && List.length law.auxiliary = 1
        | None -> false);
      check "the truth value comes from the Boolean presentation"
        (Option.map name entry.truth = Some "Data.Boolean.Basic.True");
      check "the pair is the tuple constructor at the naturals" (match entry.pair with
        | Some pair ->
            let first, rest = Syntax.destruct_function_type (Kernel.type_of pair) in
            let second, product = Syntax.destruct_function_type rest in
            name pair = "Prelude.Product.pair" && List.for_all (Kernel.type_equal Syntax.nat_type)
              (first :: second :: snd (Syntax.destruct_type product))
        | None -> false);
      check "targets are kept in order" (List.map (fun (target : P.target) -> target.backend) entry.targets
          = ["rust"; "ocaml"] && Option.is_some (P.target entry ~backend:"ocaml"));
      check "documentation is retained" (Option.is_some
          (Theory.documentation checked.theory {Documentation.kind = Mapping; name = entry.name}));
      check "the package revalidates in its signature"
        (try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false));
  run "a presentation binds only the laws it lists" (fun () ->
      let checked = loaded_entry (load (header ^ "native_mapping natural : ℕ where\n  arbitrary_precision\n"
          ^ "  addition natural_addition\n  target rust arbitrary_precision\n")) in
      check "a single addition law needs no other presentation" (match entries checked.theory with
        | [entry] -> List.length entry.laws = 1 && entry.truth = None && entry.pair = None
        | _ -> false));
  run "the laws are checked by their meaning" (fun () ->
      let mapping clauses = header ^ boolean ^ tuple ^ "native_mapping wrong : " ^ clauses in
      check "the source type is the naturals"
        (refused "over the natural numbers" (mapping "bool where\n  arbitrary_precision\n  target rust arbitrary_precision\n"));
      check "a law with another definition is refused"
        (refused "constructor-anchored definition"
           (mapping "ℕ where\n  arbitrary_precision\n  addition natural_backwards\n  target rust arbitrary_precision\n"));
      check "a law stands in its own role"
        (refused "addition law" (mapping "ℕ where\n  arbitrary_precision\n  addition natural_multiplication\n  target rust arbitrary_precision\n"));
      check "the curried division law is refused"
        (refused "not an implication" (mapping ("ℕ where\n  arbitrary_precision\n  addition natural_addition\n"
            ^ "  multiplication natural_multiplication\n  division natural_curried_division\n  target rust arbitrary_precision\n")));
      check "numerals are stated over the bound addition"
        (refused "bound addition" (mapping "ℕ where\n  arbitrary_precision\n  numeral natural_numeral\n  target rust arbitrary_precision\n"));
      check "roles are written in order"
        (refused "target" (mapping "ℕ where\n  arbitrary_precision\n  multiplication natural_multiplication\n  addition natural_addition\n  target rust arbitrary_precision\n"));
      check "a target restates the presentation"
        (refused "arbitrary_precision" (mapping "ℕ where\n  arbitrary_precision\n  addition natural_addition\n  target rust unsigned 64\n"));
      check "targets name distinct backends"
        (refused "distinct" (mapping "ℕ where\n  arbitrary_precision\n  addition natural_addition\n  target rust arbitrary_precision\n  target rust arbitrary_precision\n"));
      check "a presentation needs a target"
        (refused "at least one target" (mapping "ℕ where\n  arbitrary_precision\n  addition natural_addition\n"));
      check "a presentation has no class context"
        (refused "no class context" (mapping "Foundations.DecidableEquality.eq α ⇒ ℕ where\n  arbitrary_precision\n  target rust arbitrary_precision\n")));
  run "result presentations are found in scope" (fun () ->
      let mapping prefix clauses = header ^ prefix ^ "native_mapping wrong : ℕ where\n  arbitrary_precision\n" ^ clauses
          ^ "  target rust arbitrary_precision\n" in
      check "equality needs the Boolean presentation"
        (refused "no boolean presentation" (mapping tuple "  equality natural_equality\n"));
      check "division needs the tuple presentation"
        (refused "no tuple presentation" (mapping boolean
            "  addition natural_addition\n  multiplication natural_multiplication\n  division natural_division\n"));
      check "an ambiguous Boolean presentation is refused"
        (refused "several boolean presentations" (mapping (boolean ^ "native_mapping again : bool where\n"
            ^ "  boolean False True\n  reflection lift\n  target ocaml boolean\n") "  equality natural_equality\n")));
  finish ()
