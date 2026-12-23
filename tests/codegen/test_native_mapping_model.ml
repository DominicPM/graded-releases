(** Fresh same-spelling predicates cannot certify arithmetic or source views. *)
open Graded
open Check
open Kernel
open Syntax
let forged = {|theory Language.Extraction.BitVector where
import ActualModel
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Boolean.Basic

def unsigned_representation : ℕ → (α → ℕ) → (ℕ → α) → prop where
  unsigned_representation width encode decode = ⊤
def natural_representation : (ℕ → ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → (α → ℕ) → (ℕ → α) → prop where
  natural_representation addition powers remainder width encode decode = ⊤
def arithmetic_model : (ℕ → ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ → ℕ) → prop where
  arithmetic_model addition powers remainder = ⊤
def bogus_encode : bool → ℕ where bogus_encode value = Zero
def bogus_decode : ℕ → bool where bogus_decode value = False
lemma bogus:
  shows unsigned_representation 32 bogus_encode bogus_decode
by (simp add: unsigned_representation.def)
lemma bogus_view:
  shows natural_representation Prelude.Addition.plus_nat.add ActualModel.powers_of_two (mod)
    32 bogus_encode bogus_decode
by (simp add: natural_representation.def)
lemma bogus_model:
  shows arithmetic_model Prelude.Addition.plus_nat.add (λn. Zero) (λn d. Zero)
by (simp add: arithmetic_model.def)
|}
let theory =
  let model = In_channel.with_open_bin "../src/mathematics/Language/Extraction/BitVector.grd" In_channel.input_all in
  let old = "theory Language.Extraction.BitVector where" in
  let at =
    let rec find at = if String.sub model at (String.length old) = old then at else find (at+1) in find 0 in
  let model = String.sub model 0 at ^ "theory ActualModel where" ^
    String.sub model (at + String.length old) (String.length model - at - String.length old) in
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "ActualModel" -> Ok (Source.make ~uri:"memory:///ActualModel.grd" ~version:0 model)
    | "Language.Extraction.BitVector" -> Ok (Source.make ~uri:"memory:///BitVector.grd" ~version:0 forged)
    | _ -> Graded_editor.Workspace.read workspace name in
  match Theory_loader.load (Theory_loader.create (Foundation.create (Bootstrap.create ()))) ~read
      (Theory_name.of_string "Language.Extraction.BitVector") with
  | Ok (_, entry) -> entry.theory | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let fact name = Theory.fact theory (Ident.of_string ("Language.Extraction.BitVector." ^ name))
let attempt name =
  let certificate = fact name in
  let arguments = snd (strip_applications (conclusion (List.hd certificate.theorems))) in
  let encode,decode = match List.rev arguments with decode::encode::_ -> encode,decode | _ -> assert false in
  let source_type,_ = destruct_function_type (type_of encode) in
  Native_mapping_check.unsigned theory ~name:(Ident.of_string "Forged.package") ~source_type ~width:32 ~encode ~decode
    ~model:(Ident.of_string "ActualModel.natural_arithmetic_model") ~certificate:certificate.name
    ~requests:[{Native_mapping_registry.backend="example";containers=[32];origin=None}] ~origin:None
let () =
  run "same-spelling model has no authority" (fun () ->
      refused_reporting "legacy true predicate grants no source view" "model" (fun () -> attempt "bogus");
      refused_reporting "true view and constant maps fail actual roundtrip laws" "source model" (fun () -> attempt "bogus_view");
      let certificate = fact "bogus_model" in
      refused_reporting "fake powers/remainder cannot inherit model meaning" "constructor laws" (fun () ->
          Native_natural_model.make (Theory.signature theory)
            {fact=certificate.name;theorem=List.hd certificate.theorems;origin=None}));
  run "model normalisation shares request controls" (fun () ->
      let fact = Theory.fact theory (Ident.of_string "ActualModel.natural_arithmetic_model") in
      let original = List.hd fact.theorems in
      let head,arguments = strip_applications (conclusion original) in
      let addition,powers,remainder = match arguments with [a;p;r] -> a,p,r | _ -> assert false in
      let variable = make_variable ("operation",type_of addition) in
      let identity = make_abstraction (variable,variable) in
      let expanded = ref addition in
      for _ = 1 to 64 do expanded := make_application (identity,!expanded) done;
      let candidate = make_applications (head,[!expanded;powers;remainder]) in
      (* Setup reconstructs the genuine theorem; the controls below cover its
         later validation, including beta work inside closed operation terms. *)
      let proof = Conversion.beta_normalise_conversion candidate in
      let theorem = equality_modus_ponens (Conversion.sym proof) original in
      let evidence = {Native_natural_model.fact=fact.name;theorem;origin=None} in
      let model = Native_natural_model.make (Theory.signature theory) evidence in
      Native_natural_model.admit ~bound:World.intuitionistic (Theory.signature theory) model;
      let elevated = Native_natural_model.make (Theory.signature theory)
          {evidence with theorem=lift (World.classical) theorem} in
      refused_reporting "constructor evidence respects the requested world" "selected world" (fun () ->
          Native_natural_model.admit ~bound:World.intuitionistic (Theory.signature theory) elevated);
      let foreign = Foundation.create (Bootstrap.create ()) in
      refused_reporting "constructor operations require actual signature identities" "current signature" (fun () ->
          Native_natural_model.validate (Theory.signature foreign) model);
      let limited = Search_control.start {Search_control.default with max_steps=30} in
      check "beta traversal exhausts the supplied step budget" (try
          ignore (Native_natural_model.expand ~control:limited (Theory.signature theory) theorem); false
        with Search_control.Resource_limit _ -> true);
      let active = ref None in
      let cancelled () = match !active with None -> false | Some control -> Search_control.used control > 30 in
      let control = Search_control.start {Search_control.default with cancelled} in
      active := Some control;
      check "cancellation occurs during normalisation" (try
          ignore (Native_natural_model.expand ~control (Theory.signature theory) theorem); false
        with Search_control.Cancelled -> Search_control.used control > 30);
      let value = make_variable ("value",nat_type) in
      let identity = make_abstraction (value,value) in
      let deep = ref zero_term in
      for _ = 1 to 600 do deep := make_application (identity,!deep) done;
      let control = Search_control.start Search_control.default in
      check "normalisation reduces every redex of a deeply nested term"
        (alpha_equal (right_side (conclusion (Native_natural_model.beta_normalise ~control !deep))) zero_term));
  finish ()
