(** Named finite-addition proofs have current nominal identity and exact endpoints. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module M = Native_natural_model
module A = Natural_reference.Addition
let foundation = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text foundation "ReferenceProofs" {|theory ReferenceProofs where
open import Language.Extraction.NaturalEvaluation
open import Language.Extraction.BitVector
|}
let theory = loaded.theory
(* The evaluation law of finite addition, by the name a theory gives it. *)
let evaluation theory =
  let fact = Theory.fact theory (Ident.of_string "Language.Extraction.NaturalEvaluation.add_evaluates_model") in
  {M.fact = fact.name; theorem = List.hd fact.theorems; origin = None}
let certificate = Theory.fact theory (Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model")
let model = M.make ~evaluation:(evaluation theory) (Theory.signature theory)
    {fact=certificate.name;theorem=List.hd certificate.theorems;origin=List.nth_opt certificate.origins 0}
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let () =
  run "finite addition exposes an actual generic rule and named proof anchors" (fun () ->
      let receipt = chosen (A.create theory ~model) in
      let first = make_variable ("left",nat_type) and second = make_variable ("right",nat_type) in
      let expected = make_applications (A.relation receipt,
          [first;second;make_applications (M.addition model,[first;second])]) in
      check "the rule has exactly the actual two argument positions"
        (alpha_equal (conclusion (Logic.specialise_list [first;second] (A.rule receipt))) expected);
      check "the relation is the actual definition's left side"
        (term_equal (left_side (conclusion (A.definition receipt))) (A.relation receipt));
      check "named schema is retained as actual proof evidence"
        (List.exists (fun proof -> compare_thm proof (A.schema receipt)=0) (A.evidence receipt));
      check "all generic evidence is closed and current"
        (List.for_all (fun proof -> hypotheses proof=[] && context proof=[]
            && Signature.admits (Theory.signature theory) proof
            && World.leq (grade proof) World.intuitionistic) (A.evidence receipt));
      check "the supplied immutable model and reconstructed rule validate"
        (A.model receipt==model && A.validate theory receipt=Ok ()));
  run "a genuine relation with a special-case schema is not a generic rule" (fun () ->
      let loaded = Library_fixture.load_text foundation "Language.Extraction.NaturalEvaluation" {|theory Language.Extraction.NaturalEvaluation where
open import Language.Extraction.BitVector as Model
def add_evaluates : ℕ → ℕ → ℕ → prop where
  add_evaluates first second result =
    (∀R. (∀b. R Zero b b) ⇒
      (∀a b r. R a b r ⇒ R (Suc a) b (Suc r)) ⇒ R first second result)
lemma add_evaluates_model:
  fixes addition : ℕ → ℕ → ℕ
    and powers : ℕ → ℕ
    and residue : ℕ → ℕ → ℕ
  assumes model: Model.arithmetic_model addition powers residue
    shows add_evaluates Zero second second
by (auto simp only: add_evaluates.def)
|} in
      let certificate = Theory.fact loaded.theory (Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model") in
      let model = M.make ~evaluation:(evaluation loaded.theory) (Theory.signature loaded.theory)
          {fact=certificate.name;theorem=List.hd certificate.theorems;origin=None} in
      check "actual Church identity alone does not grant a generic model-result rule"
        (Result.is_error (A.create loaded.theory ~model)));
  run "generic finite addition preserves signature world and shared request controls" (fun () ->
      let receipt = chosen (A.create theory ~model) in
      check "foreign actual proof identities refuse" (Result.is_error (A.validate foundation receipt));
      let certificate = M.certificate model in
      let classical = M.make ?evaluation:(M.evaluation model) (Theory.signature theory)
          {certificate with theorem=lift (World.classical) certificate.theorem} in
      check "higher-world models refuse at I" (Result.is_error (A.create theory ~model:classical));
      let higher = chosen (A.create ~world:World.classical theory ~model:classical) in
      check "the actual world remains usable" (A.validate ~world:World.classical theory higher=Ok ());
      check "higher-world proofs cannot lower" (Result.is_error (A.validate theory higher));
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled=(fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation is observed before proof lookup" (try
          ignore (A.create ~control theory ~model); false with Search_control.Cancelled -> true);
      let control = Search_control.start {Search_control.default with max_steps=1} in
      Search_control.step control;
      check "precharged allowance remains shared" (try
          ignore (A.validate ~control theory receipt); false with Search_control.Resource_limit _ -> true));
  finish ()
