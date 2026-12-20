(** Symbolic machine-width moduli have finite value-level doubling witnesses. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module M = Native_natural_model
module N = Natural_modulus
let foundation = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text foundation "ModulusProofs" {|theory ModulusProofs where
open import Language.Extraction.BitVector
open import Language.Extraction.NaturalEvaluation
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
let has part problems = List.exists (fun (problem:Problem.t) ->
    let rec search at = at+String.length part<=String.length problem.message &&
      (String.sub problem.message at (String.length part)=part || search (at+1)) in search 0) problems
let numeral n = if n=0 then zero_term else Native_mapping_registry.width_numeral n
let power model n = make_application (M.powers_of_two model,numeral n)
let () =
  run "machine widths retain compact symbolic finite doublings" (fun () ->
      List.iter (fun width ->
          let receipt = chosen (N.create theory ~model ~width) in
          check "actual model and width are retained" (N.model receipt==model && N.width receipt=width);
          check "the endpoint is the actual symbolic power term"
            (term_equal (N.modulus receipt) (power model width));
          check "no exponential constructor value replaces the endpoint"
            (match N.modulus receipt with Application (operator,_,_) -> term_equal operator (M.powers_of_two model) | _ -> false);
          check "one finite witness per width step" (List.length (N.doublings receipt)=width);
          check "actual initial power is one" (alpha_equal (conclusion (N.initial receipt))
              (make_equation (power model 0,make_successor zero_term)));
          List.iteri (fun index theorem ->
              let _, arguments = strip_applications (conclusion theorem) in
              check "ordered witnesses bind consecutive actual symbolic values"
                (List.equal term_equal arguments [power model index;power model index;power model (index+1)]))
            (N.doublings receipt);
          check "every retained proof is closed and admitted in the current world"
            (List.for_all (fun theorem -> Signature.admits (Theory.signature theory) theorem
                && hypotheses theorem=[] && context theorem=[] && World.leq (grade theorem) World.intuitionistic) (N.evidence receipt));
          check "current reconstruction validates" (N.validate theory receipt=Ok ())) [0;4;32;64]);
  run "actual beta-expanded model operations retain their identity" (fun () ->
      let certificate = M.certificate model in
      let head, arguments = strip_applications (conclusion certificate.theorem) in
      let addition,powers,remainder = match arguments with [a;p;r] -> a,p,r | _ -> assert false in
      let operation = make_variable ("operation",type_of powers) in
      let expanded = make_application (make_abstraction (operation,operation),powers) in
      let statement = make_applications (head,[addition;expanded;remainder]) in
      let equality = Conversion.beta_normalise_conversion statement in
      let theorem = equality_modus_ponens (Conversion.sym equality) certificate.theorem in
      let alias = M.make ?evaluation:(M.evaluation model) (Theory.signature theory) {certificate with theorem} in
      let receipt = chosen (N.create theory ~model:alias ~width:32) in
      check "the stored endpoint uses this actual expanded power term"
        (term_equal (N.modulus receipt) (power alias 32));
      check "the expanded model validates without name-based authority"
        (N.validate theory receipt=Ok ()));
  run "symbolic modulus evidence remains signature and world sensitive" (fun () ->
      let receipt = chosen (N.create theory ~model ~width:32) in
      check "foreign signatures cannot reuse the model or finite witnesses"
        (Result.is_error (N.validate foundation receipt));
      let certificate = M.certificate model in
      let elevated = M.make ?evaluation:(M.evaluation model) (Theory.signature theory)
          {certificate with theorem=lift (World.classical) certificate.theorem} in
      check "a classical model is refused at I" (Result.is_error (N.create theory ~model:elevated ~width:32));
      let higher = chosen (N.create ~world:World.classical theory ~model:elevated ~width:32) in
      check "the same model is usable in its actual world"
        (N.validate ~world:World.classical theory higher=Ok ());
      check "a higher-world receipt cannot be silently lowered" (Result.is_error (N.validate theory higher)));
  run "a same-spelling true predicate is not finite evaluation" (fun () ->
      let forged = Library_fixture.load_text foundation "Language.Extraction.NaturalEvaluation" {|theory Language.Extraction.NaturalEvaluation where
open import Language.Extraction.BitVector as Model
def add_evaluates : ℕ → ℕ → ℕ → prop where add_evaluates first second result = ⊤
lemma add_evaluates_model:
  fixes addition : ℕ → ℕ → ℕ
    and powers : ℕ → ℕ
    and residue : ℕ → ℕ → ℕ
  assumes model: Model.arithmetic_model addition powers residue
    shows add_evaluates first second (addition first second)
by (simp add: add_evaluates.def)
|} in
      let certificate = Theory.fact forged.theory (Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model") in
      let model = M.make ~evaluation:(evaluation forged.theory) (Theory.signature forged.theory)
          {fact=certificate.name;theorem=List.hd certificate.theorems;origin=None} in
      check "forged finite evaluator is refused by its actual definition"
        (match N.create forged.theory ~model ~width:32 with Error problems -> has "Church" problems | Ok _ -> false));
  run "supplied schema trees are charged before any specialisation" (fun () ->
      let law = evaluation theory in
      let oversized = ref law.theorem in
      for index=0 to 299 do
        oversized := Logic.generalise (make_variable ("unused" ^ string_of_int index,nat_type)) !oversized
      done;
      let model = M.make ~evaluation:{law with theorem = !oversized} (Theory.signature theory)
          {fact=certificate.name;theorem=List.hd certificate.theorems;origin=None} in
      (* Each of the 300 quantifiers costs a step, so a budget below the
         spine's size is exhausted however short the doubling chain. *)
      let control = Search_control.start {Search_control.default with max_steps = 300} in
      check "even an empty doubling chain charges a supplied theorem spine" (try
          ignore (N.create ~control theory ~model ~width:0); false
        with Search_control.Resource_limit _ -> true));
  run "finite symbolic proof construction shares request controls" (fun () ->
      List.iter (fun width -> check "invalid widths are bounded" (Result.is_error (N.create theory ~model ~width))) [-1;4097];
      let control = Search_control.start {Search_control.default with max_steps=1} in
      Search_control.step control;
      check "precharged allowance is not replaced" (try ignore (N.create ~control theory ~model ~width:64); false
        with Search_control.Resource_limit _ -> true);
      let setup = Search_control.start Search_control.default in
      ignore (chosen (N.create ~control:setup theory ~model ~width:0));
      let threshold = Search_control.used setup+30 in
      let limited = Search_control.start {Search_control.default with max_steps=threshold} in
      check "the doubling chain charges the original allowance" (try
          ignore (N.create ~control:limited theory ~model ~width:64); false
        with Search_control.Resource_limit _ -> Search_control.used limited=threshold);
      let active = ref None in
      let control = Search_control.start {Search_control.default with cancelled=(fun () ->
          match !active with Some control -> Search_control.used control>threshold | None -> false)} in
      active:=Some control;
      check "cancellation interrupts actual proof work" (try ignore (N.create ~control theory ~model ~width:64); false
        with Search_control.Cancelled -> Search_control.used control>threshold));
  finish ()
