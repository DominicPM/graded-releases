(** Exact selected word arithmetic needs both source and representation evidence. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module R = Native_mapping_registry
module M = Native_natural_model
module U = Unsigned_addition_reference

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 120.)
        ~description:"unsigned addition correspondence tests"
        ~program:Sys.executable_name ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let base = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text base "UnsignedAddition" {|theory UnsignedAddition where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Word.Ring
open import Data.Word.Type
open import Language.Extraction.Mappings.UnsignedWord
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
def public_add : word 32 → word 32 → word 32 where public_add first second = first + second
def direct : word 32 → word 32 → word 32 where
  direct first second = from_natural (Prelude.Addition.plus_nat.add (unsigned first) (unsigned second))
def swapped : word 32 → word 32 → word 32 where
  swapped first second = from_natural (unsigned second + unsigned first)
def repeated : word 32 → word 32 → word 32 where
  repeated first second = from_natural (unsigned first + unsigned first)
def helper : word 32 → word 32 → word 32 where helper first second = public_add first second
def natural_sum : ℕ → ℕ → ℕ where natural_sum = Prelude.Addition.plus_nat.add
def aliased : word 32 → word 32 → word 32 where
  aliased first second = from_natural (natural_sum (unsigned first) (unsigned second))
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let package = Word_views.instance (Word_views.library_view loaded)
let entry = package 32
let binary entry = make_function_type (entry.R.source_type,
    make_function_type (entry.source_type, entry.source_type))
let dimension = match snd (strip_applications entry.decode) with
  | [dimension] -> dimension | _ -> failwith "word abstraction has no single dimension prefix"
let word_add_head = make_constant_at_type signature
    ("Data.Word.Ring.plus_word.add", make_function_type (type_of dimension, binary entry))
let word_add = make_application (word_add_head, dimension)
let named name = make_constant signature ("UnsignedAddition." ^ name, [])
let create ?control ?world ?implementations ?(entry = entry) constant =
  U.create ?control ?world ?implementations ~contexts theory ~entry constant
let selected constant = chosen (Source_selection.resolve (Source_selection.create ~contexts theory)
    (fst (strip_applications constant)))
let choose ?(constant = word_add_head) name origin equations =
  let entry = chosen (Equation_bundle.entry signature ~constant ~equations ~origin) in
  chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name [entry])])
let rebuild ?(width = entry.width) ?(certificate = entry.certificate) ?(requests = entry.requests) () =
  R.make signature ~name:entry.name ~source_type:entry.source_type ~width
    ~encode:entry.encode ~decode:entry.decode ~model:entry.model ~certificate
    ~width_equality:entry.width_equality ~requests ~origin:entry.origin

let () =
  run "actual executable word instance has checked modulo-width correspondence" (fun () ->
      let receipt = chosen (create word_add) in
      let first = make_variable ("x", entry.source_type) and second = make_variable ("y", entry.source_type) in
      let sum = make_applications (M.addition entry.model,
          [make_application (entry.encode, first); make_application (entry.encode, second)]) in
      let modulus = make_application (M.powers_of_two entry.model, R.width_numeral 32) in
      let expected = make_equation
          (make_application (entry.encode, make_applications (word_add, [first; second])),
           make_applications (M.remainder entry.model, [sum; modulus])) in
      check "exact source inputs and fixed-width remainder"
        (alpha_equal (conclusion (Logic.specialise_list [first; second] (U.rule receipt))) expected);
      check "actual instance source selection retained"
        (term_equal (U.source receipt).constant word_add_head && (U.source receipt).implementation = None
         && term_equal (U.operation receipt) word_add);
      check "declared prefix carries registered dictionary evidence"
        (Option.fold ~none:false ~some:(fun proof -> term_equal (Source_specialisation.call proof) word_add
            && Source_specialisation.dictionaries proof <> []) (U.specialisation receipt));
      check "canonical source dispatch has actual proof evidence"
        (Option.fold ~none:false ~some:(fun normalisation ->
             Source_normalisation.instance_evidence normalisation <> []) (U.normalisation receipt));
      check "the instance computes by the model addition itself, which needs no alias receipt"
        (U.addition_alias receipt = None);
      check "closed constructive current evidence"
        (List.for_all (fun theorem -> hypotheses theorem = [] && context theorem = []
            && Signature.admits signature theorem && World.leq (grade theorem) World.intuitionistic) (U.evidence receipt));
      check "package and source both revalidate" (U.validate ~contexts theory ~entry receipt = Ok ());
      check "an indirect public method body is not unfolded as an implementation"
        (Result.is_error (create (named "public_add"))));
  run "direct binary bodies retain the original self-call scan before beta" (fun () ->
      let constant = named "direct" in
      let receipt = chosen (create constant) in
      check "direct source requires no dictionary specialisation" (U.specialisation receipt = None);
      check "direct model addition requires no implementation-alias receipt" (U.addition_alias receipt = None);
      let original = selected constant in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let left, right = destruct_equation (conclusion equation) in
      let unused = variant (conclusion equation :: variables) (make_variable ("unused", type_of left)) in
      let trap = make_application (make_abstraction (unused, right), left) in
      let equation = transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let implementations = choose ~constant "strict-trap" original.origin [equation] in
      match create ~implementations constant with
      | Ok _ -> failwith "unsigned source self-call disappeared before inspection"
      | Error problems -> check "dead strict self-call is an explicit refusal"
          (List.exists (fun (problem : Problem.t) -> problem.code = Problem.ReferenceUnsignedAddition
              && problem.message = "original unsigned source body refers to its own declaration") problems));
  run "a natural implementation alias has its retained selected-source reference" (fun () ->
      let receipt = chosen (create (named "aliased")) in
      check "the alias's selected-source reference is retained with its eta proof"
        (Option.fold ~none:false ~some:(fun proof ->
             term_equal (Source_addition_reference.source proof).constant (named "natural_sum")
             && Option.is_some (Source_addition_reference.normalisation proof)) (U.addition_alias receipt));
      check "the aliased body revalidates" (U.validate ~contexts theory ~entry receipt = Ok ()));
  run "a changed natural implementation selection cannot reuse source correspondence" (fun () ->
      let word_add = named "aliased" in
      let receipt = chosen (create word_add) in
      let proof = Option.get (U.addition_alias receipt) in
      let source = Source_addition_reference.source proof in
      let cyclic = chosen (Equation_bundle.entry signature ~constant:source.constant
          ~equations:[Conversion.reflexive source.constant] ~origin:source.origin) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"changed-natural-source" [cyclic])]) in
      check "actual alias selection changes invalidate the retained receipt"
        (Result.is_error (U.validate ~contexts ~implementations theory ~entry receipt));
      check "a cyclic chosen natural implementation cannot borrow its model denotation"
        (Result.is_error (create ~implementations word_add)));
  run "unsupported source bodies cannot inherit representation authority" (fun () ->
      List.iter (fun name -> check name (Result.is_error (create (named name)))) ["swapped"; "repeated"; "helper"];
      let original = selected word_add in
      let cyclic = choose "cycle" original.origin [Conversion.reflexive word_add_head] in
      check "explicit cyclic implementation never falls back" (Result.is_error (create ~implementations:cyclic word_add));
      let exact = choose "exact" original.origin original.equations in
      let receipt = chosen (create ~implementations:exact word_add) in
      check "same explicit selection revalidates" (U.validate ~contexts ~implementations:exact theory ~entry receipt = Ok ());
      check "default cannot replace explicit selection" (Result.is_error (U.validate ~contexts theory ~entry receipt));
      let other = choose "another" {original.origin with label = "other provenance"} original.equations in
      check "equal equations with other provenance refuse"
        (Result.is_error (U.validate ~contexts ~implementations:other theory ~entry receipt));
      let identity = make_variable ("dictionary", type_of dimension) in
      let arbitrary = make_application (make_abstraction (identity, identity), dimension) in
      check "closed beta-equivalent prefix has no registration authority"
        (Result.is_error (create (make_application (word_add_head, arbitrary)))));
  run "exact package identity and width are part of the receipt" (fun () ->
      let receipt = chosen (create word_add) in
      check "another actual source width cannot reuse the receipt"
        (Result.is_error (U.validate ~contexts theory ~entry:(package 4) receipt));
      check "same-looking reconstructed entry requires a new receipt"
        (Result.is_error (U.validate ~contexts theory ~entry:(rebuild ()) receipt));
      check "source function must have this mapping's actual type"
        (Result.is_error (create ~entry:(package 4) word_add));
      refused_with "changed width cannot retain the old width proof"
        "native mapping: width certificate does not prove the requested static logical width"
        (fun () -> ignore (rebuild ~width:33 ()));
      let open_certificate = {entry.certificate with theorem = Conversion.assumption (conclusion entry.certificate.theorem)} in
      refused_with "open representation evidence refuses at construction"
        "native arithmetic model: certificate is not a closed theorem of the current signature"
        (fun () -> ignore (rebuild ~certificate:open_certificate ())));
  run "world and nominal signature boundaries survive reconstruction" (fun () ->
      let certificate = {entry.certificate with theorem = lift (World.classical) entry.certificate.theorem} in
      let higher = rebuild ~certificate () in
      check "higher-world representation refuses at I" (Result.is_error (create ~entry:higher word_add));
      let receipt = chosen (create ~world:World.classical ~entry:higher word_add) in
      check "actual higher world remains usable"
        (U.validate ~contexts ~world:World.classical theory ~entry:higher receipt = Ok ());
      check "higher-world receipt cannot lower"
        (Result.is_error (U.validate ~contexts theory ~entry:higher receipt));
      check "foreign signature cannot admit the source or mapping"
        (Result.is_error (U.validate base ~entry:higher receipt)));
  run "unsigned correspondence preserves cancellation and shared allowance" (fun () ->
      let receipt = chosen (create word_add) in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      Search_control.step control;
      check "precharged allowance is not reset" (try
          ignore (U.validate ~control ~contexts theory ~entry receipt); false with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation remains a control exception" (try
          ignore (U.create ~control ~contexts theory ~entry word_add); false with Search_control.Cancelled -> true));
  run "beta expansion cannot evade the request budget" (fun () ->
      let constant = named "direct" in
      let original = selected constant in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let decode, sum = destruct_application (right_side (conclusion equation)) in
      let number = make_variable ("number", nat_type) in
      let function_type = make_function_type (nat_type, nat_type) in
      let operation = make_variable ("operation", function_type) in
      let twice = make_abstraction (operation, make_abstraction (number,
          make_application (operation, make_application (operation, number)))) in
      let expansion = ref (make_abstraction (number, make_applications (M.addition entry.model, [zero_term; number]))) in
      for _ = 1 to 7 do expansion := make_application (twice, !expansion) done;
      let compact = make_application (!expansion, sum) in
      let expanded = M.beta_normalise ~control:(Search_control.start Search_control.default) compact in
      let naturals = List.assoc (Theory_name.of_string "Arithmetic.Natural.Addition") loaded.dependencies in
      let zero = List.hd (Theory.fact naturals (Ident.of_string "Arithmetic.Natural.Addition.add_zero")).theorems in
      let reduced = Rewrite.pure_rewrite_conversion [zero] (right_side (conclusion expanded)) in
      let restored = transitivity expanded reduced in
      check "compact selected body still computes the actual sum" (term_equal (right_side (conclusion restored)) sum);
      let equation = transitivity equation (Conversion.sym (Conversion.apply_to_term decode restored))
          |> Logic.generalise_list variables in
      let implementations = choose ~constant "compact-deep-body" original.origin [equation] in
      let rec size total = function
        | [] -> total
        | Application (f, x, _) :: pending -> size (total + 1) (f :: x :: pending)
        | Abstraction (_, body, _) :: pending -> size (total + 1) (body :: pending)
        | (Constant _ | Variable _) :: pending -> size (total + 1) pending in
      let control = Search_control.start Search_control.default in
      (try ignore (create ~control ~implementations constant) with Search_control.Resource_limit _ -> ());
      check "normalized traversal charges the expanded body, not the compact one"
        (Search_control.used control >= size 0 [right_side (conclusion expanded)]));
  finish ()
