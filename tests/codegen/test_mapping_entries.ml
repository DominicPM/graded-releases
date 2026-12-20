(** General entries survive configuration and fail closed at native consumers. *)
open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "GeneralMappingExample" {|theory GeneralMappingExample where
open import Data.Boolean.Basic
import Language.Extraction.BooleanOperators
/// Preserve one actual Boolean value.
def keep : bool → bool where keep value = value
|}).theory
let constant = Kernel.make_constant (Theory.signature theory) ("GeneralMappingExample.keep",[])
let provider () = Mapping_entry.provider ~name:"external-operation"
    ~subject:(fun () -> Mapping_entry.Operation constant) ~validate:(fun _ () -> Ok ())
    ~evidence:(fun () -> []) ~protection:(fun () -> {Mapping_entry.types=[];terms=[]})
let site = Source.make ~uri:"memory:///general-mapping.toml" ~version:0 "declaration selection"
let selected_provider = provider ()
let entry = Mapping_entry.pack ~declaration:(Source.range site 0 11) ~selection:(Source.range site 12 21) selected_provider ()
let mappings = chosen (Mapping.make_entries [entry])
let target profile = List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///export.toml" ~version:0
    (Printf.sprintf "version=1\ntheories=[\"GeneralMappingExample\"]\nroots=[\"GeneralMappingExample.keep\"]\n[targets.test]\nprofile=%S\n" profile)))).targets
let unsupported problems = List.exists (fun (problem:Problem.t) -> problem.code=Problem.MappingUnsupported
    && Option.map Source.slice problem.primary=Some "selection") problems
let () =
  run "mapping contexts preserve original explicit choices and their worlds" (fun () ->
      let declared = Option.get (Code_registry.find (Theory.environment theory).code
          (match constant with Kernel.Constant (identity, _) -> identity | _ -> assert false)) in
      let equations = Kernel.lift (World.classical) declared.equations in
      let selected = chosen (Equation_bundle.entry (Theory.signature theory) ~constant ~equations:[equations]
          ~origin:{label="explicit classical body";source=None}) in
      let implementations = chosen (Equation_bundle.select
          [chosen (Equation_bundle.make ~name:"explicit-keep" [selected])]) in
      let build world implementations =
        let plan = Plan.build ~world ~implementations ~registry:Backend.defaults
            ~profile:Compatibility.rust.id ~contexts:[theory] theory ["GeneralMappingExample.keep"] in
        Functional_program.build ~world theory (Plan.functional_selection plan) in
      let program = build World.classical implementations in
      check "the selected source has a successful operational account"
        (Functional_program.successful program && Functional_program.validate_execution program=Ok ());
      let context = Functional_program.mapping_context program in
      let original = chosen (Source_selection.resolve (Option.get context.original_selection) constant) in
      check "current theory, requested world and actual selected equation are retained"
        (context.theory==theory && context.world=World.classical && Option.equal (==) original.context (Some theory) &&
         Option.map fst original.implementation=Some "explicit-keep" &&
         List.equal (fun left right -> Syntax.compare_thm left right=0) original.equations [equations]);
      let provider = Mapping_entry.provider ~name:"selection-bound witness"
          ~subject:(fun () -> Mapping_entry.Operation constant)
          ~validate:(fun context () -> match context.Mapping_entry.original_selection with
              | Some resolver -> Source_selection.validate resolver original
              | None -> Error [Problem.make Problem.PartialEmpty "no original source choice"])
          ~evidence:(fun () -> []) ~protection:(fun () -> {Mapping_entry.types=[];terms=[]}) in
      let witness = Mapping_entry.pack provider () in
      check "providers can revalidate the exact selected choice"
        (Mapping_entry.validate context witness=Ok ());
      let default = Functional_program.mapping_context (build World.classical Equation_bundle.empty) in
      check "a different default choice cannot reuse the selected receipt"
        (Result.is_error (Mapping_entry.validate default witness));
      let lower = Functional_program.mapping_context (build World.intuitionistic implementations) in
      check "I revalidation refuses C equations rather than falling back"
        (lower.world=World.intuitionistic && Result.is_error (Mapping_entry.validate lower witness));
      let legacy = Functional_program.build theory (Functional_program.request ~roots:[] ~symbols:[] ~problems:[]) in
      let absent = Functional_program.mapping_context legacy in
      check "legacy requests do not acquire an invented default selector"
        (Option.is_none absent.original_selection && Result.is_error (Mapping_entry.validate absent witness));
      let cancelled = ref false in
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let stopped = Functional_program.mapping_context ~control program in
      cancelled := true;
      check "provider revalidation observes the caller's shared cancellation"
        (try ignore (Mapping_entry.validate stopped witness);false with Search_control.Cancelled -> true));
  run "configuration preserves every nominal provider" (fun () ->
      let resolved = chosen (Mapping_configuration.resolve ~base:mappings theory (target Compatibility.rust.id)) in
      check "legacy adapters do not project a same-name foreign provider" (Mapping.operations resolved=[]);
      check "generic base survives profile merge" (List.length (Mapping.entries resolved)=1);
      check "current envelope checks do not imply native support" (Mapping.validate (Mapping_entry.context theory) resolved=Ok ());
      check "cross-provider source conflicts retain selected origins" (match Mapping.make_entries
          [entry;Mapping_entry.pack ~selection:(Source.range site 12 21) (provider ()) ()] with
        | Error [problem] -> problem.code=Problem.MappingConflict && Option.map Source.slice problem.primary=Some "selection"
        | _ -> false));
  run "generic report retains provenance without certification" (fun () ->
      check "unknown payload remains visible in report" (match J.member "entries" (Mapping.json mappings) with
        | J.Array [item] -> J.member "provider" item=J.String "external-operation"
          && J.member "declaration" item<>J.Null && J.member "selection" item<>J.Null
          && J.member "nativeModelChecked" item=J.Bool false && J.member "serializedBytesChecked" item=J.Bool false
        | _ -> false));
  run "both generators refuse unsupported actual providers" (fun () ->
      List.iter (fun profile ->
          let target = target profile in
          let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:[theory] theory ["GeneralMappingExample.keep"] in
          check "fixture has a successful source plan" (Plan.successful plan);
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          check "actual native dispatch refuses same-spelling foreign provider"
            (unsupported generated.problems && Option.is_none generated.candidate))
        [Compatibility.rust.id;Compatibility.ocaml.id]);
  run "generic protections and validation are independent of insertion" (fun () ->
      let proof = Kernel.lift (World.classical) (Kernel.reflexivity ~context:(Kernel.Context.of_terms []) Syntax.zero_term) in
      let provider = Mapping_entry.provider ~name:"proof-package"
          ~subject:(fun () -> Mapping_entry.Representation Syntax.nat_type)
          ~validate:(fun _ () -> Ok ())
          ~evidence:(fun () -> [{Mapping_entry.label="closed witness";theorem=proof;origin=None}])
          ~protection:(fun () -> {Mapping_entry.types=[Syntax.make_function_type (Syntax.nat_type,Syntax.nat_type)];terms=[Syntax.zero_term]}) in
      let proposed = chosen (Mapping.make_entries [Mapping_entry.pack provider ()]) in
      check "actual subject and supplied dependencies remain protected"
        (List.exists (Kernel.type_equal Syntax.nat_type) (Mapping.protected_types proposed)
         && List.exists (Kernel.term_equal Syntax.zero_term) (Mapping.protected_terms proposed));
      check "indexing cannot lower the witness world" (Result.is_error (Mapping.validate (Mapping_entry.context theory) proposed));
      check "the actual witness world validates" (Mapping.validate (Mapping_entry.context ~world:World.classical theory) proposed=Ok ());
      let foreign, _ = Kernel.new_basic_definition (Theory.signature theory)
        (Syntax.make_equation (Kernel.make_variable ("mapping_foreign",Syntax.nat_type), Syntax.zero_term)) in
      let foreign = Kernel.make_constant foreign ("mapping_foreign",[]) in
      let term_provider = Mapping_entry.provider ~name:"untrusted source proposal"
          ~subject:(fun term -> Mapping_entry.Operation term) ~validate:(fun _ _ -> Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> {Mapping_entry.types=[];terms=[]}) in
      List.iter (fun term ->
          let proposed = chosen (Mapping.make_entries [Mapping_entry.pack term_provider term]) in
          check "current validation refuses foreign or open subjects despite callback success"
            (Result.is_error (Mapping.validate (Mapping_entry.context theory) proposed)))
        [foreign;Kernel.make_variable ("free",Syntax.nat_type)]);
  run "handoff identity and shared controls survive merging" (fun () ->
      let merged = chosen (Mapping.merge [Mapping.empty;mappings]) in
      check "merging retains the actual opaque entries" (Mapping.same_entries mappings merged);
      check "repacking is not silently treated as the same selection"
        (not (Mapping.same_entries mappings (chosen (Mapping.make_entries [Mapping_entry.pack selected_provider ()]))));
      let cancelled = ref false in
      let stop = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      cancelled := true;
      check "empty insertion observes cancellation" (try ignore (Mapping.make_entries ~control:stop []);false with Search_control.Cancelled -> true);
      check "empty handoff observes cancellation" (try ignore (Mapping.same_entries ~control:stop Mapping.empty Mapping.empty);false with Search_control.Cancelled -> true);
      let empty_limit = Search_control.start {Search_control.default with max_steps=2} in
      check "merging empty input maps still charges their traversal" (try
          ignore (Mapping.merge ~control:empty_limit [Mapping.empty;Mapping.empty;Mapping.empty]);false
        with Search_control.Resource_limit _ -> true);
      let limited = Search_control.start {Search_control.default with max_steps=1} in
      check "indexing charges bounded subject traversal" (try ignore (Mapping.make_entries ~control:limited [entry]);false with Search_control.Resource_limit _ -> true));
  run "ordinary ABI conversions retain source constructor recovery" (fun () ->
      let contract = Mapping.{label="ABI";statement="Total pure inverse conversions";source=None} in
      let representation = chosen (Mapping.external_representation (Theory.signature theory)
          ~source_type:Syntax.nat_type ~target:["Native";"natural"] ~codecs:{Mapping.to_native = ["Native";"encode"]; from_native = ["Native";"decode"]; constant_safe = false} ~contract) in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:Syntax.zero_term
          ~target:["Native";"zero"] ~kind:Mapping.Constant ~contract) in
      let ordinary = chosen (Mapping.make ~operations:[operation] ~representations:[representation]) in
      check "exhaustive protection still contains the external source carrier"
        (List.exists (Kernel.type_equal Syntax.nat_type) (Mapping.protected_types ordinary));
      check "known ABI conversions preserve the ordinary source core"
        (Mapping.source_protected_types ordinary=[]);
      check "operation protection is unaffected"
        (List.exists (Kernel.term_equal Syntax.zero_term) (Mapping.protected_terms ordinary));
      let opaque = Mapping_entry.provider ~name:"external-representation"
          ~subject:(fun () -> Mapping_entry.Representation Syntax.nat_type)
          ~validate:(fun _ () -> Ok ()) ~evidence:(fun () -> [])
          ~protection:(fun () -> {Mapping_entry.types=[];terms=[]}) in
      let unknown = chosen (Mapping.make_entries [Mapping_entry.pack opaque ()]) in
      check "same-name unknown providers remain protected"
        (List.exists (Kernel.type_equal Syntax.nat_type) (Mapping.source_protected_types unknown));
      let cancelled = ref false in
      let stop = Search_control.start {Search_control.default with cancelled=(fun () -> !cancelled)} in
      cancelled := true;
      check "empty normalization queries observe cancellation" (try
          ignore (Mapping.source_protected_types ~control:stop Mapping.empty);false
        with Search_control.Cancelled -> true));
  finish ()
