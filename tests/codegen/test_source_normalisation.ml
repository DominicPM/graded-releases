open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json

let base = Numeral_prelude.fresh ()
let checked = success (check_document base {|theory ProjectionExample where
data bit = Low | High
structure packet α =
  payload : α,
  marker : bit
data alternatives α = First α | Second α
def keep : alternatives α → alternatives α where keep value = value
def keep_alias : alternatives α → alternatives α where keep_alias = keep
def packet_alias : packet α → α where packet_alias = payload
def bit_keep : bit → bit where bit_keep value = value
def binary_keep : bit → bit → bit where binary_keep first second = first
def callback : (bit → bit) → bit where callback operation = operation Low
structure callback_box = call : bit → bit
def callback_box_keep : callback_box → callback_box where callback_box_keep value = value
data chain α = End | Link α (chain α)
def chain_keep : chain α → chain α where chain_keep value = value
fun project : alternatives α → α where
  project (First value) = value |
  project (Second value) = value
fun incomplete : alternatives bit → bit where
  incomplete (First value) = value |
  incomplete (Second value) = Low
lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast
specification absent : packet α → α where absent value = payload value ∧ (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; auto; witness (λvalue : packet α. payload value); auto)
def indirect : packet α → α where indirect value = payload value
lemma vacuous_projection:
  shows ∀unused : β. indirect (mk_packet value tag) = value
by (simp add: indirect.def packet.simps)
data singleton = Only
structure coincident = left_field : singleton, right_field : singleton
def competing : coincident → singleton where competing value = left_field value
lemma competing_left:
  shows competing (mk_coincident left right) = left
by (simp add: competing.def coincident.simps)
lemma competing_right:
  shows competing (mk_coincident left right) = right
by (cases left; cases right; simp add: competing.def coincident.simps)
structure couple = first_part : bit, second_part : bit
def first_again : couple → bit where first_again value = first_part value
lemma first_again_couple:
  shows first_again (mk_couple first second) = first
by (simp add: first_again.def couple.simps)
data wrapper = Wrap bit bit
|})
let theory = checked.theory
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let constant theory name = Kernel.make_constant (Theory.signature theory) (name, [])
let catalog = Source_normalisation.create ~contexts:[] theory
let projection name = chosen (Source_normalisation.default_projection catalog (constant theory name))

let projections ?(arguments = []) name =
  let constructor = Kernel.make_constant (Theory.signature theory) (name, arguments) in
  Source_normalisation.constructor_projections catalog constructor

let () =
  run "recover every record slot of an actual single-constructor instance" (fun () ->
      let bit = Kernel.make_type (Theory.signature theory) ("ProjectionExample.bit", []) in
      let alpha = Kernel.to_type_variable (Kernel.make_type_variable "α") in
      let presented = Option.get (chosen (projections ~arguments:[bit, alpha] "ProjectionExample.mk_packet")) in
      check "both slots in slot order"
        (List.map (fun (selector, _) -> fst (Syntax.destruct_constant selector)) presented
         = ["ProjectionExample.payload"; "ProjectionExample.marker"]);
      List.iteri (fun slot (selector, receipt) ->
          check "selector instantiated at the actual instance"
            (Kernel.type_equal (fst (Syntax.destruct_function_type (Kernel.type_of selector)))
               (Kernel.make_type (Theory.signature theory) ("ProjectionExample.packet", [bit])));
          check "slot read from the checked equation" (Source_normalisation.projection_slot receipt = Some slot);
          check "receipt is the default projection and revalidates"
            (Kernel.term_equal (Source_normalisation.entry receipt).constant selector
             && Result.is_ok (Source_normalisation.validate catalog ~constant:selector receipt))) presented;
      let product = Option.get (chosen (projections "Prelude.Product.pair")) in
      check "built-in products present their projections"
        (List.map (fun (selector, _) -> fst (Syntax.destruct_constant selector)) product
         = ["Prelude.Product.fst"; "Prelude.Product.snd"]);
      let coincident = Option.get (chosen (projections "ProjectionExample.mk_coincident")) in
      check "a function with competing field laws is not a selector"
        (List.map (fun (selector, _) -> fst (Syntax.destruct_constant selector)) coincident
         = ["ProjectionExample.left_field"; "ProjectionExample.right_field"]));
  run "record presentation needs each slot covered exactly once" (fun () ->
      List.iter (fun (name, reason) -> check reason (chosen (projections ("ProjectionExample." ^ name)) = None))
        ["mk_couple", "a doubly covered slot has no unique selector";
         "Wrap", "a slot without a checked selector is uncovered";
         "First", "several constructors have no record presentation";
         "Only", "a nullary constructor has no slots to present";
         "keep", "an ordinary function is not a constructor"];
      check "an unavailable constructor is refused"
        (Result.is_error (Source_normalisation.constructor_projections (Source_normalisation.create ~contexts:[] base)
           (constant theory "ProjectionExample.mk_packet")));
      check "a multi-constructor projection selects no single slot"
        (Source_normalisation.projection_slot (Option.get (projection "ProjectionExample.project")) = None));
  run "recover product and structure selectors from checked equations" (fun () ->
      List.iter (fun name ->
          let receipt = Option.get (projection name) in
          let entry = Source_normalisation.entry receipt in
          check (name ^ " closed checked evidence")
            (List.for_all closed_constructive entry.equations);
          check (name ^ " validates in its actual context")
            (Result.is_ok (Source_normalisation.validate catalog ~constant:entry.constant receipt));
          let presentation = chosen (Equation_bundle.presentation (Theory.syntax theory) entry) in
          let recovered = chosen (Functional_lower.compile ~presentation ~equations:entry.equations theory entry.constant) in
          check (name ^ " independently proved correspondence") (closed_constructive recovered.correspondence))
        ["Prelude.Product.fst"; "Prelude.Product.snd"; "ProjectionExample.payload"; "ProjectionExample.marker"]);
  run "recover a complete family over multiple constructors" (fun () ->
      let entry = Source_normalisation.entry (Option.get (projection "ProjectionExample.project")) in
      check "two actual constructors covered" (List.length entry.equations = 2));
  run "do not recover partial, unavailable or vacuous projections" (fun () ->
      List.iter (fun name -> check name (Option.is_none (projection ("ProjectionExample." ^ name))))
        ["incomplete"; "indirect"; "competing"];
      check "source beyond the selected world has no execution authority"
        (Result.is_error (Source_normalisation.default_projection catalog (constant theory "ProjectionExample.absent"))));
  run "instantiate polymorphic facts without capturing target type variables" (fun () ->
      let original = constant theory "Prelude.Product.fst" in
      let packet = constant theory "ProjectionExample.mk_packet" in
      let fields, _ = Syntax.destruct_function_type (Kernel.type_of packet) in
      let alpha = fields in
      let pair_type = Kernel.make_type (Theory.signature theory) ("Prelude.Product.product", [
          Kernel.make_type (Theory.signature theory) ("ProjectionExample.packet", [alpha]); alpha]) in
      let result = Kernel.make_type (Theory.signature theory) ("ProjectionExample.packet", [alpha]) in
      let typed = Kernel.make_constant_at_type (Theory.signature theory)
          ((match original with Kernel.Constant (symbol, _) -> symbol.name | _ -> assert false),
           Syntax.make_function_type (pair_type, result)) in
      let receipt = Option.get (chosen (Source_normalisation.default_projection catalog typed)) in
      check "actual nested instance preserved" (Kernel.term_equal typed (Source_normalisation.entry receipt).constant));
  run "bind retained receipt to its actual source and evidence" (fun () ->
      let receipt = Option.get (projection "ProjectionExample.payload") in
      check "different selector refused" (Result.is_error (Source_normalisation.validate catalog
          ~constant:(constant theory "ProjectionExample.marker") receipt));
      let unavailable = Source_normalisation.create ~contexts:[] base in
      check "unavailable source and facts refused" (Result.is_error (Source_normalisation.validate unavailable
          ~constant:(constant theory "ProjectionExample.payload") receipt));
      let foreign = success (check_document base {|theory ProjectionExample where
data bit = Low | High
structure packet α = payload : α, marker : bit
|}) in
      let foreign_catalog = Source_normalisation.create ~contexts:[theory] foreign.theory in
      check "same printed name has no identity authority" (Result.is_error
          (Source_normalisation.validate foreign_catalog ~constant:(constant foreign.theory "ProjectionExample.payload") receipt)));
  run "admit retained evidence only at its actual checked world" (fun () ->
      let facts = List.concat_map (fun name ->
          (Theory.fact theory (Ident.of_string ("ProjectionExample." ^ name))).theorems)
        ["indirect.def"; "packet.simps"] in
      let statement = Theory.parse_term theory
          "∀value : α. ∀tag : bit. indirect (mk_packet value tag) = value" in
      let theorem = Tactics.prove ~bound:World.choice statement (Simp.simp_tactic (Simp.addsimps Simp.basic_ss facts) [])
          |> Kernel.lift (World.classical) in
      check "retained theorem really requires C" (at World.classical theorem && closed_constructive theorem = false);
      let extended = Theory.publish theory (Ident.of_string "ProjectionExample.classical_projection") [theorem] in
      let higher = Source_normalisation.create ~world:World.classical ~contexts:[] extended
      and lower = Source_normalisation.create ~contexts:[] extended in
      let source = constant extended "ProjectionExample.indirect" in
      let receipt = Option.get (chosen (Source_normalisation.default_projection higher source)) in
      check "higher-world receipt validates at C" (Result.is_ok (Source_normalisation.validate higher ~constant:source receipt));
      check "higher-world law is not selected at I"
        (Option.is_none (chosen (Source_normalisation.default_projection lower source)));
      check "higher-world receipt is refused at I" (Result.is_error (Source_normalisation.validate lower ~constant:source receipt)));
  run "charge catalog construction to the shared allowance" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "resource exhaustion remains distinct" (try
          ignore (Source_normalisation.create ~control ~contexts:[] theory); false
        with Search_control.Resource_limit _ -> true));
  let module Constructors = Source_constructor_specialisation in
  let constructor_catalog ?implementations theory = Constructors.create ?implementations
      ~mappings:Mapping.empty ~contexts:[] theory in
  let constructor_catalog = constructor_catalog theory in
  let specialise name = chosen (Constructors.specialise constructor_catalog
      (constant theory ("ProjectionExample." ^ name))) in
  run "constructor instances retain actual coverage and empty field quantifiers" (fun () ->
      List.iter (fun (name, count) ->
          let receipt = Option.get (specialise name) in
          check (name ^ " constructor coverage") (List.length receipt.branches = count);
          check (name ^ " closed checked branches")
            (List.for_all (fun branch -> closed_constructive branch.Constructors.equation) receipt.branches);
          check (name ^ " actual cases theorem") (closed_constructive receipt.cases);
          check (name ^ " exact original revalidates")
            (Result.is_ok (Constructors.validate constructor_catalog receipt));
          ignore (chosen (Equation_bundle.presentation (Theory.syntax theory) receipt.entry)))
        ["keep", 2; "bit_keep", 2; "chain_keep", 2];
      let receipt = Option.get (specialise "keep") in
      check "possibly empty alpha fields remain universally quantified"
        (List.for_all (fun branch -> List.length branch.Constructors.fields = 1
             && Syntax.is_forall (Kernel.conclusion branch.equation)) receipt.branches);
      let receipt = Option.get (specialise "chain_keep") in
      check "nullary branch has no fabricated inhabitant"
        (List.exists (fun branch -> branch.Constructors.fields = []
             && not (Syntax.is_forall (Kernel.conclusion branch.equation))) receipt.branches));
  run "point-free constructor instances retain the exact eta bridge without unfolding" (fun () ->
      let receipt = Option.get (specialise "packet_alias") in
      let eta = Option.get receipt.eta in
      check "eta retains raw selected theorem"
        (List.for_all2 (fun first second -> Syntax.compare_thm first second = 0)
           receipt.original.equations (Option.get (Source_normalisation.original eta)).equations);
      let branch = List.hd receipt.branches in
      let _, equation = Logic.specialise_all_variables [] branch.equation in
      check "projection remains an actual call, not an unrecorded reduction"
        (match fst (Syntax.strip_applications (Syntax.right_side (Kernel.conclusion equation))) with
         | Kernel.Constant _ as head -> Kernel.term_equal head (constant theory "ProjectionExample.payload")
         | _ -> false);
      check "supplied exact bridge accepted" (match chosen (Constructors.specialise constructor_catalog ~eta receipt.original.constant) with
        | Some current -> Result.is_ok (Constructors.validate constructor_catalog current) | None -> false);
      let original = receipt.original in
      let changed_origin = {original.origin with label = "unbound caller provenance"} in
      let changed = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:original.equations ~origin:changed_origin) in
      let changed = Option.get (chosen (Source_normalisation.eta_expand_alias catalog changed)) in
      check "same theorem with unbound original provenance refused"
        (Result.is_error (Constructors.specialise constructor_catalog ~eta:changed original.constant));
      check "another actual source bridge refused"
        (Result.is_error (Constructors.specialise constructor_catalog ~eta (constant theory "ProjectionExample.keep_alias"))));
  run "constructor instances preserve nested nominal datatype parameters without capture" (fun () ->
      let signature = Theory.signature theory in
      let input, _ = Syntax.destruct_function_type (Kernel.type_of (constant theory "ProjectionExample.keep")) in
      let alpha = List.hd (snd (Syntax.destruct_type input)) in
      let packet = Kernel.make_type signature ("ProjectionExample.packet", [alpha]) in
      let nested = Kernel.make_type signature ("ProjectionExample.alternatives", [packet]) in
      let source = Kernel.make_constant_at_type signature ("ProjectionExample.keep", Syntax.make_function_type (nested, nested)) in
      let receipt = Option.get (chosen (Constructors.specialise constructor_catalog source)) in
      check "exact instantiated root retained" (Kernel.term_equal receipt.entry.constant source);
      check "every field retains the caller's nested parameter"
        (List.for_all (fun branch -> match branch.Constructors.fields with
           | [field] -> Kernel.type_equal (Kernel.type_of field) packet
           | _ -> false) receipt.branches);
      check "nested instance revalidates" (Result.is_ok (Constructors.validate constructor_catalog receipt)));
  run "constructor evidence cannot cross from classical to constructive world" (fun () ->
      let higher, source = Theory.run theory (fun environment ->
          let body = constant theory "ProjectionExample.keep" in
          let name = Kernel.make_variable ("ProjectionExample.classical_keep", Kernel.type_of body) in
          let definition = Environment.declare environment (fun signature ->
              Kernel.new_basic_definition signature (Syntax.make_equation (name, body))) in
          let source = Syntax.left_side (Kernel.conclusion definition) in
          let input, _ = Syntax.destruct_function_type (Kernel.type_of source) in
          let value = Kernel.make_variable ("value", input) in
          let theorem = Conversion.apply_to_theorem definition value |> Logic.generalise value
              |> Kernel.lift (World.classical) in
          let entry = chosen (Equation_bundle.entry (Environment.signature environment) ~constant:source
              ~equations:[theorem] ~origin:{Equation_bundle.label = "classical default equations"; source = None}) in
          let presentation = chosen (Equation_bundle.presentation (Environment.syntax environment) entry) in
          Environment.register_code environment (Code_registry.make (Environment.signature environment)
              ~presentation ~equations:theorem ~kind:Code_registry.Plain ~witnesses:[]);
          source) in
      let classical = Constructors.create ~world:World.classical ~mappings:Mapping.empty ~contexts:[] higher in
      let constructive = Constructors.create ~mappings:Mapping.empty ~contexts:[] higher in
      let receipt = Option.get (chosen (Constructors.specialise classical source)) in
      check "actual default branches retain C"
        (List.for_all (fun branch -> at World.classical branch.Constructors.equation) receipt.branches);
      let diagnostic = Constructors.json receipt in
      check "diagnostics distinguish source equation worlds from constructor coverage"
        (J.member "coverageWorld" diagnostic = J.String "I"
         && J.member "equationWorlds" (J.member "originalSelection" diagnostic) = J.Array [J.String "C"]
         && match J.member "branches" diagnostic with J.Array branches ->
              List.for_all (fun branch -> J.member "world" branch = J.String "C") branches | _ -> false);
      check "original C evidence cannot be selected at I"
        (Result.is_error (Constructors.specialise constructive source));
      check "C receipt cannot be revalidated at I"
        (Result.is_error (Constructors.validate constructive receipt)));
  run "constructor foundation preserves unsupported fragments and explicit choices" (fun () ->
      List.iter (fun name -> check name (Option.is_none (specialise name))) ["binary_keep"; "callback"; "callback_box_keep"];
      let receipt = Option.get (specialise "keep") in
      let bundle = chosen (Equation_bundle.make ~name:"explicit-constructor-law" [receipt.entry]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let explicit = Constructors.create ~implementations ~mappings:Mapping.empty ~contexts:[] theory in
      check "explicit selection remains untouched"
        (chosen (Constructors.specialise explicit receipt.original.constant) = None);
      check "old default receipt does not validate under explicit selection"
        (Result.is_error (Constructors.validate explicit receipt));
      let unavailable = Constructors.create ~mappings:Mapping.empty ~contexts:[] base in
      check "foreign signature cannot reuse source/cases evidence"
        (Result.is_error (Constructors.validate unavailable receipt));
      check "missing executable source remains a diagnosed failure"
        (Result.is_error (Constructors.specialise constructor_catalog (constant theory "ProjectionExample.absent"))));
  run "generic mappings protect actual operations and source type instances" (fun () ->
      let contract = {Mapping.label = "test mapping"; statement = "external test obligation"; source = None} in
      let source = constant theory "ProjectionExample.payload" in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source
          ~target:["foreign_payload"] ~kind:Mapping.Function ~contract) in
      let mappings = chosen (Mapping.make ~operations:[operation] ~representations:[]) in
      let guarded = Constructors.create ~mappings ~contexts:[] theory in
      check "mapped helper remains opaque before any body evaluation"
        (chosen (Constructors.specialise guarded (constant theory "ProjectionExample.packet_alias")) = None);
      let receipt = Option.get (specialise "packet_alias") in
      check "receipt cannot cross a newly protected operation boundary"
        (Result.is_error (Constructors.validate guarded receipt));
      let datatype = fst (Syntax.destruct_function_type (Kernel.type_of (constant theory "ProjectionExample.keep"))) in
      let representation = chosen (Mapping.external_representation (Theory.signature theory) ~source_type:datatype
          ~target:["Foreign"] ~codecs:{Mapping.to_native = ["encode"]; from_native = ["decode"]; constant_safe = false} ~contract) in
      let mappings = chosen (Mapping.make ~operations:[] ~representations:[representation]) in
      let ordinary = Constructors.create ~mappings ~contexts:[] theory in
      check "external ABI conversion preserves ordinary source constructor specialisation"
        (Option.is_some (chosen (Constructors.specialise ordinary (constant theory "ProjectionExample.keep"))));
      let opaque = Mapping_entry.provider ~name:"external-representation"
          ~subject:(fun ty -> Mapping_entry.Representation ty) ~validate:(fun _ _ -> Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> {Mapping_entry.types=[];terms=[]}) in
      let mappings = chosen (Mapping.make_entries [Mapping_entry.pack opaque datatype]) in
      let guarded = Constructors.create ~mappings ~contexts:[] theory in
      check "mapped actual datatype is not enumerated"
        (chosen (Constructors.specialise guarded (constant theory "ProjectionExample.keep")) = None);
      let nested = Kernel.make_type (Theory.signature theory) ("ProjectionExample.alternatives", [datatype]) in
      let nested_source = Kernel.make_constant_at_type (Theory.signature theory)
          ("ProjectionExample.keep", Syntax.make_function_type (nested, nested)) in
      check "generic protection also covers nested exact type instances"
        (chosen (Constructors.specialise guarded nested_source) = None);
      check "unrelated actual datatype still specializes"
        (Option.is_some (chosen (Constructors.specialise guarded (constant theory "ProjectionExample.bit_keep")))));
  run "constructor diagnostics preserve actual identities and source-only provenance" (fun () ->
      let receipt = Option.get (specialise "packet_alias") in
      let control = Search_control.start Search_control.default in
      let diagnostic = Constructors.json ~control receipt in
      check "shared request is charged" (Search_control.used control > 0);
      check "actual typed source is reported"
        (J.member "source" diagnostic = Symbol_reference.json receipt.original.constant);
      let selection = J.member "originalSelection" diagnostic in
      check "original selection origin is retained without invented ranges"
        (J.member "label" (J.member "origin" selection) = J.String receipt.original.origin.label
         && J.member "location" (J.member "origin" selection) =
            Option.fold ~none:J.Null ~some:Problem.location_json receipt.original.origin.source);
      check "actual retained declaring context is reported"
        (J.member "retainedTheory" selection = J.String (Theory_name.to_string (Theory.name (Option.get receipt.original.context))));
      check "eta provenance is preserved"
        (J.member "eta" diagnostic = Source_normalisation.json (Option.get receipt.eta));
      check "constructor field types use the actual instantiated metadata"
        (match J.member "branches" diagnostic, receipt.branches with
         | J.Array [branch], [actual] -> J.member "constructor" branch = Symbol_reference.json actual.constructor
              && J.member "fieldTypes" branch = J.Array (List.map (fun field ->
                   J.String (Symbol_reference.type_text (Kernel.type_of field))) actual.fields)
         | _ -> false);
      check "no execution or target certification is claimed"
        (J.member "evidenceScope" diagnostic = J.String "source-equations"
         && List.for_all (fun field -> J.member field diagnostic = J.Bool false)
              ["executionCertified"; "nativeCertified"; "byteCertified"]);
      let saturated = Option.get (specialise "keep") in
      check "saturated equation has no fabricated eta provenance"
        (J.member "eta" (Constructors.json saturated) = J.Null);
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "diagnostic exhaustion remains a resource failure" (try
          ignore (Constructors.json ~control:limited receipt); false
        with Search_control.Resource_limit _ -> true);
      let location = Source.whole (Source.make ~uri:("memory:///" ^ String.make 1_048_576 'x') ~version:0 "source") in
      let relocated = Theory.map_origins (fun _ -> location) theory in
      let relocated_catalog = Constructors.create ~mappings:Mapping.empty ~contexts:[] relocated in
      let relocated = Option.get (chosen (Constructors.specialise relocated_catalog receipt.original.constant)) in
      check "large diagnostic test retains an actual provided source range"
        (Option.is_some relocated.original.origin.source);
      check "oversized retained source metadata hits the string bound" (try
          ignore (Constructors.json relocated); false with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "diagnostic cancellation propagates" (try
          ignore (Constructors.json ~control receipt); false with Search_control.Cancelled -> true));
  run "constructor branch expansion shares cancellation and work control" (fun () ->
      let cancelled = ref false in
      let control = Search_control.worker ~every_step:true (Search_control.start {Search_control.default with max_steps = 1000000})
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let catalog = Constructors.create ~control ~mappings:Mapping.empty ~contexts:[] theory in
      cancelled := true;
      check "cancellation remains distinct" (try
          ignore (Constructors.specialise catalog (constant theory "ProjectionExample.keep")); false
        with Search_control.Cancelled -> true);
      let control = Search_control.start Search_control.default in
      ignore (Constructors.create ~control ~mappings:Mapping.empty ~contexts:[] theory);
      let consumed = Search_control.used control in
      let limited = Search_control.start {Search_control.default with max_steps = consumed + 2} in
      let catalog = Constructors.create ~control:limited ~mappings:Mapping.empty ~contexts:[] theory in
      check "branch work cannot silently recover from exhaustion" (try
          ignore (Constructors.specialise catalog (constant theory "ProjectionExample.keep")); false
        with Search_control.Resource_limit _ -> true));
  finish ()
