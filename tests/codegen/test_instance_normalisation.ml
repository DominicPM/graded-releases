(** Instance dispatch rewrites checked computations, never implementation bodies. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let base = Numeral_prelude.fresh ()
let fixture = {|theory InstanceNormalisation where
data bit = Low | High
data cold = Frozen
def helper : bit → bit where helper value = value
class action α where transform : α → α
instance action bit where
  def transform : bit → bit where transform value = helper value
by truth
data box α = Box α
instance action α ⇒ action (box α) where
  fun transform : box α → box α where
    transform (Box value) = Box (InstanceNormalisation.transform value)
by truth
class action α ⇒ marked α where mark : α → α
instance marked bit where
  def mark : bit → bit where mark value = value
by truth
instance action (Prelude.Product.product α β) where
  def transform : Prelude.Product.product α β → Prelude.Product.product α β where transform value = value
by truth
def concrete : bit → bit where concrete value = transform value
def named_action : bit → bit where named_action = transform
lemma concrete_identity:
  shows concrete value = value
by (simp add: concrete.def action_bit.unfoldings helper.def)
def conditional : box bit → box bit where conditional value = transform value
def unresolved : action α ⇒ α → α where unresolved value = transform value
def callback_helper : action α ⇒ (α → α) → α → α where callback_helper operation value = operation (transform value)
def nested : Prelude.Product.product (Prelude.Product.product α β) γ → Prelude.Product.product (Prelude.Product.product α β) γ where
  nested value = transform value
|}
let theory = (success (check_document base fixture)).theory
let catalog = Source_normalisation.create ~contexts:[] theory
let selected name =
  let constant = Kernel.make_constant (Theory.signature theory) ("InstanceNormalisation." ^ name, []) in
  let identity = match constant with Kernel.Constant (identity, _) -> identity | _ -> assert false in
  let entry = Option.get (Code_registry.find (Theory.environment theory).code identity) in
  chosen (Equation_bundle.entry (Theory.signature theory) ~constant ~equations:[entry.equations]
      ~origin:{Equation_bundle.label = "selected " ^ name; source = None})
let body (entry : Equation_bundle.entry) =
  let theorem = Logic.specialise_all (List.hd entry.Equation_bundle.equations) in
  Syntax.right_side (Kernel.conclusion theorem)
let () =
  run "original source selection preserves explicit cycles and declared constraints" (fun () ->
      let default = Source_selection.create ~contexts:[] theory in
      let original = selected "concrete" in
      let receipt = chosen (Source_selection.resolve default original.constant) in
      check "raw declaration equations retained" (List.equal (fun first second -> Syntax.compare_thm first second = 0)
          original.equations receipt.equations);
      check "original selection revalidates" (Result.is_ok (Source_selection.validate default receipt));
      let generic = chosen (Source_selection.resolve default (selected "unresolved").constant) in
      check "declared class constraints retained"
        (generic.dictionary_classes = [Ident.of_string "InstanceNormalisation.action"]);
      let origin = {Equation_bundle.label = "explicit reflexive choice"; source = None} in
      let cyclic = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:[Kernel.reflexivity ~context:(Kernel.Context.of_terms []) original.constant] ~origin) in
      let bundle = chosen (Equation_bundle.make ~name:"reflexive-choice" [cyclic]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let selected = Source_selection.create ~implementations ~contexts:[] theory in
      let chosen_source = chosen (Source_selection.resolve selected original.constant) in
      check "explicit f=f is not replaced by declaration equations"
        (Option.is_some chosen_source.implementation && List.equal (fun first second -> Syntax.compare_thm first second = 0)
           cyclic.equations chosen_source.equations);
      check "a changed original choice invalidates the receipt" (Result.is_error (Source_selection.validate selected receipt));
      let higher_entry = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:(List.map (Kernel.lift (World.classical)) original.equations) ~origin) in
      let higher_bundle = chosen (Equation_bundle.make ~name:"classical-choice" [higher_entry]) in
      let implementations = chosen (Equation_bundle.select [higher_bundle]) in
      check "original choice cannot exceed the selected world" (Result.is_error
          (Source_selection.resolve (Source_selection.create ~implementations ~contexts:[] theory) original.constant));
      let higher = Source_selection.create ~world:World.classical ~implementations ~contexts:[] theory in
      check "original higher-world choice is admitted at C"
        (Result.is_ok (Source_selection.resolve higher original.constant)));
  run "functional original queries retain exact choices rather than final normalisation" (fun () ->
      let plan ?(implementations = Equation_bundle.empty) () =
        Plan.build ~implementations ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory]
          theory ["InstanceNormalisation.concrete"] in
      let request = Plan.functional_selection (plan ()) in
      let query = Option.get (Functional_program.original_selection theory request) in
      let original = selected "concrete" in
      let retained = chosen (query original.constant) in
      check "provider returns original class dispatch equations"
        (List.equal (fun first last -> Syntax.compare_thm first last = 0) retained.equations original.equations);
      check "unselected actual symbols have no fallback provider implementation"
        (Result.is_error (query (selected "unresolved").constant));
      let manual = Functional_program.request ~roots:[] ~symbols:[] ~problems:[] in
      check "legacy manual requests leave case recovery disabled"
        (Option.is_none (Functional_program.original_selection theory manual));
      let cyclic = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:[Kernel.reflexivity ~context:(Kernel.Context.of_terms []) original.constant] ~origin:original.origin) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"self" [cyclic])]) in
      let mismatched = Functional_program.symbol ~admission:Admitted ~constructor:false ~context:theory
          ~implementation:("self", original.origin) ~equations:cyclic.equations ~problems:[] original.constant in
      let request_mismatch = Functional_program.request_with_contexts ~contexts:[theory] ~roots:[original.constant]
          ~symbols:[mismatched] ~problems:[]
        |> Functional_program.with_original_selection ~implementations:Equation_bundle.empty in
      check "an admitted flag cannot replace the retained original choice"
        (Result.is_error ((Option.get (Functional_program.original_selection theory request_mismatch)) original.constant));
      let projection = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory]
          theory ["Prelude.Product.fst"] in
      if not (Plan.successful projection) then failwith (Plan.text projection);
      let node = List.find (fun (node : Plan.symbol) -> not node.constructor) projection.symbols in
      check "projection fixture uses only derived source evidence"
        (Option.is_none (Source_normalisation.original (Option.get node.normalisation)));
      let projection_query = Option.get (Functional_program.original_selection theory (Plan.functional_selection projection)) in
      check "derived-only projections cannot masquerade as original case selections"
        (Result.is_error (projection_query node.constant));
      let selected_request = Plan.functional_selection (plan ~implementations ()) in
      let query = Option.get (Functional_program.original_selection theory selected_request) in
      check "explicit self equations remain the original selected case input"
        (List.equal (fun first last -> Syntax.compare_thm first last = 0) (chosen (query original.constant)).equations cyclic.equations);
      let elevated = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:(List.map (Kernel.lift (World.classical)) original.equations) ~origin:original.origin) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"higher" [elevated])]) in
      let higher = Plan.build ~world:World.classical ~implementations ~registry:Backend.defaults
          ~profile:Compatibility.ocaml.id ~contexts:[theory] theory ["InstanceNormalisation.concrete"] in
      let query = Option.get (Functional_program.original_selection theory (Plan.functional_selection higher)) in
      check "provider rebuilds world admission instead of trusting its original plan"
        (Result.is_error (query original.constant));
      let foreign = (success (check_document base fixture)).theory in
      let query = Option.get (Functional_program.original_selection foreign request) in
      check "provider rechecks actual nominal admission" (Result.is_error (query original.constant));
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let query = Option.get (Functional_program.original_selection ~control theory request) in
      cancelled := true;
      check "original queries propagate shared request cancellation" (try ignore (query original.constant); false
        with Control_exception.Cancelled -> true));
  run "dictionary helper specialisation is only checked original argument substitution" (fun () ->
      let signature = Theory.signature theory in
      let bit = Kernel.make_type signature ("InstanceNormalisation.bit", []) in
      let dictionary = Kernel.make_constant signature ("InstanceNormalisation.action_bit", []) in
      let arrow = Syntax.make_function_type in
      let helper = Kernel.make_constant_at_type signature ("InstanceNormalisation.unresolved",
          arrow (Kernel.type_of dictionary, arrow (bit, bit))) in
      let call = Kernel.make_application (helper, dictionary) in
      let catalog = Source_specialisation.create ~contexts:[] theory in
      let receipt = chosen (Source_specialisation.specialise catalog call) in
      check "the exact closed source call and original helper choice are retained"
        (Kernel.term_equal (Source_specialisation.call receipt) call
         && Kernel.term_equal (Source_specialisation.source receipt).constant helper);
      check "specialised equation is closed and constructive"
        (List.for_all closed_constructive (Source_specialisation.entry receipt).equations);
      check "dictionary registration and original selected equation are revalidated"
        (List.length (Source_specialisation.dictionaries receipt) = 1
         && Result.is_ok (Source_specialisation.validate catalog receipt));
      let equation = Logic.specialise_all (List.hd (Source_specialisation.entry receipt).equations) in
      let _, args = Syntax.strip_applications (Syntax.left_side (Kernel.conclusion equation)) in
      check "only the declared prefix is replaced by the actual dictionary"
        (List.length args = 2 && Kernel.term_equal (List.hd args) dictionary);
      let operation, _ = Syntax.strip_applications (Syntax.right_side (Kernel.conclusion equation)) in
      check "this receipt performs no method dispatch or implementation unfolding"
        (match operation with Kernel.Constant (symbol, _) -> symbol.name = "InstanceNormalisation.transform" | _ -> false);
      let open_dictionary = Kernel.make_variable ("dictionary", Kernel.type_of dictionary) in
      check "open dictionaries are not specialised" (Result.is_error
        (Source_specialisation.specialise catalog (Kernel.make_application (helper, open_dictionary))));
      check "ordinary value parameters are not partial-evaluated" (Result.is_error
        (Source_specialisation.specialise catalog (selected "helper").constant));
      let callback = Kernel.make_constant_at_type signature ("InstanceNormalisation.callback_helper",
          arrow (Kernel.type_of dictionary, arrow (arrow (bit, bit), arrow (bit, bit)))) in
      let callback_receipt = chosen (Source_specialisation.specialise catalog (Kernel.make_application (callback, dictionary))) in
      check "saturated callable helper retains its source and dictionary evidence"
        (Kernel.term_equal (Source_specialisation.source callback_receipt).constant callback
         && Result.is_ok (Source_specialisation.validate catalog callback_receipt));
      let variable = Kernel.make_variable ("value", bit) in
      let applied = Syntax.make_applications (helper, [open_dictionary; variable]) in
      let self = Logic.generalise_list [open_dictionary; variable] (Conversion.reflexive applied) in
      let origin = {Equation_bundle.label = "selected recursive helper"; source = None} in
      let entry = chosen (Equation_bundle.entry signature ~constant:helper ~equations:[self] ~origin) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"self-helper" [entry])]) in
      let recursive = Source_specialisation.create ~implementations ~contexts:[] theory in
      check "explicit self equations cannot be rescued by default helper equations"
        (Result.is_error (Source_specialisation.specialise recursive call));
      let original = Source_specialisation.source receipt in
      let selected equations = chosen (Equation_bundle.entry signature ~constant:helper ~equations ~origin)
        |> fun entry -> chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"chosen-helper" [entry])]) in
      let ghost = Kernel.make_variable ("ghost", Kernel.make_type_variable "Empty") in
      let extra = selected (List.map (Logic.generalise ghost) original.equations) in
      check "vacuous helper binders cannot lose an empty-type obligation" (Result.is_error
        (Source_specialisation.specialise (Source_specialisation.create ~implementations:extra ~contexts:[] theory) call));
      let higher = selected (List.map (Kernel.lift (World.classical)) original.equations) in
      let elevated = chosen (Source_specialisation.specialise
          (Source_specialisation.create ~world:World.classical ~implementations:higher ~contexts:[] theory) call) in
      check "specialised proof retains its actual higher world"
        (List.for_all (fun theorem -> not (World.leq (Kernel.grade theorem) World.intuitionistic))
          (Source_specialisation.entry elevated).equations);
      check "a higher-world specialised receipt is refused at the lower world" (Result.is_error
        (Source_specialisation.validate (Source_specialisation.create ~implementations:higher ~contexts:[] theory) elevated));
      let foreign = (success (check_document base fixture)).theory in
      check "a retained receipt cannot move to another nominal signature"
        (Result.is_error (Source_specialisation.validate (Source_specialisation.create ~contexts:[] foreign) receipt));
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let controlled = Source_specialisation.create ~control ~contexts:[] theory in
      cancelled := true;
      check "helper specialisation propagates shared request cancellation" (try
          ignore (Source_specialisation.specialise controlled call); false with Control_exception.Cancelled -> true));
  run "closed dictionary admission uses actual registration and full saturation" (fun () ->
      let catalog = Source_dictionary.create ~contexts:[] theory in
      let instance name = List.find (fun (entry : Theory.instance_reduction) ->
          Ident.to_string entry.instance_name = "InstanceNormalisation." ^ name) (Theory.instance_reductions theory) in
      let bit = (instance "action_bit").instance_constant and box = (instance "action_box").instance_constant in
      let input, _ = Syntax.destruct_function_type (Kernel.type_of box) in
      let box = Kernel.instantiate (Syntax.type_match input (Kernel.type_of bit) []) box in
      let nested = Kernel.make_application (box, bit) in
      let receipt = chosen (Source_dictionary.admit catalog nested) in
      check "actual nested value and both registrations retained"
        (Kernel.term_equal nested (Source_dictionary.value receipt) && List.length (Source_dictionary.instances receipt) = 2);
      check "nested registration revalidates" (Result.is_ok (Source_dictionary.validate catalog receipt));
      List.iter (fun value -> check "unregistered, unsaturated and open values refused"
          (Result.is_error (Source_dictionary.admit catalog value)))
        [box; (selected "helper").constant; Kernel.make_variable ("dictionary", Kernel.type_of bit)];
      let name = Ident.of_string "InstanceNormalisation.dictionary_alias" in
      let specification = {Definition_spec.name; signature = Kernel.type_of bit; context = [];
          clauses = [{Definition_spec.quantified = []; arguments = []; body = bit}]} in
      let aliased, _ = Theory.apply theory (Command.Definition {spec = specification; oracle = false}) in
      check "a checked equal-valued alias is not a registered instance" (Result.is_error
          (Source_dictionary.admit (Source_dictionary.create ~contexts:[] aliased)
             (Kernel.make_constant (Theory.signature aliased) (Ident.to_string name, []))));
      let foreign = (success (check_document base fixture)).theory in
      check "same spelling in a foreign signature is refused" (Result.is_error
          (Source_dictionary.admit (Source_dictionary.create ~contexts:[theory] foreign) bit));
      check "original selection also rejects a foreign nominal declaration" (Result.is_error
          (Source_selection.resolve (Source_selection.create ~contexts:[theory] foreign) (selected "helper").constant));
      let middle = Theory.import ~name:(Theory_name.of_string "DictionaryMiddle") base [theory] in
      let overlay = Theory.import ~name:(Theory_name.of_string "DictionaryOverlay") base [middle] in
      check "private registration must be retained explicitly" (Result.is_error
          (Source_dictionary.validate (Source_dictionary.create ~contexts:[] overlay) receipt));
      check "retained private registration remains usable" (Result.is_ok
          (Source_dictionary.validate (Source_dictionary.create ~contexts:[theory] overlay) receipt));
      let selected_source = chosen (Source_selection.resolve (Source_selection.create ~contexts:[theory] overlay) (selected "helper").constant) in
      check "private original selection requires its retained declaring context" (Result.is_error
          (Source_selection.validate (Source_selection.create ~contexts:[] overlay) selected_source)));
  run "actual higher-world instance dictionaries are not admitted below their world" (fun () ->
      let class_ = Theory.type_class theory (Ident.of_string "InstanceNormalisation.action") in
      let head = Kernel.make_type (Theory.signature theory) ("InstanceNormalisation.cold", []) in
      let variable = Kernel.make_variable ("value", head) in
      let specification = {Instance_spec.name = Ident.of_string "InstanceNormalisation.action_cold";
          type_class = class_.name; head; context = []; superclasses = [];
          methods = [{Instance_spec.name = (List.hd class_.methods).name; value = Kernel.make_abstraction (variable, variable)}]} in
      let higher, _ = Theory.apply theory (Command.Instance (specification, Kernel.lift (World.classical) Logic.truth)) in
      let value = Kernel.make_constant (Theory.signature higher) ("InstanceNormalisation.action_cold", []) in
      check "actual instance value really requires C" (not (World.leq (Kernel.term_support value) (World.intuitionistic)));
      let receipt = chosen (Source_dictionary.admit (Source_dictionary.create ~world:World.classical ~contexts:[] higher) value) in
      check "retained higher-world instance is refused at I" (Result.is_error
          (Source_dictionary.validate (Source_dictionary.create ~contexts:[] higher) receipt)));
  run "dictionary admission shares cancellation and resource allowances" (fun () ->
      let cancelled = ref false in
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let catalog = Source_dictionary.create ~control ~contexts:[] theory in
      cancelled := true;
      check "cancellation remains distinct" (try ignore (Source_dictionary.admit catalog (selected "helper").constant); false
          with Control_exception.Cancelled -> true);
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "catalogue construction is charged" (try ignore (Source_dictionary.create ~control ~contexts:[] theory); false
          with Search_control.Resource_limit _ -> true));
  run "dispatch and alias eta compose into one independently checked receipt" (fun () ->
      let original = selected "named_action" in
      let dispatched = Option.get (chosen (Source_normalisation.rewrite_entry catalog original)) in
      let receipt = Option.get (chosen (Source_normalisation.eta_expand_after_dispatch catalog dispatched)) in
      let entry = Source_normalisation.entry receipt in
      check "original choice retained instead of an intermediate alias" (match Source_normalisation.original receipt with
          | Some retained -> List.for_all2 (fun first second -> Syntax.compare_thm first second = 0) retained.equations original.equations
          | None -> false);
      check "canonical computation evidence retained" (Source_normalisation.instance_evidence receipt <> []);
      check "composed receipt binds the final equations" (Result.is_ok (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:entry.equations ~implementation:None receipt));
      check "original unsaturated equations cannot replace the final equations" (Result.is_error (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:original.equations ~implementation:None receipt));
      let presentation = chosen (Equation_bundle.presentation (Theory.syntax theory) entry) in
      let recovered = chosen (Functional_lower.compile ~presentation ~equations:entry.equations theory entry.constant) in
      check "composed source correspondence is independently proved" (closed_constructive recovered.correspondence);
      let explicit = Option.get (chosen (Source_normalisation.rewrite_entry catalog
          ~implementation:("chosen-alias", original.origin) original)) in
      check "explicit selection prevents eta composition"
        (chosen (Source_normalisation.eta_expand_after_dispatch catalog explicit) = None));
  run "automatic dispatch retains explicit selection and independent source proof" (fun () ->
      let root = "InstanceNormalisation.concrete" in
      let compile implementations =
        let plan = Plan.build ~implementations ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory [root] in
        if not (Plan.successful plan) then failwith (Plan.text plan);
        let source = (selected "concrete").constant in
        let node = List.find (fun (node : Plan.symbol) -> Kernel.term_equal node.constant source) plan.symbols in
        let program = Functional_program.build theory (Plan.functional_selection plan) in
        check "selected source program succeeds" (Functional_program.successful program);
        check "selected execution revalidates" (Result.is_ok (Functional_program.validate_execution program));
        node in
      let default = compile Equation_bundle.empty in
      check "default source is normalised" (Option.is_some default.normalisation && Option.is_none default.implementation);
      let explicit = chosen (Equation_bundle.make ~name:"original-choice" [selected "concrete"])
          |> fun bundle -> compile (chosen (Equation_bundle.select [bundle])) in
      check "explicit choice and dispatch provenance coexist" (Option.is_some explicit.normalisation && Option.is_some explicit.implementation);
      let original = selected "concrete" in
      let optimized = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant
          ~equations:(Theory.fact theory (Ident.of_string "InstanceNormalisation.concrete_identity")).theorems
          ~origin:{Equation_bundle.label = "explicit identity implementation"; source = None}) in
      let selected = chosen (Equation_bundle.make ~name:"identity-choice" [optimized])
          |> fun bundle -> compile (chosen (Equation_bundle.select [bundle])) in
      check "class-free explicit code never falls back to declaration dispatch"
        (Option.is_some selected.implementation && Option.is_none selected.normalisation && selected.dependencies = []));
  run "dispatch exposes the supplied implementation without unfolding its body" (fun () ->
      let original = selected "concrete" in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry catalog original)) in
      let entry = Source_normalisation.entry receipt in
      let implementation, _ = Syntax.strip_applications (body entry) in
      check "actual registered implementation remains a dependency" (match implementation with
          | Kernel.Constant (identity, _) -> String.equal identity.name "InstanceNormalisation.action_bit.transform"
          | _ -> false);
      check "original source equations retained" (match Source_normalisation.original receipt with
          | Some retained -> List.for_all2 (fun first second -> Syntax.compare_thm first second = 0) retained.equations original.equations
          | None -> false);
      let presentation = chosen (Equation_bundle.presentation (Theory.syntax theory) entry) in
      let recovered = chosen (Functional_lower.compile ~presentation ~equations:entry.equations theory entry.constant) in
      check "derived source correspondence is independently proved" (closed_constructive recovered.correspondence);
      check "source receipt validates" (Result.is_ok (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:entry.equations ~implementation:None receipt));
      check "only the reached canonical method rule is retained" (List.length (Source_normalisation.instance_evidence receipt) = 1));
  run "freshen polymorphic instance equations against nested source parameters" (fun () ->
      let entry = selected "nested" in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry catalog entry)) in
      check "actual nested source type preserved" (Kernel.term_equal (Source_normalisation.entry receipt).constant entry.constant);
      check "closed derived equations" (List.for_all closed_constructive (Source_normalisation.entry receipt).equations));
  run "conditional instances preserve actual quantified dictionary arguments" (fun () ->
      let original = selected "conditional" in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry catalog original)) in
      let step = List.hd (Source_normalisation.instance_evidence receipt) in
      let variables, _ = Logic.specialise_all_variables [] step.theorem in
      check "canonical rule really has a dictionary parameter" (List.length variables = 1);
      let implementation, arguments = Syntax.strip_applications (body (Source_normalisation.entry receipt)) in
      check "conditional implementation retains its actual dictionary" (match implementation, arguments with
          | Kernel.Constant (identity, _), dictionary :: _ ->
              String.equal identity.name "InstanceNormalisation.action_box.transform"
              && (match dictionary with Kernel.Constant (identity, _) -> String.equal identity.name "InstanceNormalisation.action_bit" | _ -> false)
          | _ -> false);
      let entry = Source_normalisation.entry receipt in
      let presentation = chosen (Equation_bundle.presentation (Theory.syntax theory) entry) in
      let recovered = chosen (Functional_lower.compile ~presentation ~equations:entry.equations theory entry.constant) in
      check "conditional source correspondence is independently proved" (closed_constructive recovered.correspondence));
  run "superclass computations precede methods and normalise actual superclass projections" (fun () ->
      let instance = List.find (fun (entry : Theory.instance_reduction) ->
          String.equal (Ident.to_string entry.instance_name) "InstanceNormalisation.marked_bit") (Theory.instance_reductions theory) in
      let class_ = Theory.type_class theory (Ident.of_string "InstanceNormalisation.marked") in
      let declared = List.map (fun (operation : Type_class.operation) -> operation.constant) (class_.superclasses @ class_.methods) in
      check "fixture contains both superclass and method" (List.length class_.superclasses = 1 && List.length class_.methods = 1);
      check "metadata preserves package superclass-then-method order" (List.for_all2 Kernel.term_equal declared instance.operation_constants);
      List.iter2 (fun operation theorem ->
          let theorem = Logic.specialise_all theorem in
          let head, _ = Syntax.strip_applications (Syntax.left_side (Kernel.conclusion theorem)) in
          check "ordered canonical rule projects the corresponding operation" (match head, operation with
              | Kernel.Constant (actual, _), Kernel.Constant (expected, _) -> Kernel.symbol_equal actual expected
              | _ -> false)) instance.operation_constants instance.computation_equations;
      let canonical = Logic.specialise_all (List.hd instance.computation_equations) in
      let projection = Syntax.left_side (Kernel.conclusion canonical) in
      let name = Ident.of_string "InstanceNormalisation.super_dictionary" in
      let spec = {Definition_spec.name; signature = Kernel.type_of projection; context = [];
        clauses = [{Definition_spec.quantified = []; arguments = []; body = projection}]} in
      let extended, _ = Theory.apply theory (Command.Definition {spec; oracle = false}) in
      let constant = Kernel.make_constant (Theory.signature extended) (Ident.to_string name, []) in
      let identity = match constant with Kernel.Constant (identity, _) -> identity | _ -> assert false in
      let declaration = Option.get (Code_registry.find (Theory.environment extended).code identity) in
      let original = chosen (Equation_bundle.entry (Theory.signature extended) ~constant ~equations:[declaration.equations]
          ~origin:{Equation_bundle.label = "actual superclass projection definition"; source = None}) in
      let catalog = Source_normalisation.create ~contexts:[] extended in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry catalog original)) in
      check "actual superclass dictionary is returned" (Kernel.term_equal (body (Source_normalisation.entry receipt))
          (Syntax.right_side (Kernel.conclusion canonical)));
      check "superclass receipt validates" (Result.is_ok (Source_normalisation.validate catalog ~constant receipt)));
  run "bind dispatch receipts to explicit original implementation selection" (fun () ->
      let original = selected "concrete" in
      let implementation = "chosen", original.origin in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry catalog ~implementation original)) in
      let entry = Source_normalisation.entry receipt in
      check "same explicit selection validates" (Result.is_ok (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:entry.equations ~implementation:(Some implementation) receipt));
      check "explicit selection cannot disappear" (Result.is_error (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:entry.equations ~implementation:None receipt));
      check "original equations cannot replace the derived choice" (Result.is_error (Source_normalisation.validate_selection catalog
          ~constant:entry.constant ~equations:original.equations ~implementation:(Some implementation) receipt)));
  run "canonical metadata is required even when copied published facts are available" (fun () ->
      let middle = Theory.import ~name:(Theory_name.of_string "PrivateMiddle") base [theory] in
      let overlay = Theory.import ~name:(Theory_name.of_string "PrivateOverlay") base [middle] in
      let metadata = List.hd (Theory.instance_reductions theory) in
      let copied = Theory.publish overlay (Ident.of_string "PrivateOverlay.copied_unfoldings")
          metadata.computation_equations in
      let missing = Source_normalisation.create ~contexts:[] copied in
      let original = selected "concrete" in
      check "published theorem alone has no dispatch authority" (Option.is_none (chosen (Source_normalisation.rewrite_entry missing original)));
      let retained = Source_normalisation.create ~contexts:[theory] copied in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry retained original)) in
      check "actual retained declaring metadata works" (Result.is_ok (Source_normalisation.validate retained ~constant:original.constant receipt));
      check "receipt loses admission without its metadata" (Result.is_error (Source_normalisation.validate missing ~constant:original.constant receipt));
      let foreign = (success (check_document base fixture)).theory in
      let foreign_only = Source_normalisation.create ~contexts:[foreign] copied in
      check "same printed instance name is insufficient" (Option.is_none (chosen (Source_normalisation.rewrite_entry foreign_only original))));
  run "dispatch receipts preserve source world requirements" (fun () ->
      let original = selected "concrete" in
      let equations = List.map (Kernel.lift (World.classical)) original.equations in
      let original = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:original.constant ~equations ~origin:original.origin) in
      let higher = Source_normalisation.create ~world:World.classical ~contexts:[] theory in
      let receipt = Option.get (chosen (Source_normalisation.rewrite_entry higher original)) in
      check "higher source equations cannot be normalised at I" (Result.is_error (Source_normalisation.rewrite_entry catalog original));
      check "higher receipt cannot be revalidated at I" (Result.is_error (Source_normalisation.validate catalog ~constant:original.constant receipt)));
  run "generic dictionary parameters are not guessed from concrete instances" (fun () ->
      check "unresolved dispatch remains unchanged" (Option.is_none
          (chosen (Source_normalisation.rewrite_entry catalog (selected "unresolved")))));
  run "a catalogue is indexed once within its request" (fun () ->
      let control = Search_control.start Search_control.default in
      let first = Source_normalisation.create ~control ~contexts:[] theory in
      let indexed = Search_control.used control in
      let again = Source_normalisation.create ~control ~contexts:[] theory in
      check "the same request reuses its catalogue for one step"
        (again == first && Search_control.used control = indexed + 1);
      check "another world indexes afresh"
        (Source_normalisation.create ~control ~world:World.classical ~contexts:[] theory != first);
      let request = Search_control.start Search_control.default in
      let fresh = Source_normalisation.create ~control:request ~contexts:[] theory in
      check "a new request indexes and charges afresh"
        (fresh != first && Search_control.used request = indexed));
  run "dispatch shares cancellation with the requesting source traversal" (fun () ->
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let catalog = Source_normalisation.create ~control ~contexts:[] theory in
      cancelled := true;
      check "cancellation propagates distinctly" (try
          ignore (Source_normalisation.rewrite_entry catalog (selected "concrete")); false
        with Control_exception.Cancelled -> true));
  finish ()
