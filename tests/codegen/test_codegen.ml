(** Export planning must retain identities, isolate failure, preserve source
    documentation, and never mistake requirements for validation results. *)
open Graded
open Graded_codegen
open Check

let source text = Source.make ~uri:"file:///export.toml" ~version:7 text
(* Each call of the chain is the sole argument of the next. *)
let chain_depth = 40
let flipped = Printf.sprintf "/// The bit flipped %d times.\ndef flipped : bit → bit where flipped value = %svalue%s\n"
    chain_depth (String.concat "" (List.init chain_depth (fun _ -> "flip ("))) (String.make chain_depth ')')
let checked =
  success (check_document ~uri:"file:///ExportExample.grd" ~version:1 (Numeral_prelude.fresh ()) ({|theory ExportExample where
/// Two computational values.
data bit
  /// The lower bit value. The literal *) remains documentation.
  = Zero
  /// The upper bit value.
  | One
/// Changes a bit; [`twice`] applies this operation twice.
fun flip : bit → bit where
  flip Zero = One |
  flip One = Zero
fun bit_and : bit → bit → bit where bit_and Zero second = Zero | bit_and One second = second
fun bit_or : bit → bit → bit where bit_or Zero second = second | bit_or One second = One
fun bit_choose : bit → bit → bit → bit where bit_choose Zero yes no = no | bit_choose One yes no = yes
fun bit_short_and : bit → (bit → bit) → bit where
  bit_short_and Zero operation = Zero | bit_short_and One operation = operation One
fun bit_short_or : bit → (bit → bit) → bit where
  bit_short_or Zero operation = operation Zero | bit_short_or One operation = One
def bit_identity : bit → bit where bit_identity value = value
def bit_true : bit where bit_true = One
def partial_twice : bit → bit where
  partial_twice value = (λoperation : bit → bit. bit_and (operation One) (operation One)) (bit_or (flip value))
fun partial_lazy : bit → bit where
  partial_lazy Zero = Zero | partial_lazy One = partial_twice Zero
/// Leaves a bit unchanged using [`flip`].
def twice : bit → bit where
  twice value = flip (flip value)
lemma twice_identity: shows twice value = value
by (cases value; simp add: twice.def)
lemma (at grade C) excluded: shows p ∨ ¬p by blast
/// Fixes every bit exactly when excluded middle holds, so only classical
/// evidence characterises it.
specification absent : bit → bit where (absent value = value) = (∀q : prop. q ∨ ¬q) grade C
  by (unique; (witness (λv : bit. v) | intro); simp add: excluded; auto)
def broken : bit → bit where
  broken value = absent value
data logical = Hold prop
def logical_identity : logical → logical where
  logical_identity value = value
def always_holds : logical → prop where
  always_holds value = ⊤
/// A shared container.
data box α
  /// Packages a value.
  = Box α
def identity : α → α where identity value = value
def hold_natural : nat → nat where hold_natural value = value
def boxed : box bit where boxed = identity (Box (identity Zero))
/// Boxes the bit that [`twice`] computes from zero.
def boxed_twice : box bit where boxed_twice = Box (twice Zero)
data spine = Stop | Next spine
fun alternate : spine → bit where
  alternate Stop = Zero |
  alternate (Next rest) = flip (alternate rest)
def wrapped : spine → bit where wrapped value = alternate value
def closure : bit → (bit → bit) where closure value = (λignored : bit. value)
def shadow : bit → (bit → bit) where shadow value = (λvalue : bit. value)
def apply : (bit → bit) → bit → bit where apply operation value = operation value
def repeat_apply : (α → α) → α → α where repeat_apply operation value = operation (operation value)
fun branch_apply : bit → (α → α) → α → α where
  branch_apply Zero operation value = operation value |
  branch_apply One operation value = operation value
def combine_apply : (α → β → γ) → α → β → γ where combine_apply operation first second = operation first second
def two_callbacks : (α → β) → (β → γ) → α → γ where two_callbacks first second value = second (first value)
def generic_apply : (α → β) → α → β where generic_apply operation value = operation value
def apply_call : (bit → bit) → bit → bit where apply_call operation value = apply operation value
def repeat_via_apply : (bit → bit) → bit → bit where repeat_via_apply operation value = apply operation (apply operation value)
def repeat_call : (α → α) → α → α where repeat_call operation value = repeat_apply operation value
def share_callback : (α → α) → α → α where share_callback operation value = two_callbacks operation operation value
def flipped_via_apply : bit → bit where flipped_via_apply value = apply flip value
def choose_first_generic : α → β → α where choose_first_generic first second = first
def partial_generic : α → β → α where partial_generic value input = generic_apply (choose_first_generic value) input
def partial_generic_repeat : α → α → α where partial_generic_repeat value input = repeat_apply (choose_first_generic value) input
def choose_first : bit → bit → bit where choose_first first second = first
def returned_partial : bit → (bit → bit) where returned_partial value = choose_first value
def compose_callbacks : (bit → bit) → (bit → bit) → bit → bit where
  compose_callbacks first second value = first (second value)
def partial_named_callback : (bit → bit) → bit → bit where
  partial_named_callback operation input = apply (compose_callbacks flip operation) input
def partial_to_once : bit → bit → bit where partial_to_once value input = apply (choose_first value) input
def partial_to_repeat : bit → bit → bit where partial_to_repeat value input = repeat_apply (choose_first value) input
def partial_parameter : (α → β → α) → α → β → α where
  partial_parameter operation value input = generic_apply (operation value) input
def partial_parameter_repeat : (α → α → α) → α → α → α where
  partial_parameter_repeat operation value input = repeat_apply (operation value) input
def partial_parameter_nonlocal : (bit → bit → bit) → bit → bit → bit where
  partial_parameter_nonlocal operation value input = apply (operation (flip value)) input
def partial_nonlocal : bit → bit → bit where partial_nonlocal value input = apply (choose_first (flip value)) input
def captured_helper : (bit → bit) → bit → bit → bit where
  captured_helper operation value ignored = operation value
def partial_captured_callback : (bit → bit) → bit → bit → bit where
  partial_captured_callback operation value input = apply (captured_helper operation value) input
def callback_return : (bit → bit) → (bit → bit) where callback_return operation = operation
def use_operation : ((bit → bit) → bit → bit) → bit where use_operation transform = transform flip Zero
def higher_callback : bit where higher_callback = use_operation callback_return
/// A callable retained as data in a native structure.
data callbackstore = CallbackStore (bit → bit)
data binarystore = BinaryStore (bit → bit → bit)
fun partial_stored : binarystore → bit → bit → bit where
  partial_stored (BinaryStore operation) value input = apply (operation value) input
data oneslot = OneSlot (bit → bit)
def store_one : (bit → bit) → oneslot where
  store_one operation = OneSlot (λvalue : bit. operation value)
fun get_stored : callbackstore → (bit → bit) where
  get_stored (CallbackStore operation) = operation
def apply_getter : (callbackstore → bit → bit) → callbackstore → bit → bit where
  apply_getter getter store value = getter store value
def direct_returning_callback : callbackstore → bit → bit where
  direct_returning_callback store value = apply_getter get_stored store value
def partial_returning_callback : callbackstore → bit → bit where
  partial_returning_callback store value = apply (apply_getter get_stored store) value
fun run_stored : callbackstore → bit → bit where
  run_stored (CallbackStore operation) value = operation value
fun forward_stored : callbackstore → bit → bit where
  forward_stored (CallbackStore operation) value = repeat_apply operation value
def keep_stored : callbackstore → callbackstore where keep_stored value = value
/// Generic callable stored in a data field.
data functionbox α = FunctionBox (α → α)
fun apply_functionbox : functionbox α → α → α where
  apply_functionbox (FunctionBox operation) value = operation value
fun unbox : box bit → bit where unbox (Box value) = value
def make_spine : spine where make_spine = Next Stop
def boxed_spine : box spine where boxed_spine = Box make_spine
fun unbox_generic : box α → α where unbox_generic (Box value) = value
data mapping α β = Mapping α β
def mapping_value : mapping spine bit where mapping_value = Mapping make_spine Zero
data chain α = End | Link α (chain α)
def chained : chain bit where chained = Link One End
data nested α = Nested (box α)
def nested_value : nested bit where nested_value = Nested (Box One)
/// A two-field value.
data duo
  /// Builds the two-field value.
  = Duo bit bit
def duo_constructor : bit → bit → duo where duo_constructor = Duo
/// Reads the first source field, including the literals */ and *) in its documentation.
fun duo_first : duo → bit where duo_first (Duo first second) = first
fun duo_flip : duo → bit where duo_flip (Duo first second) = flip first
fun duo_closure : duo → (bit → duo) where duo_closure (Duo first second) = (λvalue : bit. Duo first value)
def duo_changed : duo → bit where duo_changed value = flip (duo_first value)
data pair α = Pair α α
def partial_parameter_retained : (α → α → α) → α → α → pair α where
  partial_parameter_retained operation value input = Pair (generic_apply (operation value) input) (operation value input)
def partial_generic_retained : α → β → pair α where
  partial_generic_retained value input = Pair (generic_apply (choose_first_generic value) input) value
fun duplicate_functionbox : functionbox α → pair (α → α) where
  duplicate_functionbox (FunctionBox operation) = Pair operation operation
fun wrap_stored : callbackstore → pair (bit → bit) where
  wrap_stored (CallbackStore operation) = Pair (λvalue : bit. operation value) (λvalue : bit. operation value)
fun wrap_functionbox : functionbox α → pair (α → α) where
  wrap_functionbox (FunctionBox operation) = Pair (λvalue : α. operation value) (λvalue : α. operation value)
def store_callback_parameter : (bit → bit) → pair (bit → bit) where
  store_callback_parameter operation = Pair (λvalue : bit. operation value) (λvalue : bit. operation value)
def store_callback_caller : (bit → bit) → pair (bit → bit) where
  store_callback_caller operation = store_callback_parameter operation
def store_generic_callback : (α → α) → pair (α → α) where
  store_generic_callback operation = Pair (λvalue : α. operation value) (λvalue : α. operation value)
def store_named_callback : pair (bit → bit) where store_named_callback = store_callback_parameter flip
def generic_keep : α → α where generic_keep value = value
def store_named_generic : α → pair (α → α) where store_named_generic ignored = store_generic_callback generic_keep
def store_lambda_callback : pair (bit → bit) where
  store_lambda_callback = store_callback_parameter (λvalue : bit. flip value)
data stored_and_bit = StoredAndBit oneslot bit
def store_callback_and_use : (bit → bit) → bit → stored_and_bit where
  store_callback_and_use operation value = StoredAndBit (store_one operation) (operation value)
def duplicate : α → pair α where duplicate value = Pair value value
fun pair_first : pair α → α where pair_first (Pair first second) = first
def callback_pair : pair (bit → bit) where callback_pair = Pair (λvalue : bit. value) (λvalue : bit. value)
def stored_spine : spine → pair (bit → spine) where
  stored_spine value = Pair (λignored : bit. value) (λignored : bit. value)
def stored_generic : α → pair (bit → α) where
  stored_generic value = Pair (λignored : bit. value) (λignored : bit. value)
def stored_generic_caller : α → pair (bit → α) where
  stored_generic_caller value = stored_generic value
def stored_callback_caller : α → pair (bit → α) where
  stored_callback_caller value = generic_apply stored_generic value
def stored_generic_other : α → β → pair (bit → β) where
  stored_generic_other ignored value = stored_generic value
def stored_partial_helper : α → bit → pair (bit → α) where
  stored_partial_helper value ignored = stored_generic value
def stored_partial_caller : α → bit → pair (bit → α) where
  stored_partial_caller value input = generic_apply (stored_partial_helper value) input
def duplicate_call : α → pair α where duplicate_call value = duplicate value
def duplicate_second : α → β → pair β where duplicate_second ignored value = duplicate value
def duplicate_via_apply : α → pair α where duplicate_via_apply value = generic_apply duplicate value
def inline_flip : bit → bit where
  inline_flip value = apply (λitem : bit. case item of Zero ⇒ One | One ⇒ Zero) value
def inline_duplicate : α → pair α where
  inline_duplicate value = generic_apply (λitem : α. Pair item item) value
def inline_combine : α → β → mapping α β where
  inline_combine first second = combine_apply (λleft : α. λright : β. Mapping left right) first second
def inline_unbox : box α → α where
  inline_unbox value = generic_apply (λcontainer : box α. case container of Box item ⇒ item) value
def inline_repeat : bit → bit where inline_repeat value = repeat_apply (λitem : bit. flip item) value
def captured_apply : bit → bit where captured_apply value = apply (λignored : bit. value) value
def captured_repeat : bit → bit where captured_repeat value = repeat_apply (λignored : bit. value) value
def captured_generic : α → α where captured_generic value = generic_apply (λignored : α. value) value
def captured_once : α → β → α where captured_once value other = generic_apply (λignored : β. value) other
def captured_generic_repeat : α → α where captured_generic_repeat value = repeat_call (λignored : α. value) value
def captured_callback : (α → α) → α → α where
  captured_callback operation value = generic_apply (λitem : α. operation item) value
def captured_callback_retained : (α → α) → α → α → pair α where
  captured_callback_retained operation first second =
    Pair (generic_apply (λitem : α. operation item) first) (operation second)
def captured_callback_repeat : (α → α) → α → α where
  captured_callback_repeat operation value = repeat_apply (λitem : α. operation item) value
def captured_callback_twice : (α → α) → α → α where
  captured_callback_twice operation value = generic_apply (λitem : α. operation (operation item)) value
def captured_callback_forward : (α → α) → α → α where
  captured_callback_forward operation value = generic_apply (λitem : α. generic_apply operation item) value
def captured_callback_shared : (α → α) → α → α → pair α where
  captured_callback_shared operation first second =
    Pair (generic_apply (λitem : α. generic_apply operation item) first) (operation second)
fun captured_boxed : spine → spine where
  captured_boxed Stop = Stop |
  captured_boxed (Next rest) = generic_apply (λignored : spine. rest) Stop
fun captured_boxed_retained : spine → pair spine where
  captured_boxed_retained Stop = Pair Stop Stop |
  captured_boxed_retained (Next rest) = Pair (generic_apply (λignored : spine. rest) Stop) rest
fun captured_boxed_repeat : spine → spine where
  captured_boxed_repeat Stop = Stop |
  captured_boxed_repeat (Next rest) = repeat_apply (λignored : spine. rest) Stop
fun captured_chain : chain α → chain α where
  captured_chain End = End |
  captured_chain (Link item rest) = generic_apply (λignored : chain α. rest) End
fun captured_chain_retained : chain α → pair (chain α) where
  captured_chain_retained End = Pair End End |
  captured_chain_retained (Link item rest) = Pair (generic_apply (λignored : chain α. rest) End) rest
def copy_box : box bit → pair (box bit) where copy_box value = Pair value value
fun spine_tail : spine → spine where
  spine_tail Stop = Stop |
  spine_tail (Next rest) = rest
fun spine_keep : spine → spine where
  spine_keep Stop = Stop |
  spine_keep (Next rest) = Next rest
def retain_spine : spine → pair spine where retain_spine value = Pair (spine_tail value) value
/// An inherited datatype comment.
data token = Token
def token_value : token where token_value = Token
data self_named = Self
def self_named_value : self_named where self_named_value = Self
/// An explicitly repeated comment.
data annotated
  /// An explicitly repeated comment.
  = Annotated
def annotated_value : annotated where annotated_value = Annotated
|} ^ flipped))
let theory = checked.theory
let plan roots = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory roots
let name node = fst (Syntax.destruct_constant node.Plan.constant)
let function_name (symbol : Functional_program.symbol) = fst (Syntax.destruct_constant symbol.constant)
let find plan constant = List.find (fun node -> String.equal (name node) ("ExportExample." ^ constant)) plan.Plan.symbols
let profile = {|version = 1
theories = ["ExportExample"]
roots = [
  "ExportExample.flip", # a real source entry
  "ExportExample.twice",
]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.rs]
profile = 'rust-2024-v1'
|}

module Toy = struct
  type settings = unit
  let id = "test-language"
  let profiles = [Compatibility.make ~id:"test-v1" ~backend:id ~semantic_model:None ~edition:None
      ~minimum:"1.0" ~tested:[] ~capabilities:[]]
  let settings ~profile:_ _ = Ok ()
  let toolchain = Toolchain.make ~backend:id ~program:"test-compiler" ~arguments:["--version"]
      ~parse:(fun _ -> Ok (Compatibility.version "1.0"))
  let requirements ~profile:_ _ = []
  let reserved = []
  let unsigned_capacity ~profile:_ ~storage_bits:_ = None
  let document () ~linker doc = Doc_ir.markdown ~target_language:"test" ~linker doc
  let generator = None
end

let documentation text =
  let source = Source.make ~uri:"file:///Comment.grd" ~version:1 text in
  let tokens = Lexer.scan ~documentation:true (Source.whole source) |> Array.to_list
      |> List.filter (fun token -> match token.Lexer.kind with Documentation _ -> true | _ -> false) in
  fst (Documentation.analyse (Documentation.block tokens) ~resolve:(fun _ _ -> []))

let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let functional_input names =
  let source = Functional_program.build theory (Plan.functional_selection (plan (List.map (fun name -> "ExportExample." ^ name) names))) in
  let constants = List.map (fun (definition : Functional_program.definition) -> definition.code.source) source.order in
  let rules = List.map (fun constant -> {Layout.constant; name = None; file = None; modules = None; source = None;
      visibility = Some (if List.exists (Kernel.term_equal constant) source.roots then Layout.Public else Private)}) constants in
  let values = chosen (Layout.allocate ~policy:Ocaml_backend.policy ~default_file:"functional.ml" ~rules constants) in
  let datatypes = List.map (fun (datatype : Functional_ir.datatype) ->
      let symbol = match datatype.ty with Kernel.Type_application (symbol, _, _) -> symbol | _ -> assert false in
      let name = List.hd (List.rev (String.split_on_char '.' symbol.name)) |> Layout.snake_case in
      let destination = {Layout.file = "functional.ml"; modules = []; name; visibility = Public} in
      let documentation = Theory.documentation theory {Documentation.kind = Type; name = Ident.of_string symbol.name} |> Option.map Doc_ir.of_documentation in
      (* Several instances of a polymorphic datatype share one generic
         declaration, as the configuration's polymorphic_datatypes policy
         groups them. *)
      let instances = List.filter (fun (other : Functional_ir.datatype) -> match other.ty with
          | Kernel.Type_application (other, _, _) -> Kernel.symbol_equal other symbol | _ -> false) source.datatypes in
      let scheme = if List.compare_length_with instances 1 > 0 then Some datatype.declaration.ty else None in
      {Functional_native.source = datatype.ty; scheme; destination; representation = None; layout_source = None;
       constructors = List.map (fun (constructor : Functional_ir.constructor) -> constructor.constant, Layout.basename constructor.constant) datatype.constructors;
       constructor_documentation = List.filter_map (fun (constructor : Functional_ir.constructor) ->
           Option.map (fun doc -> constructor.constant, Doc_ir.of_documentation doc)
             (Theory.documentation theory {Documentation.kind = Constant; name = Ident.of_string (fst (Syntax.destruct_constant constructor.constant))})) datatype.constructors;
       documentation}) source.datatypes in
  {Functional_native.source; values; datatypes; codata = []; parameters = []; mappings = Mapping.empty}

let named_parameters (input : Functional_native.input) overrides =
  {input with parameters = List.map (fun (name, names) ->
       let definition = List.find (fun (definition : Functional_program.definition) ->
           function_name definition.symbol = "ExportExample." ^ name) input.source.order in
       {Functional_native.constant = definition.code.source; names; source = None}) overrides}

let mapped_input mappings (input : Functional_native.input) =
  let source = input.source in
  let constructors = List.map (fun constant -> Functional_program.symbol ~admission:Admitted ~constructor:true
      ~equations:[] ~problems:[] constant) source.constructors in
  let request = Functional_program.request_with_contexts ~contexts:source.contexts
      ~roots:source.roots ~symbols:(constructors @ List.map (fun (item : Functional_program.item) -> item.symbol) source.items)
      ~problems:[] |> Functional_program.with_mappings mappings in
  let request = match source.implementations with None -> request
    | Some implementations -> Functional_program.with_original_selection ~implementations request in
  let source = Functional_program.build ~world:source.world source.theory request in
  check "replacement native mapping has a freshly checked source program" (Functional_program.successful source);
  {input with source; mappings}

let contains text part =
  let rec loop index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || loop (index + 1)) in loop 0

(* [name] holds when [text] contains each of [declarations], each a whole
   declaration as generated; a failure prints them and the text, so that its
   cause can be read from the log. *)
let declares name text declarations =
  let missing = List.filter (fun declaration -> not (contains text declaration)) declarations in
  if missing <> [] then
    Printf.eprintf "%s: missing\n%s\nfrom the generated text\n%s\n%!" name (String.concat "\n" missing) text;
  check name (missing = [])

let rust_input names =
  let input = functional_input names in
  {input with values = List.map (fun (binding : Layout.binding) ->
       {binding with destination = {binding.destination with file = "functional.rs"}}) input.values;
     datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
       {binding with destination = {binding.destination with file = "functional.rs";
          name = String.capitalize_ascii binding.destination.name}}) input.datatypes}

let run_ocaml_candidate ?(deny_unused = false) candidate client =
  let directory = Filename.temp_file "graded-ocaml-layout-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
  let execute program arguments =
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"native OCaml layout"
        ~program ~arguments () in
    if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
    (fun () ->
       List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.Native.artifacts;
       execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
       execute (Native_compiler.ocaml ()) ((if deny_unused then ["-w"; "+26+27"; "-warn-error"; "+26+27"] else []) @
         ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"]);
       write "client.ml" ("open Functional\n" ^ client);
       let executable = Filename.concat directory "client" in
       execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
       execute executable [])

let () =
  run "a numbered name keeps its case convention" (fun () ->
      check "snake case takes an underscore" (Layout.numbered "tree" 1 = "tree_1" && Layout.numbered "tree_" 2 = "tree_2");
      check "upper camel case stays upper camel case"
        (Layout.numbered "Tree" 1 = "Tree1" && Layout.numbered "TreeLayer" 2 = "TreeLayer2");
      check "the first name is unnumbered" (Layout.numbered "Tree" 0 = "Tree"));
  run "a run of capitals stays one word in snake case" (fun () ->
      check "a capital after a lower-case letter starts a word"
        (Layout.snake_case "nzcvFlag" = "nzcv_flag" && Layout.snake_case "f₁Value" = "f1_value");
      check "capitals in a run are not separated"
        (Layout.snake_case "EQ" = "eq" && Layout.snake_case "NV" = "nv" && Layout.snake_case "AL_mode" = "al_mode"));

  run "input inventory retains checked snapshots and actual context identities" (fun () ->
      let module J = Graded_wire.Json in
      let name = Theory_name.of_string "Snapshot" in
      let text = "theory Snapshot where\ndata bit = Off | On\ndef keep : bit → bit where keep x = x\n" in
      let current = ref (Source.make ~uri:"file:///snapshot-that-need-not-exist.grd" ~version:7 text) in
      let reads = ref 0 in
      let read = Numeral_prelude.read (fun requested -> incr reads;
        if Theory_name.components requested = Theory_name.components name then Ok !current else Error "missing") in
      let base = Foundation.create (Bootstrap.create ()) in
      let loader, entry = success (Theory_loader.load (Theory_loader.create base) ~read name) in
      let count = !reads in
      current := Source.make ~uri:(Source.uri !current) ~version:8 "theory Snapshot where";
      let inputs = Source_inventory.of_loader loader in
      check "capturing provenance performs no new source reads" (!reads = count);
      let sources = J.member "sources" (Source_inventory.json inputs) |> J.as_array in
      let source = List.find (fun source -> J.member "theory" source = J.String "Snapshot") sources in
      let snapshot = J.member "snapshot" source in
      check "URI comes from the checked snapshot"
        (J.member "uri" snapshot = J.String "file:///snapshot-that-need-not-exist.grd");
      check "version is the checked version" (J.member "version" snapshot = J.integer 7);
      check "UTF-8 byte count describes checked bytes" (J.member "bytes" snapshot = J.integer (String.length text));
      check "digest describes the checked bytes rather than a later source"
        (J.member "digest" snapshot = J.String (Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)));
      let plan = Plan.build ~inputs ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[entry.theory] entry.theory ["Snapshot.keep"] in
      check "exact source contexts accept their inventory" (Plan.successful plan);
      check "plan JSON retains the complete supplied inventory"
        (J.member "inputs" (Plan.json plan) = Source_inventory.json inputs);
      let _, another = success (Theory_loader.load (Theory_loader.create base) ~read name) in
      check "same-named changed context has no inventory authority"
        (not (Source_inventory.contains inputs another.theory));
      let mismatch = Plan.build ~inputs ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[another.theory] entry.theory ["Snapshot.keep"] in
      check "mismatch blocks the plan while retaining independent source discovery"
        (not (Plan.successful mismatch) && not (List.is_empty mismatch.symbols) &&
         List.exists (fun problem -> problem.Problem.code = Problem.ProvenanceContext) mismatch.problems));

  run "the export digest follows definitions, not proofs or documentation" (fun () ->
      let name = Theory_name.of_string "Semantics" in
      let digest text =
        let read = Numeral_prelude.read (fun requested -> if Theory_name.components requested = Theory_name.components name
          then Ok (Source.make ~uri:"file:///semantics.grd" ~version:0 text) else Error "missing") in
        let base = Foundation.create (Bootstrap.create ()) in
        let loader, entry = success (Theory_loader.load (Theory_loader.create base) ~read name) in
        let plan = Plan.build ~inputs:(Source_inventory.of_loader loader) ~registry:Backend.defaults
            ~profile:Compatibility.ocaml.id ~contexts:[entry.theory] entry.theory ["Semantics.keep"] in
        Source_semantics.digest entry.theory plan in
      let original = digest "theory Semantics where\ndata bit = Off | On\ndef keep : bit → bit where keep x = x\n" in
      check "a lemma and documentation leave it unchanged"
        (digest "theory Semantics where\ndata bit = Off | On\n/// Keep a bit.\ndef keep : bit → bit where keep x = x\n\nlemma off:\n  shows Off = Off\nby simp\n"
         = original);
      check "a changed definition changes it"
        (digest "theory Semantics where\ndata bit = Off | On\ndef keep : bit → bit where keep x = On\n" <> original));

  run "dependency closure and complete status ledger" (fun () ->
      let transitions = ref [] in
      let plan = Plan.build ~on_event:(fun event -> transitions := event :: !transitions)
          ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory ["ExportExample.twice"] in
      check "plan admitted" (Plan.successful plan);
      List.iter (fun constant -> check ("reached " ^ constant) ((find plan constant).state = Plan.Admitted)) ["twice"; "flip"; "Zero"; "One"];
      check "source docs retained" (Option.is_some (find plan "flip").documentation);
      check "each node has a terminal event" (List.length (List.filter (fun (event : Plan.event) -> event.state = Plan.Admitted) !transitions) = List.length plan.symbols);
      let encoded = Graded_wire.Json.encode (Plan.json plan) |> Graded_wire.Json.parse in
      check "planning never claims certification"
        (Graded_wire.Json.member "certified" encoded = Graded_wire.Json.Bool false));

  run "independent errors do not poison successful roots" (fun () ->
      let result = plan ["ExportExample.broken"; "ExportExample.flip"; "missing"] in
      check "failed export" (not (Plan.successful result));
      check "independent root admitted" ((find result "flip").state = Plan.Admitted);
      check "missing implementation failed" ((find result "absent").state = Plan.Failed);
      check "a classical specification is refused for its grade"
        (List.map (fun p -> p.Problem.code) (find result "absent").problems = [Problem.Grade]);
      check "unresolved assumption rejected" (List.exists (fun p -> p.Problem.code = Problem.Grade) (find result "broken").problems);
      check "the unknown root is reported against itself alone" (result.problems = [] &&
        match result.unresolved with
        | [written, problems] -> written = "missing" && List.for_all (fun p -> p.Problem.code = Problem.Root) problems
        | _ -> false));

  run "a proposition is computed only as a result" (fun () ->
      let field = find (plan ["ExportExample.logical_identity"]) "logical_identity" in
      check "a proposition field is never evaluated, so its datatype is admitted"
        (field.state <> Plan.Failed && not (List.exists (fun p -> p.Problem.code = Problem.Proposition) field.problems));
      let predicate = find (plan ["ExportExample.always_holds"]) "always_holds" in
      check "a predicate is refused for its result" (predicate.state = Plan.Failed);
      check "the refused result is explained" (List.exists (fun p -> p.Problem.code = Problem.Proposition
          && String.ends_with ~suffix:"(ExportExample.always_holds)" p.message) predicate.problems));

  run "typed case recovery reconstructs source correspondence" (fun () ->
      List.iter (fun name ->
          let selected = plan ["ExportExample." ^ name] in
          let node = find selected name in
          let events = ref [] in
          let result = match Functional_lower.compile ~on_event:(fun event -> events := event :: !events)
              ~equations:node.equations theory node.constant with
            | Ok result -> result
            | Error problems -> failwith (name ^ ": " ^ String.concat "; " (List.map Problem.text problems)) in
          check "terminal proof event follows reconstruction" (match !events with Functional_lower.Certified :: _ -> true | _ -> false);
          check "actual closed source theorem"
            (Kernel.Signature.admits (Theory.signature theory) result.correspondence
             && List.is_empty (Kernel.hypotheses result.correspondence)
             && List.is_empty (Kernel.context result.correspondence)
             && World.leq (Kernel.grade result.correspondence) World.intuitionistic);
          check "parameters universally quantified"
            (List.length (fst (Syntax.strip_forall (Kernel.conclusion result.correspondence))) = List.length result.parameters + 1);
          check "recursive references remain explicit" (result.self_reference = (name = "alternate"));
          if name = "alternate" then check "optional source materialization uses a datatype's derived eliminator"
            (Result.is_ok (Functional_lower.materialize theory result));
          if name = "flip" then check "optional source materialization uses an available declared combinator"
            (Result.is_ok (Functional_lower.materialize theory result));
          if name = "flip" || name = "alternate" then
            check "typed constructor split retained" (match result.body.node with
              | Functional_lower.Match matching -> List.length matching.branches = 2 && not matching.test
              | Value _ -> false)) ["identity"; "flip"; "twice"; "alternate"; "wrapped"]);

  run "code generation decides constructor inequalities without listing a datatype's distinctness" (fun () ->
      (* The equation for the remaining constructors holds only apart from
         [Low] and [Spin]: each of their leaves must refute two equations
         of constructions. *)
      let dials = (success (check_document ~uri:"file:///Dials.grd" ~version:1 (Numeral_prelude.fresh ())
          {|theory Dials where
data mark = Lit | Dark
data dial = Off | Low mark | Mid mark | High mark | Peak mark | Hold dial | Turn mark dial | Spin
fun shade : dial → mark where
  shade (Low value) = value |
  shade Spin = Lit |
  shade other = Dark
lemma low: shows shade (Low value) = value by simp
lemma spin: shows shade Spin = Lit by simp
lemma apart: shows current ≠ Spin ⇒ (∀value. current ≠ Low value) ⇒ shade current = Dark
  by (cases current; auto)
|})).theory in
      let syntax = Theory.syntax dials in
      let dial = Datatype_registry.datatype (Environment.datatypes (Environment.create (Theory.environment dials)))
          (Ident.of_string "Dials.dial") in
      let undistinguished () = match dial.shape with
        | Indexed {distinct; _} -> Option.is_none (Deferred.peek distinct)
        | Enumeration _ | General _ -> false in
      check "checking the theory derived no distinctness rule of the indexed datatype" (undistinguished ());
      let facts = Match_tree.case_facts (Match_tree.interface_syntax syntax dial.ty "Dials.Off") dial.ty in
      check "the case facts keep an indexed datatype's distinctness as its basis"
        (Option.is_some facts.distinctness && List.length facts.rules = List.length dial.injective + 1);
      let shade = List.find (fun (entry : Code_registry.entry) -> entry.symbol.name = "Dials.shade")
          (Code_registry.entries (Theory.environment dials).code) in
      let mark_type = snd (Syntax.destruct_function_type (Kernel.type_of shade.constant)) in
      let mark = Match_tree.case_facts (Match_tree.interface_syntax syntax mark_type "Dials.Lit") mark_type in
      check "an enumeration's case facts are its exhaustion, with its basis"
        (Option.is_some mark.distinctness && List.length mark.rules = 1);
      let equations = List.concat_map (fun name -> (Theory.fact dials (Ident.of_string ("Dials." ^ name))).theorems)
          ["low"; "spin"; "apart"] in
      let recovered = chosen (Functional_lower.compile ~equations dials shade.constant) in
      check "the correspondence over eight constructors is proved" (match recovered.body.node with
        | Functional_lower.Match matching -> List.length matching.branches = 8 | Value _ -> false);
      check "the proof decided the inequalities by the datatype's procedure"
        (List.length recovered.distinctness = 1
         && List.length recovered.datatype_evidence = List.length dial.injective + 1);
      check "lowering derived no distinctness rule" (undistinguished ());
      let planned = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[dials] dials ["Dials.shade"] in
      check "the function is planned" (List.exists (fun node -> String.equal (name node) "Dials.shade") planned.Plan.symbols);
      check "planning derived no distinctness rule" (undistinguished ());
      (* The datatype's derived eliminator, certified as a case operator at
         the result type [mark]. *)
      let combinator, _ = Option.get (Match_tree.case_operator syntax "Dials.Off") in
      let generic = Kernel.make_constant (Theory.signature dials) (combinator, []) in
      let rec result ty = match ty with
        | Kernel.Type_application (symbol, [_; range], _) when Kernel.symbol_equal symbol Syntax.function_symbol ->
            result range
        | Kernel.Type_application _ | Kernel.Type_variable _ -> ty in
      let case = Kernel.instantiate (Syntax.type_match (result (Kernel.type_of generic)) mark_type []) generic in
      let selected = chosen (Source_selection.resolve (Source_selection.create ~contexts:[dials] dials) case) in
      check "selecting the case operator derived no distinctness rule" (undistinguished ());
      let selection = chosen (Equation_bundle.entry (Theory.signature dials) ~constant:case
          ~equations:selected.equations ~origin:selected.origin) in
      let receipt = chosen (Case_operator.certify dials ~input:dial.ty ~result:mark_type selection) in
      check "the case operator's receipt keeps the distinctness basis"
        (Option.is_some (Case_operator.distinctness receipt)
         && List.length (Case_operator.datatype_evidence receipt) = List.length dial.injective + 1);
      check "the receipt validates against the current interface"
        (Result.is_ok (Case_operator.validate dials selection receipt));
      check "certifying the case operator derived no distinctness rule" (undistinguished ());
      let lowered = chosen (Functional_ir.lower dials recovered) in
      check "the IR declares the datatype by its distinctness basis"
        (List.exists (fun (datatype : Functional_ir.datatype) ->
             Kernel.type_equal datatype.ty dial.ty && Option.is_some datatype.declaration.distinctness
             && List.length datatype.evidence = List.length dial.injective + 1) lowered.datatypes);
      check "reifying the function derived no distinctness rule" (undistinguished ());
      let program = Functional_program.build dials (Plan.functional_selection planned) in
      check "the program is built" (Functional_program.successful program);
      check "building the program derived no distinctness rule" (undistinguished ()));

  run "functional IR preserves typed cases, applications and source proofs" (fun () ->
      List.iter (fun name ->
          let node = find (plan ["ExportExample." ^ name]) name in
          let recovered = match Functional_lower.compile ~equations:node.equations theory node.constant with
            | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
          let lowered = match Functional_ir.lower theory recovered with
            | Ok result -> result | Error problems -> failwith (name ^ ": " ^ String.concat "; " (List.map Problem.text problems)) in
          check "source proof retained" (Kernel.alpha_compare (Kernel.conclusion lowered.correspondence)
              (Kernel.conclusion recovered.correspondence) = 0);
          check "logical evaluation reconstructed" (Kernel.alpha_compare (Functional_ir.evaluation_relation lowered)
              recovered.body.evaluation_relation = 0);
          if name = "flip" then begin
            check "case stays structural" (match lowered.body.node with Functional_ir.Match matching ->
                List.length matching.branches = 2 | _ -> false);
            check "case has no invented combinator" (Result.is_error (Functional_ir.pure_term lowered.body))
          end;
          if name = "boxed" then check "local datatype instances retained"
              (List.exists (fun (datatype : Functional_ir.datatype) -> match datatype.ty with
                   | Kernel.Type_application (symbol, [_], _) -> symbol.name = "ExportExample.box"
                   | _ -> false) lowered.datatypes))
        ["identity"; "flip"; "twice"; "alternate"; "boxed"; "apply"]);

  run "functional instances retain their admitted polymorphic declaration" (fun () ->
      let program = Functional_program.build theory
          (Plan.functional_selection (plan ["ExportExample.boxed"; "ExportExample.boxed_spine"])) in
      check "source program admitted" (Functional_program.successful program);
      let boxes = List.filter (fun (datatype : Functional_ir.datatype) -> match datatype.ty with
          | Kernel.Type_application (symbol, _, _) -> symbol.name = "ExportExample.box" | _ -> false) program.datatypes in
      check "two concrete instances remain distinct" (List.length boxes = 2 &&
          not (Kernel.type_equal (List.hd boxes).ty (List.hd (List.tl boxes)).ty));
      check "one original generic declaration identity" (List.for_all (fun (datatype : Functional_ir.datatype) ->
          Kernel.type_equal datatype.declaration.ty (List.hd boxes).declaration.ty
          && List.length (Kernel.type_variables datatype.declaration.ty) = 1) boxes);
      List.iter (fun (datatype : Functional_ir.datatype) ->
          let declaration = datatype.declaration in
          let substitution = Syntax.type_match declaration.ty datatype.ty [] in
          List.iter2 (fun (generic : Functional_ir.constructor) (actual : Functional_ir.constructor) ->
              check "constructor identity instantiates exactly" (Kernel.term_equal (Kernel.instantiate substitution generic.constant) actual.constant);
              check "schematic fields instantiate exactly" (List.length generic.fields = List.length actual.fields &&
                  List.for_all2 (fun generic actual -> Kernel.type_equal (Kernel.substitute_types substitution generic) actual) generic.fields actual.fields))
            declaration.constructors datatype.constructors;
          List.iter2 (fun generic actual ->
              check "declaration evidence is admitted, closed and constructive"
                (Kernel.Signature.admits (Theory.signature theory) generic && List.is_empty (Kernel.hypotheses generic) && List.is_empty (Kernel.context generic)
                 && World.leq (Kernel.grade generic) World.intuitionistic);
              check "instance theorem matches schematic evidence"
                (Kernel.alpha_compare (Kernel.conclusion (Kernel.instantiate_type_variables substitution generic)) (Kernel.conclusion actual) = 0))
            declaration.evidence datatype.evidence) program.datatypes);

  run "functional IR distinguishes lambda binders and captures" (fun () ->
      List.iter (fun name ->
          let node = find (plan ["ExportExample." ^ name]) name in
          let recovered = match Functional_lower.compile ~equations:node.equations theory node.constant with
            | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
          let lowered = match Functional_ir.lower theory recovered with
            | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
          let parameter = List.hd lowered.parameters in
          check "distinct binder identities" (match lowered.body.node with
            | Functional_ir.Lambda (binding, {node = Local used; _}) ->
                binding.id <> parameter.id && used.id = (if name = "shadow" then binding.id else parameter.id)
            | _ -> false);
          check "pure round trip" (match Functional_ir.pure_term lowered.body, recovered.body.node with
            | Ok value, Functional_lower.Value leaf -> Kernel.alpha_compare value leaf.value = 0
            | _ -> false)) ["closure"; "shadow"]);

  run "functional IR erases propositions and refuses foreign receipts and budget exhaustion" (fun () ->
      let recover name =
        let node = find (plan ["ExportExample." ^ name]) name in
        match Functional_lower.compile ~equations:node.equations theory node.constant with
        | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      let logical = recover "logical_identity" and identity = recover "identity" in
      check "a proposition field is erased" (Result.is_ok (Functional_ir.lower theory logical));
      let foreign = (success (check_document (Foundation.create (Bootstrap.create ())) "theory Foreign where")).theory in
      check "nominal receipt checked" (match Functional_ir.lower foreign identity with
        | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.IrSignature) problems | Ok _ -> false);
      let input, _ = Syntax.destruct_function_type (Kernel.type_of identity.source) in
      let variable = Kernel.make_variable ("open_argument", input) in
      let open_view = Kernel.make_application (identity.source, variable) in
      check "an open interpreted prefix cannot become a global"
        (match Functional_ir.lower ~interpreted:[open_view] theory identity with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.IrInterpreted) problems
         | Ok _ -> false);
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "shared control propagates" (try ignore (Functional_ir.lower ~control theory identity); false
          with Search_control.Resource_limit _ -> true));

  run "functional programs recover a shared dependency-complete graph" (fun () ->
      let events = ref [] in
      let program = Functional_program.build ~on_event:(fun event -> events := event :: !events)
          theory (Plan.functional_selection (plan ["ExportExample.twice"; "ExportExample.flip"])) in
      check "source graph successful and acyclic" (Functional_program.successful program && Functional_program.acyclic program);
      check "dependency-first order without duplicated helper"
        (List.map (fun (definition : Functional_program.definition) -> function_name definition.symbol) program.order
         = ["ExportExample.flip"; "ExportExample.twice"]);
      check "constructor declarations are separate" (List.length program.constructors = 2);
      check "type instances coalesce" (List.length program.datatypes = 1);
      check "source docs travel with definitions" (Option.is_some (List.hd program.order).symbol.documentation);
      check "all items reach terminal source state"
        (List.length (List.filter (fun (event : Functional_program.event) -> event.state = Source_certified) !events) = 2);
      check "source clause and decision leaf progress retained"
        (List.exists (fun (event : Functional_program.event) -> match event.recovery with
             | Some (Functional_lower.Proving_leaf _) -> true | _ -> false) !events);
      List.iter (fun event -> ignore (Graded_wire.Json.parse (Graded_wire.Json.encode (Functional_program.event_json event)))) !events);

  run "functional programs expose recursion obligations and preserve independent successes" (fun () ->
      let recursive = Functional_program.build theory (Plan.functional_selection (plan ["ExportExample.wrapped"])) in
      check "logical recovery does not grant recursive execution" (Functional_program.successful recursive && not (Functional_program.acyclic recursive));
      check "recursive component and callers require admission"
        (List.map (fun constant -> fst (Syntax.destruct_constant constant)) recursive.requires_recursion
         = ["ExportExample.alternate"; "ExportExample.wrapped"]);
      check "independent acyclic dependency scheduled"
        (List.map (fun (definition : Functional_program.definition) -> function_name definition.symbol) recursive.order = ["ExportExample.flip"]);
      let partial = Functional_program.build theory (Plan.functional_selection (plan ["ExportExample.identity"; "ExportExample.broken"])) in
      check "partial failure retained" (not (Functional_program.successful partial));
      check "independent source certificate retained" (List.exists (fun (item : Functional_program.item) ->
          function_name item.symbol = "ExportExample.identity" && item.state = Source_certified && Option.is_some item.definition) partial.items));

  run "functional programs leave out shared symbols that cannot be admitted" (fun () ->
      let reselect roots shared =
        let selection = plan (List.map (fun name -> "ExportExample." ^ name) (roots @ shared)) in
        let symbols = List.map (fun (node : Plan.symbol) ->
            let admission = match node.state with
              | Admitted -> Functional_program.Admitted | Blocked -> Dependency_failed | _ -> Rejected in
            Functional_program.symbol ?implementation:node.implementation ?normalisation:node.normalisation
              ?context:node.context ~shared:(not (List.mem (name node) (List.map (fun root -> "ExportExample." ^ root) roots)))
              ~admission ~constructor:node.constructor ~equations:node.equations ~problems:node.problems node.constant)
            selection.symbols in
        let roots = List.map (fun root -> (find selection root).constant) roots in
        Functional_program.build theory (Functional_program.request_with_contexts ~contexts:[theory] ~roots ~symbols ~problems:[]) in
      let failed = reselect ["identity"] ["broken"] in
      check "a shared failure is no problem of the program" (Functional_program.successful failed);
      check "a shared failure is left out"
        (List.map (fun (item : Functional_program.item) -> function_name item.symbol) failed.items = ["ExportExample.identity"]);
      let unproved = reselect ["identity"] ["wrapped"] in
      check "shared symbols lacking recursion evidence are left out"
        (Functional_program.successful unproved && Functional_program.acyclic unproved
         && not (List.exists (fun (item : Functional_program.item) -> function_name item.symbol = "ExportExample.wrapped") unproved.items)));

  run "functional programs use selected optimized bodies and retain provenance" (fun () ->
      let node = find (plan ["ExportExample.twice"]) "twice" in
      let equations = (Theory.fact theory (Ident.of_string "ExportExample.twice_identity")).theorems in
      let origin = {Equation_bundle.label = "ExportExample.twice_identity"; source = None} in
      let chosen = function Ok value -> value | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      let entry = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:node.constant ~equations ~origin) in
      let bundle = chosen (Equation_bundle.make ~name:"identity-implementation" [entry]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let selected = Plan.build ~implementations ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory ["ExportExample.twice"] in
      let program = Functional_program.build theory (Plan.functional_selection selected) in
      check "optimized dependencies exclude original helper" (Functional_program.acyclic program && List.length program.order = 1);
      let definition = List.hd program.order in
      check "actual selected body reified" (match definition.code.body.node with Functional_ir.Local _ -> true | _ -> false);
      check "selected provenance retained" (match definition.symbol.implementation with Some (label, _) -> label = "identity-implementation" | None -> false));

  run "functional program callbacks and budgets propagate and constructor roots are admitted" (fun () ->
      let selected = plan ["ExportExample.identity"] in
      check "callback failure remains a callback failure"
        (try ignore (Functional_program.build ~on_event:(fun _ -> failwith "program trace") theory (Plan.functional_selection selected)); false
         with Failure message -> message = "program trace");
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "request budget propagates"
        (try ignore (Functional_program.build ~control theory (Plan.functional_selection selected)); false with Search_control.Resource_limit _ -> true);
      let foreign = (success (check_document (Foundation.create (Bootstrap.create ())) "theory Foreign where")).theory in
      let foreign_constructor = Functional_program.build foreign (Plan.functional_selection (plan ["ExportExample.Zero"])) in
      check "constructor-only foreign plan cannot succeed" (not (Functional_program.successful foreign_constructor)
          && List.exists (fun problem -> problem.Problem.code = Problem.IrSignature) foreign_constructor.problems));

  run "constructor-only roots are not yet native exports" (fun () ->
      List.iter (fun profile ->
          let selected = Plan.build ~registry:Backend.defaults ~profile ~contexts:[theory] theory ["ExportExample.Zero"] in
          let program = Functional_program.build theory (Plan.functional_selection selected) in
          check "source constructor is admitted without inventing a datatype implementation"
            (Plan.successful selected && Functional_program.successful program && program.order = [] && program.datatypes = []);
          let profile_text = Printf.sprintf {|version = 1
 theories = ["ExportExample"]
 roots = ["ExportExample.Zero"]
 [targets.native]
 profile = %S
 |} profile in
          let configuration = chosen (Profile.parse (source profile_text)) in
          let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd configuration.targets) theory selected in
          check "native generation reports the unsupported constructor root"
            (not (Generation.successful generated) && List.exists (fun (root : Generation.root) ->
                List.exists (fun (problem : Problem.t) -> problem.code = Problem.FunctionalRoot) root.problems) generated.roots))
        [Compatibility.ocaml.id; Compatibility.rust.id]);

  run "Rust retains and calls a function-valued field" (fun () ->
      let input = rust_input ["run_stored"; "forward_stored"; "keep_stored"; "apply_functionbox"; "duplicate_functionbox"] in
      let candidate = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults input))) in
      let text = (List.find (fun artifact -> artifact.Native.role = Source) candidate.artifacts).contents in
      check "the field uses a shared callable" (contains text "Rc<dyn Fn(Bit) -> Bit>");
      Native_client.rust ~client:{|fn main() {
    let store = Callbackstore::CallbackStore(std::rc::Rc::new(|value| match value {
      Bit::Zero => Bit::One, Bit::One => Bit::Zero,
    }));
    let copied = keep_stored(store.clone());
    assert!(matches!(run_stored(copied, Bit::Zero), Bit::One));
    assert!(matches!(run_stored(store.clone(), Bit::One), Bit::Zero));
    assert!(matches!(forward_stored(store, Bit::One), Bit::One));
    let add_one = Functionbox::FunctionBox(std::rc::Rc::new(|value: i32| value + 1));
    assert_eq!(apply_functionbox(add_one, 41), 42);
    struct MoveOnly;
    let identity = Functionbox::FunctionBox(std::rc::Rc::new(|value: MoveOnly| value));
    let Pair(first, second) = duplicate_functionbox(identity);
    let _ = first(MoveOnly);
    let _ = second(MoveOnly);
}|} candidate);

  run "Rust constructs repeatable stored closures" (fun () ->
      let candidate name = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults (rust_input [name])))) in
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = store_lambda_callback();
    assert!(matches!(first(Bit::Zero), Bit::One));
    assert!(matches!(second(Bit::One), Bit::Zero));
}|} (candidate "store_lambda_callback");
      Native_client.rust ~client:{|fn main() {
    let token = String::from("owned");
    let Pair(first, second) = store_callback_caller(move |value| { let _ = &token; value });
    assert!(matches!(first(Bit::Zero), Bit::Zero));
    assert!(matches!(second(Bit::One), Bit::One));
}|} (candidate "store_callback_caller");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = store_named_callback();
    assert!(matches!(first(Bit::Zero), Bit::One));
    assert!(matches!(second(Bit::One), Bit::Zero));
}|} (candidate "store_named_callback");
      Native_client.rust ~client:{|fn main() {
    let token = String::from("retained");
    let Stored_and_bit::StoredAndBit(Oneslot::OneSlot(callback), value) =
      store_callback_and_use(move |value| { let _ = &token; value }, Bit::One);
    assert!(matches!(value, Bit::One));
    assert!(matches!(callback(Bit::Zero), Bit::Zero));
}|} (candidate "store_callback_and_use");
      Native_client.rust ~client:{|fn main() {
    struct MoveOnly;
    let token = MoveOnly;
    let Oneslot::OneSlot(callback) = store_one(move |value| { let _ = &token; value });
    assert!(matches!(callback(Bit::One), Bit::One));
    assert!(matches!(callback(Bit::Zero), Bit::Zero));
}|} (candidate "store_one");
      Native_client.rust ~client:{|fn identity(value: &str) -> &str { value }
fn main() {
    let local = String::from("borrowed");
    let Pair(first, second) = store_generic_callback(identity);
    assert_eq!(first(local.as_str()), "borrowed");
    assert_eq!(second(local.as_str()), "borrowed");
}|} (candidate "store_generic_callback");
      let named_generic = candidate "store_named_generic" in
      check "a generic function item stored as a callback is static"
        (contains (List.find (fun artifact -> artifact.Native.role = Source) named_generic.artifacts).contents
           "pub fn store_named_generic<T: 'static>(");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = store_named_generic(String::from("ignored"));
    assert_eq!(first(String::from("kept")), "kept");
    assert_eq!(second(String::from("again")), "again");
}|} named_generic;
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = store_callback_parameter(|value| match value {
      Bit::Zero => Bit::One, Bit::One => Bit::Zero,
    });
    assert!(matches!(first(Bit::Zero), Bit::One));
    assert!(matches!(first(Bit::One), Bit::Zero));
    assert!(matches!(second(Bit::Zero), Bit::One));
}|} (candidate "store_callback_parameter");
      Native_client.rust ~client:{|fn main() {
    struct MoveOnly;
    let original = Functionbox::FunctionBox(std::rc::Rc::new(|value: MoveOnly| value));
    let Pair(first, second) = wrap_functionbox(original);
    let _ = first(MoveOnly);
    let _ = second(MoveOnly);
}|} (candidate "wrap_functionbox");
      Native_client.rust ~client:{|fn main() {
    let original = Callbackstore::CallbackStore(std::rc::Rc::new(|value| match value {
      Bit::Zero => Bit::One, Bit::One => Bit::Zero,
    }));
    let Pair(first, second) = wrap_stored(original);
    assert!(matches!(first(Bit::Zero), Bit::One));
    assert!(matches!(first(Bit::One), Bit::Zero));
    assert!(matches!(second(Bit::Zero), Bit::One));
}|} (candidate "wrap_stored");
      let partial = candidate "stored_partial_caller" in
      let partial_text = (List.find (fun artifact -> artifact.Native.role = Source) partial.artifacts).contents in
      check "partial helper callbacks propagate static capture bounds"
        (contains partial_text "'static");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = stored_partial_caller(String::from("partial"), Bit::Zero);
    assert_eq!(first(Bit::Zero), "partial");
    assert_eq!(second(Bit::One), "partial");
}|} partial;
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = stored_callback_caller(String::from("callback"));
    assert_eq!(first(Bit::Zero), "callback");
    assert_eq!(second(Bit::One), "callback");
}|} (candidate "stored_callback_caller");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = stored_generic_other(0, String::from("value"));
    assert_eq!(first(Bit::Zero), "value");
    assert_eq!(first(Bit::One), "value");
    assert_eq!(second(Bit::One), "value");
}|} (candidate "stored_generic_other");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = callback_pair();
    assert!(matches!(first(Bit::Zero), Bit::Zero));
    assert!(matches!(second(Bit::One), Bit::One));
}|} (candidate "callback_pair");
      Native_client.rust ~client:{|fn main() {
    let Pair(first, second) = stored_spine(Spine::Next(link::Link::new(Spine::Stop)));
    assert!(matches!(first(Bit::Zero), Spine::Next(_)));
    assert!(matches!(first(Bit::One), Spine::Next(_)));
    assert!(matches!(second(Bit::Zero), Spine::Next(_)));
}|} (candidate "stored_spine"));

  run "open functional backend emits native OCaml datatypes, calls and closures" (fun () ->
      let input = named_parameters
          (functional_input ["twice"; "boxed"; "unbox"; "make_spine"; "duo_constructor"; "closure"; "shadow"; "apply"; "identity"])
          ["closure", ["captured"; "ignored"]; "shadow", ["outer"; "value"]; "unbox", ["value"]] in
      let candidate = match Backend.find Backend.defaults "ocaml" with
        | None -> failwith "missing OCaml backend"
        | Some (module B) -> match B.generator with
            | None -> failwith "missing typed OCaml generator"
            | Some (module N) -> let settings = chosen (B.settings ~profile:Compatibility.ocaml []) in
                chosen (N.serialize settings ~linker:(fun _ -> None) (chosen (N.lower settings input))) in
      let artifact path = (List.find (fun artifact -> artifact.Native.path = path) candidate.artifacts).contents in
      let implementation = artifact "functional.ml" and signature = artifact "functional.mli" in
      declares "natural constructor matching" implementation
        ["let flip bit = match bit with Zero -> One | One -> Zero"; "let unbox value = match value with Box value_1 -> value_1"];
      declares "ordinary datatype declarations" implementation
        ["type spine = Stop | Next of spine"; "type box = Box of bit"; "type duo = Duo of bit * bit"];
      check "helper emitted once and private in interface" (contains implementation "let flip " && not (contains signature "val flip"));
      check "helper calls remain calls" (contains implementation "flip (flip value)");
      check "explicit names cover leading lambdas and captures" (contains implementation "let closure captured _ignored = captured"
          && contains implementation "let shadow _outer value = value");
      check "pattern fields freshen around explicit parameters" (contains implementation "Box value_1 -> value_1");
      check "source type comments attached" (contains implementation "Two computational values." && contains signature "Two computational values.");
      check "constructor comments attached to both declarations" (contains implementation "The lower bit value." && contains signature "The upper bit value.");
      check "function comments retained" (contains implementation "Leaves a bit unchanged");
      check "proof boundary explicit" (List.exists (fun assumption -> contains assumption "no kernel certificate") candidate.assumptions);
      begin
        let directory = Filename.temp_file "graded-functional-native-" "" in
        Sys.remove directory; Unix.mkdir directory 0o700;
        let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
        let execute program arguments =
          let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
              ~description:"native functional OCaml integration" ~program ~arguments () in
          if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
        Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
          (fun () ->
             List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.artifacts;
             execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"];
             write "client.ml" {|open Functional
let () =
  List.iter (fun value -> assert (twice value = value)) [Zero; One];
  assert (unbox boxed = Zero);
  assert (make_spine = Next Stop);
  assert (duo_constructor Zero One = Duo (Zero, One));
  assert (closure One Zero = One);
  assert (shadow One Zero = Zero);
  assert (apply (fun _ -> One) Zero = One);
  assert (identity 17 = 17 && identity "shared" = "shared")
|};
             let executable = Filename.concat directory "client" in
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
             execute executable [])
      end);

  run "OCaml native Booleans preserve explicit polarity and source documentation" (fun () ->
      let input = functional_input ["flip"; "twice"; "boxed"; "unbox"; "bit_and"; "bit_or"; "bit_choose"; "bit_short_and"; "bit_short_or"] in
      let bit = List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "bit") input.datatypes in
      let zero = fst (List.nth bit.constructors 0) and one = fst (List.nth bit.constructors 1) in
      List.iter (fun reversed ->
          let input = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
              if Kernel.type_equal binding.source bit.source then
                {binding with destination = {binding.destination with name = "bool"};
                  representation = Some (Native_boolean {false_constructor = (if reversed then one else zero);
                    true_constructor = (if reversed then zero else one)})}
              else binding) input.datatypes} in
          let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults input))) in
          let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
          List.iter (fun role -> let text = artifact role in
              check "native Boolean alias cannot accidentally refer to itself" (contains text "type nonrec bool = bool");
              check "type and both constructor docs retained" (contains text "Two computational values."
                && contains text "The lower bit value." && contains text "The upper bit value.")) [Source; Interface];
          (* Reversed, the source's True is OCaml's false, so each operation is its dual. *)
          let conjunction, disjunction = if reversed then "||", "&&" else "&&", "||" in
          let truth, falsity = if reversed then "false", "true" else "true", "false" in
          declares "actual Boolean branch shapes use native lazy idioms" (artifact Source)
            ["let bit_and bit second = bit " ^ conjunction ^ " second";
             "let bit_or bit second = bit " ^ disjunction ^ " second";
             "let bit_short_and bit operation = bit " ^ conjunction ^ " operation " ^ truth;
             "let bit_short_or bit operation = bit " ^ disjunction ^ " operation " ^ falsity;
             (if reversed then "let bit_choose bit yes no = if bit then no else yes" else "let bit_choose bit yes no = if bit then yes else no");
             "let flip bit = not bit";
             "let boxed = Box " ^ falsity];
          begin
            let directory = Filename.temp_file "graded-ocaml-boolean-" "" in
            Sys.remove directory; Unix.mkdir directory 0o700;
            let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
            let execute program arguments =
              let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.) ~description:"native OCaml Boolean layout"
                  ~program ~arguments () in
              if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
            Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
              (fun () ->
                 List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.artifacts;
                 execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
                 execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"];
                 write "client.ml" ("open Functional\nlet () = assert (flip false); assert (not (flip true));\n" ^
                   "assert (twice false = false && twice true); assert (unbox boxed = " ^ string_of_bool reversed ^ ");\n" ^
                   "let zero = " ^ string_of_bool reversed ^ " in let one = not zero in\n" ^
                   "assert (bit_and false true = zero && bit_or false true = one && bit_choose false true false = zero);\n" ^
                   "let unreachable _ = failwith \"eager Boolean branch\" in\n" ^
                   "assert (bit_short_and zero unreachable = zero && bit_short_or one unreachable = one);\n" ^
                   "let calls = ref 0 in\n" ^
                   "assert (bit_short_and one (fun value -> incr calls; assert (value = one); zero) = zero && !calls = 1);\n" ^
                   "calls := 0; assert (bit_short_or zero (fun value -> incr calls; assert (value = zero); one) = one && !calls = 1)\n");
                 let executable = Filename.concat directory "client" in
                 execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
                 execute executable [])
          end) [false; true]);

  run "OCaml general Boolean ABI conversions preserve ordinary and delegated boundaries" (fun () ->
      let origin = Source.whole (Source.make ~uri:"file:///boolean-abi.toml" ~version:1 "Boolean ABI") in
      let contract = Mapping.{label = "string Boolean carrier"; source = Some origin;
        statement = "The represented carrier is true and false strings; conversions are total pure inverses on that carrier"} in
      let base names =
        let input = functional_input names in
        {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
            if binding.destination.name = "bit" then
              {binding with representation = Some (Native_boolean {
                false_constructor = fst (List.nth binding.constructors 0); true_constructor = fst (List.nth binding.constructors 1)})}
            else binding) input.datatypes} in
      let input = base ["bit_and"; "bit_or"; "twice"; "bit_identity"; "bit_true"] in
      let scalar = (List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "bit") input.datatypes).source in
      let representation = chosen (Mapping.external_representation (Theory.signature theory) ~source_type:scalar
          ~target:["string"] ~codecs:{Mapping.to_native = ["Stdlib"; "string_of_bool"]; from_native = ["Stdlib"; "bool_of_string"];
          constant_safe = false} ~contract) in
      let identity = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.bit_identity") input.source.order).code.source in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:identity ~target:["Fun"; "id"]
          ~kind:Function ~contract:{contract with label = "direct string identity"}) in
      let mappings = chosen (Mapping.make ~operations:[operation] ~representations:[representation]) in
      let input = named_parameters (mapped_input mappings input) ["bit_identity", ["value"]] in
      let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults input))) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      check "computed Boolean bodies retain explicit decode and encode"
        (contains (artifact Source) "bool_of_string" && contains (artifact Source) "string_of_bool");
      check "delegated operation forwards native values without conversion roundtrips"
        (contains (artifact Source) "let bit_identity value = Fun.id value");
      check "representation obligations remain visible"
        (List.mem (Mapping.obligation contract) candidate.assumptions);
      check "represented API uses the actual external native type"
        (contains (artifact Interface) "string -> string");
      run_ocaml_candidate candidate {|let () =
  List.iter (fun first -> List.iter (fun second ->
    let a = bool_of_string first and b = bool_of_string second in
    assert (bit_and first second = string_of_bool (a && b));
    assert (bit_or first second = string_of_bool (a || b))) ["false"; "true"]) ["false"; "true"];
  assert (twice "true" = "true" && twice "false" = "false" && bit_true = "true");
  (* ABI probes outside the represented carrier, not source-contract proofs. *)
  assert (try ignore (bit_and "false" "invalid"); false with Invalid_argument _ -> true);
  assert (bit_identity "native-forwarding-probe" = "native-forwarding-probe")
|};
      List.iter (fun names ->
          let unsupported = mapped_input (chosen (Mapping.make ~operations:[] ~representations:[representation])) (base names) in
          check "composite and callback conversion boundaries are located refusals"
            (match Ocaml_functional.lower Ocaml_backend.defaults unsupported with
             | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalMappingRepresentation
                 && Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some origin)) problems
             | Ok _ -> false)) [["boxed"]; ["bit_short_and"]]);

  run "OCaml represented partial helpers evaluate supplied expressions once" (fun () ->
      let input = functional_input ["partial_twice"; "partial_lazy"] in
      let scalar = (List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "bit") input.datatypes).source in
      let input = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          {binding with representation = Some (Native_boolean {false_constructor = fst (List.nth binding.constructors 0);
            true_constructor = fst (List.nth binding.constructors 1)})}) input.datatypes} in
      let contract = Mapping.{label = "partial helper boundary"; source = None;
        statement = "Boolean strings with pure inverse conversions and a pure Boolean negation"} in
      let representation = chosen (Mapping.external_representation (Theory.signature theory) ~source_type:scalar
          ~target:["string"] ~codecs:{Mapping.to_native = ["Probe"; "encode"]; from_native = ["Stdlib"; "bool_of_string"];
          constant_safe = false} ~contract) in
      let flip = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.flip") input.source.order).code.source in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:flip ~target:["Probe"; "flip"]
          ~kind:Function ~contract) in
      let input = mapped_input (chosen (Mapping.make ~operations:[operation] ~representations:[representation])) input in
      let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults input))) in
      (* Instrument the native test dependency to observe evaluation counts. *)
      let candidate = {candidate with artifacts = List.map (fun (artifact : Native.artifact) ->
          let prefix = match artifact.role with
            | Source -> "module Probe = struct let flips = ref 0 let encodes = ref 0 let encode value = incr encodes; string_of_bool value let flip value = incr flips; string_of_bool (not (bool_of_string value)) end\n"
            | Interface -> "module Probe : sig val flips : int ref val encodes : int ref end\n" | _ -> "" in
          {artifact with contents = prefix ^ artifact.contents}) candidate.artifacts} in
      run_ocaml_candidate candidate {|let () =
  assert (partial_twice "false" = "true");
  assert (!(Probe.flips) = 1);
  (* One encoding per supplied/missing argument and computed result at each ABI boundary. *)
  assert (!(Probe.encodes) <= 10);
  assert (partial_lazy "false" = "false" && !(Probe.flips) = 1);
  assert (partial_lazy "true" = "true" && !(Probe.flips) = 2)
|});

  run "OCaml record layouts disambiguate fields and transport actual source docs" (fun () ->
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.duo_constructor", "ExportExample.duo_first", "ExportExample.duo_flip", "ExportExample.boxed", "ExportExample.unbox"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."ExportExample.box ExportExample.bit"]
form = "record"
fields = [["first", "public"]]
[targets.ml.datatypes."ExportExample.duo"]
form = "record"
fields = [["first", "public", "ExportExample.duo_first"], ["second", "public"]]
|})) in
      let source = (functional_input ["duo_constructor"; "duo_first"; "duo_flip"; "boxed"; "unbox"]).source in
      let input = chosen (Functional_configuration.resolve ~policy:Ocaml_backend.policy ~default_file:"functional.ml"
          ~datatype_name:Ocaml_functional.datatype_name ~constructor_name:Ocaml_functional.constructor_name
          theory (List.hd configuration.targets) source) in
      let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults input))) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      List.iter (fun role -> let text = artifact role in
          check "real record fields and source type/constructor/field docs retained"
            (contains text "type duo = {" && contains text "first : bit" && contains text "second : bit"
             && contains text "A two-field value." && contains text "Builds the two-field value."
             && contains text "Reads the first source field")) [Source; Interface];
      check "record expressions and patterns carry an exact type annotation"
        (contains (artifact Source) "({ first" && contains (artifact Source) "} : duo)");
      check "unused record fields use wildcard patterns"
        (contains (artifact Source) "second = _");
      check "direct field selectors retain the actual record annotation"
        (contains (artifact Source) " : duo).first" && contains (artifact Source) " : box).first");
      check "record field documentation retained in companion"
        (contains (artifact Documentation) "## duo.first\n");
      run_ocaml_candidate ~deny_unused:true candidate {|let () =
  let row = duo_constructor Zero One in
  assert (row.first = Zero && row.second = One && duo_first row = Zero);
  assert (duo_flip row = One);
  let enclosed = boxed in
  assert (enclosed.first = Zero && unbox enclosed = Zero)
|};
      let shorthand = named_parameters input ["duo_constructor", ["first"; "second"]] in
      let shorthand = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults shorthand))) in
      let implementation = (List.find (fun artifact -> artifact.Native.role = Source) shorthand.artifacts).contents in
      check "record construction and patterns use matching actual local-name puns"
        (contains implementation "({ first; second } : duo)" && contains implementation "({ first; second = _ } : duo)");
      run_ocaml_candidate ~deny_unused:true shorthand {|let () =
  let row = duo_constructor Zero One in
  assert (row.second = One && duo_first row = Zero)
|};
      let modular = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          match binding.representation with Some (Record _) ->
            {binding with destination = {binding.destination with modules =
              [if binding.destination.name = "duo" then "Model" else "Other"]}}
          | _ -> binding) input.datatypes} in
      let modular = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults modular))) in
      run_ocaml_candidate modular {|let () =
  assert (duo_first (duo_constructor Zero One) = Zero);
  assert (unbox boxed = Zero)
|};
      let generic = functional_input ["unbox_generic"] in
      let generic = {generic with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          {binding with representation = Some (Record [{name = "item"; visibility = Public; projection = None}])}) generic.datatypes} in
      let generic = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults generic))) in
      run_ocaml_candidate ~deny_unused:true generic {|let () =
  assert (unbox_generic { item = "generic" } = "generic");
  assert (unbox_generic { item = 17 } = 17)
|};
      let private_fields = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          match binding.representation with Some (Record fields) ->
            {binding with representation = Some (Record (List.map (fun (field : Functional_native.datatype_field) ->
              {field with visibility = Private}) fields))} | _ -> binding) input.datatypes} in
      check "unsupported independent field visibility fails at its configuration origin"
        (match Ocaml_functional.lower Ocaml_backend.defaults private_fields with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalRepresentation
             && Option.is_some problem.primary) problems
         | Ok _ -> false);
      let empty = functional_input ["token_value"] in
      let empty = {empty with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          {binding with representation = Some (Record []);
            layout_source = Some (Source.whole (Source.make ~uri:"file:///empty-record.toml" ~version:1 "empty record"))}) empty.datatypes} in
      check "empty OCaml records are refused before serialization"
        (match Ocaml_functional.lower Ocaml_backend.defaults empty with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalRepresentation
             && Option.is_some problem.primary) problems
         | Ok _ -> false));

  run "OCaml tuple layouts use unit, singleton erasure and native products" (fun () ->
      let input = named_parameters
          (functional_input ["token_value"; "self_named_value"; "boxed"; "unbox"; "duo_constructor"; "duo_first"; "duplicate"])
          ["unbox", ["value"]] in
      let input = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if List.length binding.constructors = 1 then
            {binding with representation = Some Tuple;
              destination = {binding.destination with name =
                if binding.destination.name = "token" then "unit" else binding.destination.name}}
          else binding) input.datatypes} in
      let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults input))) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      List.iter (fun role -> let text = artifact role in
          check "native tuple aliases preserve exact arities and avoid unit shadowing"
            (contains text "type nonrec unit = unit" && contains text "type box = bit"
             && contains text "type duo = bit * bit" && contains text "type 'a pair = 'a * 'a");
          check "tuple aliases retain source type and constructor documentation"
            (contains text "A two-field value." && contains text "Builds the two-field value.")) [Source; Interface];
      check "singleton projection erases to a natural identity"
        (contains (artifact Source) "let unbox value = value");
      check "tuple destructuring does not bind unused fields"
        (contains (artifact Source) "let first, _ = duo in");
      run_ocaml_candidate ~deny_unused:true candidate {|let () =
  assert (token_value = () && self_named_value = ());
  assert (boxed = Zero && unbox One = One);
  let first, second = duo_constructor Zero One in
  assert (duo_first (first, second) = Zero);
  let first, second = duplicate "tuple" in
  assert (first = second)
|};
      let callbacks = functional_input ["callback_pair"] in
      let callbacks = {callbacks with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if List.length binding.constructors = 1 then {binding with representation = Some Tuple} else binding) callbacks.datatypes} in
      let callbacks = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults callbacks))) in
      run_ocaml_candidate callbacks {|let () =
  let first, second = callback_pair in
  assert (first Zero = Zero && second One = One)
|};
      let variant = functional_input ["duo_constructor"; "duo_first"; "duo_closure"] in
      let variant = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) (chosen (Ocaml_functional.lower Ocaml_backend.defaults variant))) in
      check "ordinary variant selectors discard unused fields"
        (contains (List.find (fun artifact -> artifact.Native.role = Source) variant.artifacts).contents ", _) ->");
      run_ocaml_candidate ~deny_unused:true variant {|let () =
  assert (duo_first (duo_constructor Zero One) = Zero);
  assert (duo_closure (duo_constructor Zero One) One = Duo (Zero, One))
|});

  run "OCaml functional modules preserve dependencies, interfaces and source documentation" (fun () ->
      let placed names =
        let input = functional_input names in
        {input with
          values = List.map (fun (binding : Layout.binding) ->
              let made = List.mem binding.destination.name ["boxed"; "boxed_twice"; "make_spine"] in
              let modules = match binding.destination.name with
                | "flip" -> ["Operations"] | "identity" -> []
                | "boxed" | "boxed_twice" -> ["Api"; "Boxes"] | "make_spine" -> ["Api"; "Spines"]
                | _ -> ["Api"] in
              {binding with destination = {binding.destination with modules;
                  name = (if made then "make" else binding.destination.name)}}) input.values;
          datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
              let modules = match binding.destination.name with
                | "bit" -> ["Model"; "Bits"] | "spine" -> ["Model"; "Spines"]
                | _ -> ["Model"; "Containers"] in
              {binding with destination = {binding.destination with modules}}) input.datatypes} in
      let input = placed ["twice"; "boxed"; "unbox"; "make_spine"; "duo_constructor"] in
      let generate input = Result.bind (Ocaml_functional.lower Ocaml_backend.defaults input)
          (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None)) in
      let candidate = chosen (generate input) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      let implementation = artifact Source and signature = artifact Interface in
      check "nested modules appear in implementation and interface"
        (contains implementation "module Model = struct" && contains implementation "module Bits = struct"
         && contains signature "module Api : sig" && contains signature "module Boxes : sig");
      check "private helpers stay available internally and absent from the interface"
        (contains implementation "module Operations = struct" && contains implementation "Operations.flip (Operations.flip value)"
         && not (contains signature "module Operations"));
      check "public signatures use the requested represented type paths"
        (contains signature "val twice : Model.Bits.bit -> Model.Bits.bit"
         && contains signature "val make : Model.Containers.box"
         && contains signature "val make : Model.Spines.spine");
      check "type and constructor documentation retains qualified companion names"
        (contains (artifact Documentation) "## Model.Bits.bit\n"
         && contains (artifact Documentation) "## Model.Bits.bit.Zero\n");
      begin
        let directory = Filename.temp_file "graded-ocaml-modules-" "" in
        Sys.remove directory; Unix.mkdir directory 0o700;
        let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
        let execute program arguments =
          let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
              ~description:"native OCaml module integration" ~program ~arguments () in
          if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
        Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
          (fun () ->
             List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.artifacts;
             execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"];
             write "client.ml" {|open Functional
let () =
  let open Model.Bits in
  List.iter (fun value -> assert (Api.twice value = value)) [Zero; One];
  assert (Api.unbox Api.Boxes.make = Zero);
  assert (Api.Spines.make = Model.Spines.Next Model.Spines.Stop);
  assert (Api.duo_constructor Zero One = Model.Containers.Duo (Zero, One))
|};
             let executable = Filename.concat directory "client" in
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
             execute executable [])
      end;
      let refused code result = match result with Error problems -> List.exists (fun p -> p.Problem.code = code) problems | Ok _ -> false in
      let cyclic = {input with
        values = List.map (fun (binding : Layout.binding) ->
            if binding.destination.name = "flip" then
              {binding with destination = {binding.destination with modules = ["Model"]}}
            else binding) input.values;
        datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
            if binding.destination.name = "bit" then
              {binding with destination = {binding.destination with modules = ["Api"]}}
            else binding) input.datatypes} in
      check "a module whose parts are needed at different times is placed in parts"
        (match generate cyclic with
         | Ok _ -> true
         | Error problems -> prerr_endline (String.concat "\n" (List.map Problem.text problems)); false);
      let entangled = {cyclic with
        values = List.map (fun (binding : Layout.binding) ->
            if binding.destination.name = "twice" then
              {binding with destination = {binding.destination with modules = ["Api"; "Inner"]}}
            else binding) cyclic.values;
        datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
            if binding.destination.name = "bit" then
              {binding with destination = {binding.destination with modules = ["Api"; "Inner"]}}
            else binding) cyclic.datatypes} in
      check "a module within a module placed in parts is itself placed in pieces"
        (match generate entangled with
         | Ok _ -> true
         | Error problems -> prerr_endline (String.concat "\n" (List.map Problem.text problems)); false);
      let invalid = {input with values = List.map (fun (binding : Layout.binding) ->
          {binding with destination = {binding.destination with modules = ["invalid"]}}) input.values} in
      check "OCaml module paths use uppercase target identifiers"
        (refused Problem.FunctionalName (generate invalid));
      (* Api.Boxes.make calls twice, so the module holding twice precedes
         it; the identity calls of boxed are eliminated and order nothing. *)
      let calling = placed ["twice"; "boxed_twice"; "unbox"; "make_spine"; "duo_constructor"] in
      let shadowed = {calling with values = List.map (fun (binding : Layout.binding) ->
          if binding.destination.name = "twice" then
            {binding with destination = {binding.destination with modules = ["Api"; "Boxes"; "Model"]}}
          else binding) calling.values} in
      (* The public module Api.Boxes.Model hides the top-level Model within
         Api.Boxes, whose make builds a Model.Containers box. *)
      (match generate shadowed with
       | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
       | Ok shadowed ->
           let artifact role = (List.find (fun artifact -> artifact.Native.role = role) shadowed.artifacts).contents in
           let implementation = artifact Source and signature = artifact Interface in
           check "a hidden top-level module is reached through an alias declared before its user"
             (contains implementation "module Root_model = Model\n\nmodule Api = struct"
              && contains implementation "Root_model.Containers.Box");
           check "the interface declares the alias it uses"
             (contains signature "module Root_model = Model\n\nmodule Api : sig"
              && contains signature "val make : Root_model.Containers.box");
           check "a module that hides nothing it uses needs no alias" (not (contains implementation "Root_api"));
           run_ocaml_candidate shadowed {|let () =
  assert (Api.unbox Api.Boxes.make = Model.Bits.Zero);
  List.iter (fun value -> assert (Api.Boxes.Model.twice value = value)) [Model.Bits.Zero; Model.Bits.One]
|});
      let own_root = {calling with
        values = List.map (fun (binding : Layout.binding) ->
            if binding.destination.name = "twice" then
              {binding with destination = {binding.destination with modules = ["Model"; "Inner"; "Containers"]}}
            else if binding.destination.name = "make" && binding.destination.modules = ["Api"; "Boxes"] then
              {binding with destination = {binding.destination with modules = ["Model"; "Inner"]}}
            else binding) calling.values} in
      (* Model.Inner.Containers hides Model.Containers within Model.Inner,
         whose make builds a Model.Containers box. *)
      (match generate own_root with
       | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
       | Ok own_root ->
           let implementation = (List.find (fun artifact -> artifact.Native.role = Source) own_root.artifacts).contents in
           check "a module hidden within its own top-level module is reached through an alias declared there"
             (contains implementation "module Root_containers = Containers\n\n  module Inner = struct"
              && contains implementation "Root_containers.Box");
           run_ocaml_candidate own_root {|let () =
  assert (Api.unbox Model.Inner.make = Model.Bits.Zero)
|}));

  run "OCaml reaches a theory module that a sibling theory's module hides" (fun () ->
      (* The private definitions of the theory B.C lie in the module B.C,
         beside B.A from the theory B.A, so there the name A.Basic would
         denote a module within B.A rather than the theory A.Basic. *)
      let sources = [
        "A.Basic", {|theory A.Basic where
/// Two signals.
data signal = Quiet | Loud
/// Swaps the signals.
fun swap : signal → signal where swap Quiet = Loud | swap Loud = Quiet
|};
        "B.A", {|theory B.A where
/// A marker of the second theory.
data mark = Mark
/// The marker.
def marked : mark where marked = Mark
|};
        "B.C", {|theory B.C where
import A.Basic
import B.A
/// Swaps a signal twice.
def settle : A.Basic.signal → A.Basic.signal where settle value = A.Basic.swap (A.Basic.swap value)
/// The second theory's marker.
def remark : B.A.mark where remark = B.A.marked
|};
        "Client", {|theory Client where
import A.Basic
import B.A
import B.C
/// Swaps a signal four times.
def settle_twice : A.Basic.signal → A.Basic.signal where settle_twice value = B.C.settle (B.C.settle value)
/// The second theory's marker, through the third.
def client_mark : B.A.mark where client_mark = B.C.remark
|}] in
      let read = Numeral_prelude.read (fun name -> match List.assoc_opt (Theory_name.to_string name) sources with
        | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
        | None -> Error "missing") in
      let loader, entry = match Theory_loader.load (Theory_loader.create (Foundation.create (Bootstrap.create ())))
          ~read (Theory_name.of_string "Client") with
        | Ok loaded -> loaded | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let contexts = List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader) in
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["Client"]
roots = ["Client.settle_twice", "Client.client_mark"]
[targets.ml]
profile = "ocaml-5.5-v1"
|})) in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts entry.theory configuration.roots in
      if not (Plan.successful plan) then failwith (Plan.text plan);
      let generation = Generation.build ~registry:Backend.defaults ~target:(List.hd configuration.targets) entry.theory plan in
      let candidate = match generation.candidate with
        | Some candidate -> candidate
        | None -> failwith (String.concat "\n" (List.map Problem.text generation.problems)) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      check "the hidden theory module is named through its alias"
        (contains (artifact Source) "module Root_a = A\n\nmodule B = struct"
         && contains (artifact Source) "Root_a.Basic.swap (Root_a.Basic.swap value)");
      check "an interface that names no hidden module declares no alias"
        (not (contains (artifact Interface) "Root_a"));
      Native_client.ocaml ~client:{|let () =
  List.iter (fun value -> assert (settle_twice value = value)) [Quiet; Loud];
  assert (client_mark = Mark)
|} candidate);

  run "OCaml default datatype schemes share declarations across actual instances" (fun () ->
      let roots = ["boxed"; "boxed_spine"; "unbox_generic"; "mapping_value"; "chained"; "nested_value"; "duplicate"] in
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.ml]
profile = "ocaml-5.5-v1"
|})) in
      let target = List.hd configuration.targets in
      let generation = Generation.build ~registry:Backend.defaults ~target theory
          (plan (List.map (fun name -> "ExportExample." ^ name) roots)) in
      check "backend requests default generic datatype representations" (Generation.successful generation);
      let program = Functional_program.build theory (Plan.functional_selection (plan
          (List.map (fun name -> "ExportExample." ^ name) roots))) in
      let input = chosen (Functional_configuration.resolve ~polymorphic_datatypes:true
          ~policy:Ocaml_backend.policy ~default_file:"functional.ml" ~datatype_name:Ocaml_functional.datatype_name
          ~constructor_name:Ocaml_functional.constructor_name theory target program) in
      let events = ref [] in
      let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None)
          (chosen (Ocaml_functional.lower ~on_event:(fun event -> events := event :: !events) Ocaml_backend.defaults input))) in
      let artifact role = (List.find (fun artifact -> artifact.Native.role = role) candidate.artifacts).contents in
      let signature = artifact Interface and implementation = artifact Source and docs = artifact Documentation in
      check "unrelated OCaml datatypes have independent declarations"
        (not (contains implementation "\nand ") && not (contains signature "\nand "));
      let occurrences text part = let rec count index total =
          if index + String.length part > String.length text then total
          else if String.sub text index (String.length part) = part then count (index + String.length part) (total + 1)
          else count (index + 1) total in count 0 0 in
      check "one shared container declaration and documentation"
        (occurrences implementation "type 'a box =" = 1 && occurrences implementation "Box of" = 1
         && occurrences docs "## box\n" = 1 && occurrences docs "## box.Box\n" = 1);
      check "concrete APIs apply shared type arguments"
        (contains signature "val boxed : bit box" && contains signature "val boxed_spine : spine box");
      check "each actual constructor still has a lowering event"
        (List.for_all (fun (datatype : Functional_ir.datatype) -> List.for_all (fun (constructor : Functional_ir.constructor) ->
             List.exists (fun (event : Functional_native.event) -> event.state = Lowered &&
                 Kernel.term_equal event.constant constructor.constant) !events) datatype.constructors) program.datatypes);
      let refused code result = match result with Error problems -> List.exists (fun p -> p.Problem.code = code) problems | Ok _ -> false in
      let box_bindings = List.filter (fun (binding : Functional_native.datatype_binding) ->
          binding.destination.name = "box") input.datatypes in
      let first = List.find (fun (binding : Functional_native.datatype_binding) ->
          not (Kernel.type_equal binding.source (Option.get binding.scheme))) box_bindings in
      let replace_first replacement = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if Kernel.type_equal binding.Functional_native.source first.source then replacement else binding) input.datatypes} in
      check "forged scheme refused" (refused Problem.FunctionalRepresentation
          (Ocaml_functional.lower Ocaml_backend.defaults (replace_first {first with scheme = Some first.source})));
      check "mixed generic and instance layouts refused" (refused Problem.FunctionalRepresentation
          (Ocaml_functional.lower Ocaml_backend.defaults (replace_first {first with scheme = None})));
      check "inconsistent shared presentation refused" (refused Problem.FunctionalRepresentation
          (Ocaml_functional.lower Ocaml_backend.defaults (replace_first {first with documentation = None})));
      let hide_spine = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if binding.destination.name = "spine" then {binding with destination = {binding.destination with visibility = Private}} else binding) input.datatypes} in
      check "public generic applications expose their argument types"
        (refused Problem.FunctionalVisibility (Ocaml_functional.lower Ocaml_backend.defaults hide_spine));
      let private_uses = {hide_spine with values = List.map (fun (binding : Layout.binding) ->
          {binding with destination = {binding.destination with visibility = Private}}) hide_spine.values} in
      check "public generic declaration does not expose private helper instantiations"
        (Result.is_ok (Ocaml_functional.lower Ocaml_backend.defaults private_uses));
      let generic_configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."ExportExample.box ExportExample.bit"]
generic = true
name = "container"
constructors = [["ExportExample.Box", "Pack"]]
|})) in
      let generic_target = List.hd generic_configuration.targets in
      let resolve_generic ?(supported = true) target = Functional_configuration.resolve ~polymorphic_datatypes:supported
          ~policy:Ocaml_backend.policy ~default_file:"functional.ml" ~datatype_name:Ocaml_functional.datatype_name
          ~constructor_name:Ocaml_functional.constructor_name theory target program in
      let named = chosen (resolve_generic generic_target) in
      let named_candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None)
          (chosen (Ocaml_functional.lower Ocaml_backend.defaults named))) in
      let named_source = (List.find (fun artifact -> artifact.Native.role = Source) named_candidate.artifacts).contents in
      check "one configured layout addresses every instance of its declaration"
        (occurrences named_source " container =" = 1 && occurrences named_source "Pack of" = 1
         && not (contains named_source "Box of"));
      let namespace_configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.duplicate"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.symbols."ExportExample.duplicate"]
name = "pair"
[targets.ml.symbols."ExportExample.unbox_generic"]
parameters = ["box"]
|})) in
      let namespace_target = List.hd namespace_configuration.targets in
      let namespaced = Generation.build ~registry:Backend.defaults ~target:namespace_target theory
          (plan (List.map (fun name -> "ExportExample." ^ name) roots)) in
      check "OCaml backend declares its separate type and value namespaces" (Generation.successful namespaced);
      let namespace_candidate = Option.get namespaced.candidate in
      let namespace_signature = (List.find (fun artifact -> artifact.Native.role = Interface) namespace_candidate.artifacts).contents in
      let namespace_source = (List.find (fun artifact -> artifact.Native.role = Source) namespace_candidate.artifacts).contents in
      check "native OCaml keeps natural coinciding type and value names"
        (contains namespace_signature "'a pair =" && contains namespace_signature "val pair : 'a -> 'a pair"
         && not (contains namespace_signature "pair_1"));
      check "OCaml generic names are scoped conventionally to each declaration"
        (contains namespace_signature "val unbox_generic : 'a box -> 'a" && not (contains namespace_signature "'a0"));
      check "OCaml parameter names may coincide with type names"
        (contains namespace_source "let unbox_generic box =");
      check "generic requests cannot be silently ignored by unsupported profiles"
        (refused Problem.FunctionalRepresentation (resolve_generic ~supported:false generic_target));
      let spec = List.hd generic_target.datatypes in
      let second = {spec with Profile.source_name = "ExportExample.box ExportExample.spine"; name = Some "other"} in
      check "generic and instance layouts cannot be mixed"
        (refused Problem.FunctionalLayout (resolve_generic {generic_target with datatypes =
            [spec; {second with generic = false}]}));
      check "multiple generic layouts cannot select one declaration through different instances"
        (refused Problem.FunctionalLayout (resolve_generic {generic_target with datatypes = [spec; second]}));
      let malformed = Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."ExportExample.box ExportExample.bit"]
generic = "true"
|}) in
      check "generic setting requires a Boolean at its actual profile source"
        (match malformed with Error problems -> List.exists (fun p -> p.Problem.code = Problem.Profile && Option.is_some p.primary) problems | Ok _ -> false);
      let specialized = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed", "ExportExample.boxed_spine"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."ExportExample.box ExportExample.bit"]
name = "bit_box"
constructors = [["ExportExample.Box", "BitBox"]]
[targets.ml.datatypes."ExportExample.box ExportExample.spine"]
name = "spine_box"
constructors = [["ExportExample.Box", "SpineBox"]]
|})) in
      let specialized = Generation.build ~registry:Backend.defaults
          ~target:(List.hd specialized.targets) theory (plan specialized.roots) in
      check "explicit instance layouts remain supported" (Generation.successful specialized);
      let specialized_code = (List.find (fun artifact -> artifact.Native.role = Source)
          (Option.get specialized.candidate).artifacts).contents in
      check "instance-specific types and constructors survive"
        (contains specialized_code "bit_box =" && contains specialized_code "spine_box ="
         && contains specialized_code "BitBox of bit" && contains specialized_code "SpineBox of spine");
      begin
        let directory = Filename.temp_file "graded-generic-ocaml-" "" in
        Sys.remove directory; Unix.mkdir directory 0o700;
        let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
        let execute program arguments =
          let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
              ~description:"generic OCaml datatype integration" ~program ~arguments () in
          if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
        Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
          (fun () ->
             List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.artifacts;
             execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"];
             write "client.ml" {|open Functional
let () =
  assert (unbox_generic boxed = Zero);
  assert (unbox_generic boxed_spine = Next Stop);
  let consume (Mapping (first, second)) = assert (first = Next Stop && second = Zero) in
  consume mapping_value;
  assert (chained = Link (One, End));
  assert (nested_value = Nested (Box One))
|};
             let executable = Filename.concat directory "client" in
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
             execute executable [];
             List.iter (fun artifact -> write artifact.Native.path artifact.contents) named_candidate.artifacts;
             execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "functional.cmi"; Filename.concat directory "functional.mli"];
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "functional.cmo"; Filename.concat directory "functional.ml"];
             write "client.ml" {|open Functional
let () =
  assert (unbox_generic boxed = Zero);
  assert (unbox_generic boxed_spine = Next Stop);
  let external_value : string container = Pack "shared" in
  assert (unbox_generic external_value = "shared")
|};
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "functional.cmo"; Filename.concat directory "client.ml"];
             execute executable [];
             List.iter (fun artifact -> write artifact.Native.path artifact.contents) namespace_candidate.artifacts;
             execute (Native_compiler.ocaml ()) ["-c"; "-o"; Filename.concat directory "lib.cmi"; Filename.concat directory "graded.mli"];
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-c"; "-o"; Filename.concat directory "lib.cmo"; Filename.concat directory "graded.ml"];
             write "client.ml" {|open Lib
let () = let Pair(first, second) = pair "namespaced" in
  assert (first = "namespaced" && second = "namespaced");
  assert (unbox_generic boxed = Zero)
|};
             execute (Native_compiler.ocaml ()) ["-I"; directory; "-o"; executable; Filename.concat directory "lib.cmo"; Filename.concat directory "client.ml"];
             execute executable [])
      end);

  run "native constructor comments distinguish inherited and explicit source blocks" (fun () ->
      let occurrences text part = let rec count index total =
          if index + String.length part > String.length text then total
          else if String.sub text index (String.length part) = part then count (index + String.length part) (total + 1)
          else count (index + 1) total in count 0 0 in
      let roots = ["token_value"; "annotated_value"] in
      List.iter (fun (input, generate) ->
          let candidate : Native.candidate = chosen (generate input) in
          let source = (List.find (fun artifact -> artifact.Native.role = Source) candidate.artifacts).contents in
          check "inherited comment appears once on the native datatype"
            (occurrences source "An inherited datatype comment." = 1);
          check "explicitly repeated source blocks both survive"
            (occurrences source "An explicitly repeated comment." = 2);
          let companion = (List.find (fun artifact -> artifact.Native.role = Documentation) candidate.artifacts).contents in
          check "companion also preserves source comment identity"
            (occurrences companion "An inherited datatype comment." = 1
             && occurrences companion "An explicitly repeated comment." = 2))
        [functional_input roots, (fun input -> Result.bind (Ocaml_functional.lower Ocaml_backend.defaults input)
             (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None)));
         rust_input roots, (fun input -> Result.bind (Rust_functional.lower Rust_backend.defaults input)
             (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)))]);

  run "functional parameter overrides cannot alter binding or global resolution" (fun () ->
      let refused = function Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.LayoutParameters) problems
        | Ok _ -> false in
      List.iter (fun (input, lower, reserved) ->
          let renamed names = named_parameters input ["closure", names] in
          check "parameter arity is exact" (refused (lower (renamed ["single"])));
          check "duplicate names refused" (refused (lower (renamed ["same"; "same"])));
          check "target keywords refused" (refused (lower (renamed [reserved; "other"])));
          check "global helper shadowing refused" (refused (lower (renamed ["flip"; "other"])));
          check "source injection refused" (refused (lower (renamed ["value)"; "other"])));
          let valid = renamed ["captured"; "ignored"] in
          check "repeated declaration refused" (refused (lower {valid with parameters = valid.parameters @ valid.parameters}));
          let foreign = (find (plan ["ExportExample.identity"]) "identity").constant in
          check "unrecovered declaration refused" (refused (lower {valid with parameters =
              List.map (fun (binding : Functional_native.parameter_binding) -> {binding with constant = foreign}) valid.parameters})))
        [functional_input ["closure"; "twice"], (fun input -> Result.map (fun _ -> ()) (Ocaml_functional.lower Ocaml_backend.defaults input)), "let";
         rust_input ["closure"; "twice"], (fun input -> Result.map (fun _ -> ()) (Rust_functional.lower Rust_backend.defaults input)), "gen"]);

  run "functional selection hints cannot supply constructor or root authority" (fun () ->
      let node = find (plan ["ExportExample.identity"]) "identity" in
      let symbol constructor = Functional_program.symbol ~admission:Admitted ~constructor ~equations:node.equations ~problems:[] node.constant in
      let request roots symbols = Functional_program.request ~roots ~symbols ~problems:[] in
      let rejects code request = List.exists (fun problem -> problem.Problem.code = code) (Functional_program.build theory request).problems in
      check "function cannot be declared a constructor by a hint"
        (rejects Problem.FunctionalConstructor (request [node.constant] [symbol true]));
      check "duplicate actual selection refused"
        (rejects Problem.FunctionalSelection (request [node.constant] [symbol false; symbol false]));
      check "missing root refused"
        (rejects Problem.FunctionalRoot (request [node.constant] []));
      check "empty request refused" (rejects Problem.Roots (request [] [])));

  run "functional OCaml refuses unsupported placement, visibility and recursive execution" (fun () ->
      let input = functional_input ["twice"] in
      let refused code result = match result with Error problems -> List.exists (fun problem -> problem.Problem.code = code) problems | Ok _ -> false in
      check "missing representations explained" (refused Problem.FunctionalLayout (Ocaml_functional.lower Ocaml_backend.defaults {input with datatypes = []}));
      check "private API type leak explained" (refused Problem.FunctionalVisibility (Ocaml_functional.lower Ocaml_backend.defaults
          {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) -> {binding with destination = {binding.destination with visibility = Private}}) input.datatypes}));
      let split = chosen (Ocaml_functional.lower Ocaml_backend.defaults
          {input with values = List.map (fun (binding : Layout.binding) -> {binding with destination = {binding.destination with file = "other.ml"}}) input.values})
        |> fun program -> chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None) program) in
      check "multiple compilation units retain their explicitly selected files"
        (List.filter_map (fun (artifact : Native.artifact) -> if artifact.role = Source then Some artifact.path else None)
          split.artifacts = ["functional.ml"; "other.ml"]);
      check "constructor names cannot inject source" (refused Problem.FunctionalName (Ocaml_functional.lower Ocaml_backend.defaults
          {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) -> {binding with constructors = List.map (fun (constant, _) -> constant, "Bad (*") binding.constructors}) input.datatypes}));
      check "recursive source proof insufficient" (refused Problem.FunctionalRecursion (Ocaml_functional.lower Ocaml_backend.defaults (functional_input ["wrapped"])));
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "native lowering shares request budget" (try ignore (Ocaml_functional.lower ~control Ocaml_backend.defaults input); false with Search_control.Resource_limit _ -> true));

  run "datatype graph analysis handles shared chains and mutual recursion" (fun () ->
      let ty index = Kernel.make_type_variable ("node" ^ string_of_int index) in
      let count = 20_000 in
      let chain = List.init count (fun index -> ty index,
          if index = 0 then [] else [ty (index - 1); ty (index - 1)]) in
      let graph = Type_graph.build chain in
      let ordered = Type_graph.dependency_order graph |> List.concat in
      check "declaration order covers every vertex once after its dependencies"
        (List.length ordered = count && List.for_all2 Kernel.type_equal ordered (List.init count ty));
      check "long shared acyclic chains complete without a recursive stack or repeated subtree expansion"
        (Type_graph.closed_acyclic graph (ty (count - 1)) &&
         not (Type_graph.same_component graph ~parent:(ty (count - 1)) ~field:(ty (count - 2))));
      let graph = Type_graph.build [ty 0, [ty 1]; ty 1, [ty 0]; ty 2, [ty 0];
          ty 3, [ty 4]; ty 5, []] in
      check "mutual recursive fields share a component"
        (Type_graph.same_component graph ~parent:(ty 0) ~field:(ty 1));
      check "a caller of recursive data needs no extra indirection"
        (not (Type_graph.same_component graph ~parent:(ty 2) ~field:(ty 0)));
      let groups = Type_graph.dependency_order graph in
      let group_index target =
        List.find_index (List.exists (Kernel.type_equal target)) groups |> Option.get in
      check "only mutually recursive declarations are grouped"
        (List.exists (fun group -> List.length group = 2 && List.exists (Kernel.type_equal (ty 0)) group
             && List.exists (Kernel.type_equal (ty 1)) group) groups
         && List.length groups = 4 && group_index (ty 0) < group_index (ty 2));
      check "cycles, their callers and unresolved parameters prevent unconditional Copy"
        (List.for_all (fun index -> not (Type_graph.closed_acyclic graph (ty index))) [0; 1; 2; 3; 4] &&
         Type_graph.closed_acyclic graph (ty 5));
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "datatype graph respects the shared request budget"
        (try ignore (Type_graph.build ~control chain); false with Search_control.Resource_limit _ -> true));

  run "functional Rust plans moves, recursive boxes and propagated Clone bounds" (fun () ->
      let candidate names =
        let input = rust_input names in
        let overrides = List.filter (fun (name, _) -> List.mem name names)
            ["identity", ["owned"]; "duplicate", ["item"]; "spine_tail", ["rest"]] in
        let lowered = chosen (Rust_functional.lower Rust_backend.defaults (named_parameters input overrides)) in
        chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) lowered) in
      let run_candidate ?(deny_unused = false) candidate client =
        begin
          let directory = Filename.temp_file "graded-rust-functional-" "" in
          Sys.remove directory; Unix.mkdir directory 0o700;
          let write name contents = Out_channel.with_open_bin (Filename.concat directory name) (fun output -> output_string output contents) in
          Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory)
            (fun () ->
               List.iter (fun artifact -> write artifact.Native.path artifact.contents) candidate.Native.artifacts;
               write "client.rs" ("include!(\"functional.rs\");\nfn main() {\n" ^ client ^ "\n}\n");
               let executable = Filename.concat directory "client" in
               let execute program arguments =
                 let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
                     ~description:"native functional Rust integration" ~program ~arguments () in
                 if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output) in
               execute (Native_compiler.rust ()) (["--edition=2024"] @ (if deny_unused then ["-Dunused-variables"] else []) @
                 [Filename.concat directory "client.rs"; "-o"; executable]);
               execute executable [])
        end in
      let text candidate = (List.find (fun artifact -> artifact.Native.role = Source) candidate.Native.artifacts).contents in
      let record_input = rust_input ["duo_constructor"; "duo_first"; "duo_flip"] in
      let record_input visibility modules = {record_input with
        datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if binding.destination.name = "Duo" then {binding with
            destination = {binding.destination with modules}; layout_source = Some (Source.whole (source "record fields"));
            representation = Some (Record [{name = "left"; visibility; projection = None}; {name = "right"; visibility; projection = None}])}
          else binding) record_input.datatypes} in
      let native_record = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults (record_input Public [])))) in
      check "record layout emits genuine named fields and construction"
        (contains (text native_record) "pub struct Duo {" && contains (text native_record) "pub left: Bit,"
         && contains (text native_record) "Duo {\n        left:" && not (contains (text native_record) "enum Duo"));
      check "record layout retains type and constructor documentation"
        (contains (text native_record) "A two-field value." && contains (text native_record) "Builds the two-field value.");
      check "record selector does not bind an unused source field"
        (contains (text native_record) "right: _");
      check "simple record selectors use direct native field access"
        (contains (text native_record) ".left");
      run_candidate ~deny_unused:true native_record {|let row = duo_constructor(Bit::Zero, Bit::One);
assert!(matches!(row.left, Bit::Zero)); assert!(matches!(row.right, Bit::One));
assert!(matches!(duo_first(row), Bit::Zero));|};
      let selector = candidate ["duo_constructor"; "duo_first"] in
      check "variant selector destructures with a wildcard for its unused source field"
        (contains (text selector) ", _) = ");
      run_candidate ~deny_unused:true selector {|assert!(matches!(duo_first(duo_constructor(Bit::Zero, Bit::One)), Bit::Zero));|};
      let shorthand = record_input Public [] in
      let shorthand = {shorthand with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          match binding.representation with Some (Record fields) ->
            {binding with representation = Some (Record (List.map2 (fun name (field : Functional_native.datatype_field) ->
              {field with name}) ["first"; "second"] fields))}
          | _ -> binding) shorthand.datatypes} in
      let shorthand = named_parameters shorthand ["duo_constructor", ["first"; "second"]] in
      let shorthand = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults shorthand))) in
      check "record construction and patterns use actual matching local-name shorthand"
        (contains (text shorthand) "Duo { first, second }" && contains (text shorthand) "Duo { first, second: _ }");
      run_candidate ~deny_unused:true shorthand {|let row = duo_constructor(Bit::Zero, Bit::One);
assert!(matches!(row.second, Bit::One)); assert!(matches!(duo_first(row), Bit::Zero));|};
      check "private record fields cannot be widened for outside callers"
        (match Rust_functional.lower Rust_backend.defaults (record_input Private ["model"]) with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalVisibility
             && Option.is_some problem.primary) problems
         | Ok _ -> false);
      let private_input = record_input Private ["model"] in
      let private_input = {private_input with values = List.map (fun (binding : Layout.binding) ->
          {binding with destination = {binding.destination with modules = ["model"]}}) private_input.values} in
      let private_record = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults private_input))) in
      check "co-located record consumers preserve exact private field visibility"
        (not (contains (text private_record) "pub left:") && not (contains (text private_record) "pub right:"));
      run_candidate private_record {|assert!(matches!(model::duo_first(model::duo_constructor(Bit::Zero, Bit::One)), Bit::Zero));|};
      let documented_record ~first ~second =
        let configuration = chosen (Profile.parse (source ({|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.duo_constructor"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."ExportExample.duo_constructor"]
file = "functional.rs"
[targets.rs.datatypes."ExportExample.bit"]
file = "functional.rs"
[targets.rs.datatypes."ExportExample.duo"]
file = "functional.rs"
form = "record"
fields = [["first", "public", "|} ^ first ^ {|"], ["second", "public"|} ^ second ^ {|]]
|}))) in
        Generation.build ~registry:Backend.defaults ~target:(List.hd configuration.targets) theory
          (Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[theory] theory ["ExportExample.duo_constructor"]) in
      let documented = documented_record ~first:"ExportExample.duo_first" ~second:"" in
      check "actual checked projection admits source field documentation" (Generation.successful documented);
      let documented = match documented.candidate with Some candidate -> candidate
        | None -> failwith (String.concat "; " (List.map Problem.text documented.problems)) in
      check "source selector documentation is attached directly to the field"
        (contains (text documented) "/// Reads the first source field" && contains (text documented) "pub first: Bit,");
      check "source field documentation is also retained in the companion"
        (List.exists (fun artifact -> artifact.Native.role = Documentation && contains artifact.contents "## Duo::first\n"
           && contains artifact.contents "Reads the first source field") documented.artifacts);
      run_candidate documented {|let row = duo_constructor(Bit::Zero, Bit::One);
assert!(matches!(row.first, Bit::Zero)); assert!(matches!(row.second, Bit::One));|};
      List.iter (fun (first, second) ->
          let generated = documented_record ~first ~second in
          check "unproved or wrong-slot source associations are refused at their source"
            (not (Generation.successful generated) && List.exists (fun problem ->
                problem.Problem.code = Problem.FunctionalProjection && Option.is_some problem.primary) generated.problems))
        ["ExportExample.duo_first", ", \"ExportExample.duo_first\"";
         "ExportExample.duo_changed", ""; "ExportExample.flip", ""];
      let boolean_input = rust_input ["flip"; "twice"; "boxed"; "unbox"] in
      let bit = List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "Bit") boolean_input.datatypes in
      let zero = fst (List.nth bit.constructors 0) and one = fst (List.nth bit.constructors 1) in
      List.iter (fun reversed ->
          let input = {boolean_input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
              if Kernel.type_equal binding.source bit.source then
                {binding with representation = Some (Native_boolean {
                  false_constructor = (if reversed then one else zero);
                  true_constructor = (if reversed then zero else one)})}
              else binding) boolean_input.datatypes} in
          let native = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
              (chosen (Rust_functional.lower Rust_backend.defaults input))) in
          check "native Boolean is an alias to the actual host type"
            (contains (text native) "pub type Bit = bool;" && not (contains (text native) "enum Bit"));
          check "native Boolean cases recover host negation"
            (contains (text native) "!" && not (contains (text native) "false => true"));
          check "Boolean alias retains type and both constructor comments"
            (contains (text native) "Two computational values." && contains (text native) "The lower bit value."
             && contains (text native) "The upper bit value.");
          run_candidate native ("assert_eq!(flip(false), true); assert_eq!(flip(true), false);\n" ^
            "assert_eq!(twice(false), false); assert_eq!(twice(true), true);\n" ^
            "assert_eq!(unbox(boxed()), " ^ string_of_bool reversed ^ ");")) [false; true];
      List.iter (fun sibling ->
          let input = rust_input (if sibling then ["flip"; "twice"; "token_value"] else ["flip"; "twice"]) in
          let input = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
              if binding.destination.name = "Bit" then
                {binding with destination = {binding.destination with name = if sibling then "Bit" else "bool"};
                  representation = Some (Native_boolean {false_constructor = zero; true_constructor = one})}
              else if sibling && binding.destination.name = "Token" then
                {binding with destination = {binding.destination with name = "bool"}}
              else binding) input.datatypes} in
          let native = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults input))) in
          check "native Boolean aliases are immune to primitive-name shadowing"
            (contains (text native) ((if sibling then "type Bit" else "type bool") ^ " = ::core::primitive::bool;"));
          run_candidate native {|assert_eq!(flip(false), true); assert_eq!(flip(true), false);
assert_eq!(twice(false), false); assert_eq!(twice(true), true);|}) [false; true];
      let tuples = rust_input ["token_value"; "self_named_value"; "boxed"; "unbox"; "duo_constructor"; "duo_first"; "duo_flip"; "duplicate"] in
      let tuples = {tuples with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if List.length binding.constructors = 1 then {binding with representation = Some Tuple} else binding) tuples.datatypes} in
      let tuples = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults tuples))) in
      check "explicit tuples serialize as native aliases with exact arity syntax"
        (contains (text tuples) "type Token = ();" && contains (text tuples) "type Box = (Bit,);"
         && contains (text tuples) "type Duo = (Bit, Bit);" && contains (text tuples) "type Pair<T> = (T, T);"
         && not (contains (text tuples) "struct Pair"));
      check "tuple alias retains source type and constructor documentation"
        (contains (text tuples) "A two-field value." && contains (text tuples) "Builds the two-field value.");
      check "native tuple patterns also discard unused source fields"
        (contains (text tuples) ", _) = ");
      check "simple tuple and singleton selectors use native positional access"
        (contains (text tuples) ".0");
      run_candidate tuples {|let _: () = token_value(); let _: () = self_named_value();
let (first,) = boxed(); assert!(matches!(first, Bit::Zero));
assert!(matches!(unbox((Bit::One,)), Bit::One));
let (first, second) = duo_constructor(Bit::Zero, Bit::One);
assert!(matches!(duo_first((first, second)), Bit::Zero));
assert!(matches!(duo_flip((Bit::Zero, Bit::One)), Bit::One));
let (first, second) = duplicate(String::from("tuple")); assert_eq!(first, second);|};
      List.iter (fun record ->
          let generic = rust_input ["pair_first"] in
          let generic = {generic with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
              {binding with representation = Some (if record then Record
                [{name = "first"; visibility = Public; projection = None};
                 {name = "second"; visibility = Public; projection = None}] else Tuple)}) generic.datatypes} in
          let generic = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults generic))) in
          check "generic field projection does not require Clone"
            (not (contains (text generic) ": Clone"));
          run_candidate ~deny_unused:true generic
            ("let pair = " ^ (if record then "Pair { first: String::from(\"first\"), second: String::from(\"second\") }"
              else "(String::from(\"first\"), String::from(\"second\"))") ^
             "; assert_eq!(pair_first(pair), \"first\");")) [false; true];
      let data = candidate ["twice"; "boxed"; "unbox"; "make_spine"; "spine_tail"] in
      check "native recursive fields are linked" (contains (text data) "Link<Spine>");
      check "affine and Copy uses do not clone" (not (contains (text data) ".clone()"));
      let kept = candidate ["spine_keep"] in
      check "a matched linked field rebuilds its constructor without relinking"
        (contains (text kept) "Spine::Next(rest) => Spine::Next(rest)" && not (contains (text kept) "Link::new"));
      check "source docs arrive as Rust docs" (contains (text data) "/// Two computational values.");
      check "constructor docs arrive on variants" (contains (text data) "/// The lower bit value.");
      run_candidate data {|assert!(matches!(twice(Bit::Zero), Bit::Zero));
assert!(matches!(twice(Bit::One), Bit::One));
assert!(matches!(unbox(boxed()), Bit::Zero));
assert!(matches!(spine_tail(make_spine()), Spine::Stop));|};
      let generic = candidate ["duplicate_call"; "identity"] in
      check "Clone requirement propagates to generic callers" (contains (text generic) ": Clone");
      check "single-constructor data uses an ordinary tuple struct" (contains (text generic) "pub struct Pair<" && not (contains (text generic) "pub enum Pair"));
      run_candidate generic {|let Pair(a, b) = duplicate_call(String::from("owned"));
assert_eq!(a, "owned"); assert_eq!(b, "owned");
struct MoveOnly;
let _: MoveOnly = identity(MoveOnly);|};
      let second = candidate ["duplicate_second"] in
      check "generic names are scoped and clone requirements follow source variables"
        (contains (text second) "fn duplicate_second<T, U: Clone>"
         && contains (text second) "pub struct Pair<T>" && contains (text second) "-> Pair<U>");
      run_candidate second {|struct MoveOnly;
let Pair(first, second) = duplicate_second(MoveOnly, String::from("second"));
assert_eq!(first, "second"); assert_eq!(second, "second");|};
      let retained = candidate ["retain_spine"] in
      check "later use requires a clone before the first call" (contains (text retained) ".clone()");
      run_candidate retained {|let Pair(tail, original) = retain_spine(Spine::Next(link::Link::new(Spine::Stop)));
assert!(matches!(tail, Spine::Stop));
assert!(matches!(original, Spine::Next(_)));|};
      let units = candidate ["token_value"; "annotated_value"] in
      check "nullary single-constructor data uses unit structs" (contains (text units) "pub struct Token;"
          && contains (text units) "pub struct Annotated;");
      run_candidate units {|let Token = token_value(); let Annotated = annotated_value();|};
      let callbacks = candidate ["apply"; "repeat_apply"; "branch_apply"; "combine_apply"; "two_callbacks"] in
      check "single-use callbacks use FnOnce while repeated callbacks use Fn"
        (contains (text callbacks) "fn apply<F: FnOnce(Bit) -> Bit>"
         && contains (text callbacks) "fn repeat_apply<T, F: Fn(T) -> T>"
         && contains (text callbacks) "fn branch_apply<T, F: FnOnce(T) -> T>"
         && contains (text callbacks) "F1: FnOnce(");
      check "callback calls do not add allocation or Clone requirements"
        (not (contains (text callbacks) ".clone()") && not (contains (text callbacks) "Box"));
      run_candidate callbacks {|let captured = String::from("consume once");
assert!(matches!(apply(move |_| { drop(captured); Bit::One }, Bit::Zero), Bit::One));
let suffix = String::from("!");
assert_eq!(repeat_apply(move |value: String| value + &suffix, String::from("twice")), "twice!!");
let captured = String::from("one branch");
assert_eq!(branch_apply(Bit::Zero, move |value: String| { drop(captured); value }, String::from("kept")), "kept");
assert_eq!(combine_apply(|first: String, second: String| first + &second, String::from("a"), String::from("b")), "ab");
assert_eq!(two_callbacks(|value: String| value.len(), |size: usize| size + 1, String::from("abc")), 4);|};
      let partial_callbacks = candidate ["partial_to_once"; "partial_to_repeat"; "partial_captured_callback";
          "partial_generic"; "partial_generic_repeat"; "partial_generic_retained"] in
      check "partial helper callbacks use synchronous closures, not stored allocations"
        (not (contains (text partial_callbacks) "::std::rc::Rc"));
      run_candidate partial_callbacks {|assert!(matches!(partial_to_once(Bit::One, Bit::Zero), Bit::One));
assert!(matches!(partial_to_repeat(Bit::Zero, Bit::One), Bit::Zero));
let calls = ::std::cell::Cell::new(0);
let operation = |value| { calls.set(calls.get() + 1); value };
assert!(matches!(partial_captured_callback(operation, Bit::One, Bit::Zero), Bit::One));
assert_eq!(calls.get(), 1);
struct MoveOnly;
let MoveOnly = partial_generic(MoveOnly, ());
assert_eq!(partial_generic_repeat(String::from("repeat"), String::from("input")), "repeat");
let Pair(first, second) = partial_generic_retained(String::from("keep"), ());
assert_eq!(first, "keep"); assert_eq!(second, "keep");|};
      let named_partial = candidate ["partial_named_callback"] in
      run_candidate named_partial {|assert!(matches!(partial_named_callback(|value| value, Bit::Zero), Bit::One));|};
      let parameter_partial = candidate ["partial_parameter"; "partial_parameter_repeat"; "partial_parameter_retained"; "partial_stored"] in
      run_candidate parameter_partial {|struct MoveOnly;
let MoveOnly = partial_parameter(|value: MoveOnly, _: ()| value, MoveOnly, ());
assert_eq!(partial_parameter_repeat(|value: &String, _: String| value.clone(), String::from("held"), String::from("input")), "held");
let Pair(first, second) = partial_parameter_retained(|value: &String, _: String| value.clone(), &String::from("held"), String::from("input"));
assert_eq!(first, "held"); assert_eq!(second, "held");
let store = Binarystore::BinaryStore(::std::rc::Rc::new(|_, value| value));
assert!(matches!(partial_stored(store, Bit::Zero, Bit::One), Bit::One));|};
      check "partial callable parameters require already evaluated arguments"
        (match Rust_functional.lower Rust_backend.defaults (rust_input ["partial_parameter_nonlocal"]) with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      check "direct named callbacks refuse callable-return boundaries"
        (match Rust_functional.lower Rust_backend.defaults (rust_input ["direct_returning_callback"]) with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      check "partial callbacks refuse named callback values returning callables"
        (match Rust_functional.lower Rust_backend.defaults (rust_input ["partial_returning_callback"]) with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      (* A first-order argument of a partial callback is evaluated before
         the closure, which captures its value. *)
      Native_client.rust ~client:{|fn main() {
    assert!(matches!(partial_nonlocal(Bit::Zero, Bit::Zero), Bit::One));
    assert!(matches!(partial_nonlocal(Bit::One, Bit::Zero), Bit::Zero));
}|} (chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
        (chosen (Rust_functional.lower Rust_backend.defaults (rust_input ["partial_nonlocal"])))));
      let mapped_partial = rust_input ["partial_to_once"] in
      let helper = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.choose_first") mapped_partial.source.order).code.source in
      let origin = Source.whole (Source.make ~uri:"file:///partial-helper.toml" ~version:1 "mapped helper") in
      let contract = Mapping.{label = "mapped partial helper"; source = Some origin;
        statement = "The target implements the selected helper"} in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:helper
          ~target:["mapped"; "choose_first"] ~kind:Function ~contract) in
      let mapped = mapped_input (chosen (Mapping.make ~operations:[operation] ~representations:[])) mapped_partial in
      check "partial callbacks refuse externally mapped helpers"
        (match Rust_functional.lower Rust_backend.defaults mapped with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      let returned_partial = rust_input ["returned_partial"] in
      let helper = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.choose_first") returned_partial.source.order).code.source in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:helper
          ~target:["mapped"; "choose_first"] ~kind:Function ~contract) in
      let mapped = mapped_input (chosen (Mapping.make ~operations:[operation] ~representations:[])) returned_partial in
      check "returned partial helpers refuse externally mapped operations"
        (match Rust_functional.lower Rust_backend.defaults mapped with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      let named_partial = rust_input ["partial_named_callback"] in
      let flip = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.flip") named_partial.source.order).code.source in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:flip
          ~target:["mapped"; "flip"] ~kind:Function ~contract) in
      let mapped = mapped_input (chosen (Mapping.make ~operations:[operation] ~representations:[])) named_partial in
      check "partial callbacks refuse mapped named callback arguments"
        (match Rust_functional.lower Rust_backend.defaults mapped with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) problems
         | Ok _ -> false);
      let returning = rust_input ["get_stored"] in
      let getter = (List.find (fun (definition : Functional_program.definition) ->
          function_name definition.symbol = "ExportExample.get_stored") returning.source.order).code.source in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:getter
          ~target:["mapped"; "get_stored"] ~kind:Function ~contract) in
      let mapped = mapped_input (chosen (Mapping.make ~operations:[operation] ~representations:[])) returning in
      check "callable-return helpers refuse mapped operations"
        (match Rust_functional.lower Rust_backend.defaults mapped with
         | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.MappingCallable) problems
         | Ok _ -> false);
      let bit = (List.find (fun (binding : Functional_native.datatype_binding) ->
          binding.destination.name = "Bit") returning.datatypes).source in
      let representation = chosen (Mapping.external_representation (Theory.signature theory) ~source_type:bit
          ~target:["bool"] ~codecs:{Mapping.to_native = ["mapped"; "encode"]; from_native = ["mapped"; "decode"];
          constant_safe = false} ~contract) in
      let mapped = mapped_input (chosen (Mapping.make ~operations:[] ~representations:[representation])) returning in
      (match Rust_functional.lower Rust_backend.defaults mapped with
       | Error problems -> check ("callable-return helpers refuse nested mapped representations: " ^
           String.concat ", " (List.map Problem.text problems))
           (List.exists (fun problem -> problem.Problem.code = Problem.MappingCallable ||
                  problem.Problem.code = Problem.FunctionalMappingRepresentation) problems)
       | Ok _ -> check "callable-return helpers refuse nested mapped representations" false);
      let forwarding = candidate ["apply_call"; "repeat_via_apply"; "repeat_call"; "share_callback";
                                  "flipped_via_apply"; "duplicate_via_apply"] in
      check "forwarded callback traits propagate from actual callee requirements"
        (contains (text forwarding) "fn apply_call<F: FnOnce(Bit) -> Bit>"
         && contains (text forwarding) "fn repeat_call<T, F: Fn(T) -> T>"
         && contains (text forwarding) "two_callbacks(&operation, &operation, value)"
         && contains (text forwarding) "fn duplicate_via_apply<T: Clone>");
      run_candidate forwarding {|let captured = String::from("once");
assert!(matches!(apply_call(move |_| { drop(captured); Bit::One }, Bit::Zero), Bit::One));
let flip = |value| match value { Bit::Zero => Bit::One, Bit::One => Bit::Zero };
assert!(matches!(repeat_via_apply(flip, Bit::Zero), Bit::Zero));
let suffix = String::from("!");
assert_eq!(repeat_call(move |value: String| value + &suffix, String::from("twice")), "twice!!");
assert_eq!(share_callback(|value: String| value + "!", String::from("shared")), "shared!!");
assert!(matches!(flipped_via_apply(Bit::Zero), Bit::One));
let Pair(first, second) = duplicate_via_apply(String::from("item"));
assert_eq!(first, "item"); assert_eq!(second, "item");|};
      let closures = candidate ["inline_flip"; "inline_duplicate"; "inline_combine"; "inline_unbox"; "inline_repeat";
          "captured_apply"; "captured_repeat"; "captured_generic"; "captured_once"; "captured_generic_repeat"] in
      check "capture-free source lambdas use native closures with required local Clone bounds"
        (contains (text closures) "|item: Bit| match item {" && contains (text closures) "|left: T, right: U| Mapping"
         && contains (text closures) "fn inline_duplicate<T: Clone>");
      check "Copy captures use allocation-free move closures"
        (contains (text closures) "move |_ignored: Bit| value");
      check "consumed capture needs no Clone bound"
        (contains (text closures) "fn captured_once<T, U>(value: T, other: U) -> T");
      check "retained and repeated captures carry explicit Clone bounds and local copies"
        (contains (text closures) "fn captured_generic<T: Clone>"
         && contains (text closures) "fn captured_generic_repeat<T: Clone>"
         && contains (text closures) "let value = value.clone();\n            move |_ignored: T|");
      run_candidate closures {|assert!(matches!(inline_flip(Bit::Zero), Bit::One));
assert!(matches!(inline_repeat(Bit::One), Bit::One));
assert!(matches!(captured_apply(Bit::One), Bit::One));
assert!(matches!(captured_repeat(Bit::Zero), Bit::Zero));
assert_eq!(captured_generic(String::from("retained")), "retained");
assert_eq!(captured_generic_repeat(String::from("repeated")), "repeated");
let Pair(first, second) = inline_duplicate(String::from("copy"));
assert_eq!(first, "copy"); assert_eq!(second, "copy");
struct MoveOnly;
let MoveOnly = captured_once(MoveOnly, String::from("discarded"));
let MoveOnly = inline_unbox(Box(MoveOnly));
let Mapping(first, second) = inline_combine(String::from("left"), String::from("right"));
assert_eq!(first, "left"); assert_eq!(second, "right");|};
      let boxed_captures = candidate ["captured_boxed"; "captured_boxed_retained"; "captured_boxed_repeat"] in
      check "retained linked captures clone their link before entering the closure"
        (contains (text boxed_captures) "let rest = rest.clone();\n                    move |_ignored: Spine| rest.into_inner()");
      check "repeated boxed captures clone the contents on each callback invocation"
        (contains (text boxed_captures) "move |_ignored: Spine| (*rest).clone()");
      run_candidate boxed_captures {|assert!(matches!(captured_boxed(Spine::Next(link::Link::new(Spine::Stop))), Spine::Stop));
let Pair(first, second) = captured_boxed_retained(Spine::Next(link::Link::new(Spine::Next(link::Link::new(Spine::Stop)))));
assert!(matches!(first, Spine::Next(_))); assert!(matches!(second, Spine::Next(_)));
assert!(matches!(captured_boxed_repeat(Spine::Next(link::Link::new(Spine::Next(link::Link::new(Spine::Stop))))), Spine::Next(_)));|};
      let generic_captures = candidate ["captured_chain"; "captured_chain_retained"] in
      check "consumed generic boxed captures do not require Clone"
        (contains (text generic_captures) "fn captured_chain<T>(");
      check "retained generic boxed captures propagate the necessary Clone bound"
        (contains (text generic_captures) "fn captured_chain_retained<T: Clone>(");
      run_candidate generic_captures {|struct MoveOnly;
let result = captured_chain(Chain::Link(MoveOnly, link::Link::new(Chain::Link(MoveOnly, link::Link::new(Chain::End)))));
assert!(matches!(result, Chain::Link(MoveOnly, _)));
let Pair(first, second) = captured_chain_retained(Chain::Link(String::from("discarded"), link::Link::new(Chain::Link(String::from("retained"), link::Link::new(Chain::End)))));
assert!(matches!(first, Chain::Link(value, _) if value == "retained"));
assert!(matches!(second, Chain::Link(value, _) if value == "retained"));|};
      let callable_captures = candidate ["captured_callback"; "captured_callback_retained";
          "captured_callback_repeat"; "captured_callback_twice"; "captured_callback_forward"; "captured_callback_shared"] in
      check "single callable captures retain FnOnce without cloning callbacks or their input"
        (contains (text callable_captures) "fn captured_callback<T, F: FnOnce(T) -> T>"
         && contains (text callable_captures) "fn captured_callback_forward<T, F: FnOnce(T) -> T>"
         && not (contains (text callable_captures) ".clone()"));
      check "retained callable captures borrow the outer callback"
        (contains (text callable_captures) "let operation = &operation;\n                move |item: T|");
      check "repeated callback environments and repeated body calls propagate Fn"
        (contains (text callable_captures) "fn captured_callback_repeat<T, F: Fn(T) -> T>"
         && contains (text callable_captures) "fn captured_callback_twice<T, F: Fn(T) -> T>");
      run_candidate callable_captures {|let suffix = String::from(" once");
assert_eq!(captured_callback(move |value: String| value + &suffix, String::from("called")), "called once");
let consumed = String::from("consume environment");
struct MoveOnly;
let MoveOnly = captured_callback(move |value: MoveOnly| { drop(consumed); value }, MoveOnly);
let consumed = String::from("forward environment");
let MoveOnly = captured_callback_forward(move |value: MoveOnly| { drop(consumed); value }, MoveOnly);
let suffix = String::from("!");
let Pair(first, second) = captured_callback_retained(move |value: String| value + &suffix, String::from("first"), String::from("second"));
assert_eq!(first, "first!"); assert_eq!(second, "second!");
let suffix = String::from("!");
assert_eq!(captured_callback_repeat(move |value: String| value + &suffix, String::from("repeat")), "repeat!!");
let suffix = String::from("!");
assert_eq!(captured_callback_twice(move |value: String| value + &suffix, String::from("twice")), "twice!!");
let suffix = String::from("!");
let Pair(first, second) = captured_callback_shared(move |value: String| value + &suffix, String::from("first"), String::from("second"));
assert_eq!(first, "first!"); assert_eq!(second, "second!");|};
      let explicit_variant = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.duplicate"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."ExportExample.duplicate"]
file = "functional.rs"
[targets.rs.datatypes."ExportExample.pair α"]
form = "variant"
file = "functional.rs"
|})) in
      let generated = Generation.build ~registry:Backend.defaults
          ~target:(List.hd explicit_variant.targets) theory
          (Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[theory] theory ["ExportExample.duplicate"]) in
      check "explicit same-name variant generation succeeds" (Generation.successful generated);
      let variant = match generated.candidate with Some candidate -> candidate
        | None -> failwith (String.concat "; " (List.map Problem.text generated.problems)) in
      check "explicit Variant overrides the implicit tuple-struct convention"
        (contains (text variant) "pub enum Pair<" && contains (text variant) "Pair::Pair"
         && not (contains (text variant) "struct Pair"));
      run_candidate variant {|let Pair::Pair(first, second) = duplicate(String::from("explicit"));
assert_eq!(first, second);|};
      let renamed = rust_input ["duplicate"] in
      let renamed = {renamed with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          {binding with destination = {binding.destination with name = "Product"};
             constructors = List.map (fun (constant, _) -> constant, "Build") binding.constructors}) renamed.datatypes} in
      let renamed = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None) (chosen (Rust_functional.lower Rust_backend.defaults renamed))) in
      check "independently named constructor preserves the requested enum API"
        (contains (text renamed) "pub enum Product<" && contains (text renamed) "Product::Build");
      run_candidate renamed {|let Product::Build(first, second) = duplicate(String::from("named"));
assert_eq!(first, second);|};
      let roots = ["twice"; "boxed"; "boxed_spine"; "unbox_generic"; "mapping_value"; "chained"; "nested_value"; "copy_box"] in
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.rs]
profile = "rust-2024-v1"
|})) in
      let target = List.hd configuration.targets in
      let selected = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[theory]
          theory (List.map (fun name -> "ExportExample." ^ name) roots) in
      let generated = Generation.build ~registry:Backend.defaults ~target theory selected in
      check "Rust generation selects shared datatype schemes by default" (Generation.successful generated);
      let program = Functional_program.build theory (Plan.functional_selection selected) in
      let resolve target = chosen (Functional_configuration.resolve ~polymorphic_datatypes:true
          ~policy:Rust_functional.policy ~default_file:"functional.rs" ~datatype_name:Rust_functional.datatype_name
          ~constructor_name:Rust_functional.constructor_name theory target program) in
      let shared_input = resolve target in
      let events = ref [] in
      let shared = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower ~on_event:(fun event -> events := event :: !events) Rust_backend.defaults shared_input))) in
      let occurrences value part = let rec count index total =
          if index + String.length part > String.length value then total
          else if String.sub value index (String.length part) = part then count (index + String.length part) (total + 1)
          else count (index + 1) total in count 0 0 in
      let docs = (List.find (fun artifact -> artifact.Native.role = Documentation) shared.artifacts).contents in
      check "multiple concrete and schematic uses share one native container"
        (occurrences (text shared) "struct Box<T>" = 1
         && contains (text shared) "fn boxed() -> Box<Bit>"
         && contains (text shared) "fn boxed_spine() -> Box<Spine>"
         && contains (text shared) "fn unbox_generic<T>(" && contains (text shared) ": Box<T>) -> T"
         && contains (text shared) "struct Mapping<T, U>(pub T, pub U);");
      check "shared declarations preserve documentation once"
        (occurrences (text shared) "A shared container." = 1 && occurrences docs "## Box\n" = 1
         && occurrences docs "## Box (constructor)\n" = 1);
      check "shared recursive data receives indirection at its declared parameter type"
        (contains (text shared) "Link<Chain<T>>");
      check "concrete Copy instantiations still move or copy without Clone"
        (not (contains (text shared) ".clone()"));
      check "each actual shared constructor retains its lowering event"
        (List.for_all (fun (datatype : Functional_ir.datatype) -> List.for_all (fun (constructor : Functional_ir.constructor) ->
             List.exists (fun (event : Functional_native.event) -> event.state = Lowered &&
                 Kernel.term_equal event.constant constructor.constant) !events) datatype.constructors) program.datatypes);
      run_candidate shared {|assert!(matches!(unbox_generic(boxed()), Bit::Zero));
assert!(matches!(unbox_generic(boxed_spine()), Spine::Next(_)));
let Mapping(spine, bit) = mapping_value();
assert!(matches!(spine, Spine::Next(_))); assert!(matches!(bit, Bit::Zero));
assert!(matches!(chained(), Chain::Link(Bit::One, _)));
let Nested(Box(bit)) = nested_value(); assert!(matches!(bit, Bit::One));
let Pair(first, second) = copy_box(boxed());
assert!(matches!(unbox_generic(first), Bit::Zero));
assert!(matches!(unbox_generic(second), Bit::Zero));
fn require_copy<T: Copy>(_: T) {}
require_copy(boxed()); require_copy(nested_value());
struct MoveOnly; let Box(_) = Box(MoveOnly);|};
      let refused code result = match result with Error problems -> List.exists (fun p -> p.Problem.code = code) problems | Ok _ -> false in
      let first = List.find (fun (binding : Functional_native.datatype_binding) ->
          binding.destination.name = "Box" && not (Kernel.type_equal binding.source (Option.get binding.scheme))) shared_input.datatypes in
      let replace_first replacement = {shared_input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if Kernel.type_equal binding.source first.source then replacement else binding) shared_input.datatypes} in
      check "Rust refuses forged schemes" (refused Problem.FunctionalRepresentation
          (Rust_functional.lower Rust_backend.defaults (replace_first {first with scheme = Some first.source})));
      check "Rust refuses mixed instance and generic layouts" (refused Problem.FunctionalRepresentation
          (Rust_functional.lower Rust_backend.defaults (replace_first {first with scheme = None})));
      let hidden = {shared_input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if binding.destination.name = "Spine" then {binding with destination = {binding.destination with visibility = Private}} else binding) shared_input.datatypes} in
      check "public generic Rust applications expose their actual arguments"
        (refused Problem.FunctionalVisibility (Rust_functional.lower Rust_backend.defaults hidden));
      check "public Rust schemes permit private helper instantiations"
        (Result.is_ok (Rust_functional.lower Rust_backend.defaults {hidden with values = List.map (fun (binding : Layout.binding) ->
             {binding with destination = {binding.destination with visibility = Private}}) hidden.values}));
      let named_configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.datatypes."ExportExample.box ExportExample.bit"]
generic = true
name = "Container"
constructors = [["ExportExample.Box", "Build"]]
|})) in
      let named = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults (resolve (List.hd named_configuration.targets))))) in
      check "Rust generic profile overrides address the whole admitted declaration"
        (occurrences (text named) "enum Container<T>" = 1 && contains (text named) "Container::Build");
      run_candidate named {|let Container::Build(Bit::Zero) = boxed() else { panic!("wrong bit") };
let Container::Build(Spine::Next(_)) = boxed_spine() else { panic!("wrong spine") };|};
      let modules = {shared_input with
        values = List.map (fun (binding : Layout.binding) ->
            let name = Layout.basename binding.constant in
            let destination = match name with
              | "boxed" -> {binding.destination with name = "new"; modules = ["api"; "bits"]}
              | "boxed_spine" -> {binding.destination with name = "new"; modules = ["api"; "spines"]}
              | "flip" -> {binding.destination with modules = ["operations"]; visibility = Crate}
              | _ when binding.destination.visibility = Public -> {binding.destination with modules = ["api"]}
              | _ -> binding.destination in
            {binding with destination}) shared_input.values;
        datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
            let modules = match binding.destination.name with "Bit" -> ["model"; "bits"]
              | "Box" -> ["model"; "containers"] | _ -> ["model"] in
            {binding with destination = {binding.destination with modules}}) shared_input.datatypes} in
      let in_modules = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults modules))) in
      check "Rust modules honor nested placement and exact repeated item names"
        (contains (text in_modules) "pub mod api" && contains (text in_modules) "pub mod model"
         && contains (text in_modules) "pub(crate) mod operations"
         && occurrences (text in_modules) "pub fn new()" = 2
         && contains (text in_modules) "super::operations::flip"
         && contains (text in_modules) "crate::make_spine()");
      let module_docs = (List.find (fun artifact -> artifact.Native.role = Documentation) in_modules.artifacts).contents in
      check "documentation retains qualified module destinations" (contains module_docs "## model::containers::Box\n");
      run_candidate in_modules {|use model::bits::Bit;
assert!(matches!(api::twice(Bit::One), Bit::One));
assert!(matches!(api::unbox_generic(api::bits::new()), Bit::Zero));
assert!(matches!(api::unbox_generic(api::spines::new()), model::Spine::Next(_)));
let model::Pair(first, second) = api::copy_box(api::bits::new());
assert!(matches!(api::unbox_generic(first), Bit::Zero));
assert!(matches!(api::unbox_generic(second), Bit::Zero));|};
      let type_name_module = {modules with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if binding.destination.name = "Box" then
            {binding with destination = {binding.destination with modules = ["api"; "T"]}} else binding) modules.datatypes} in
      let type_name_module = chosen (Rust_functional.serialize Rust_backend.defaults ~linker:(fun _ -> None)
          (chosen (Rust_functional.lower Rust_backend.defaults type_name_module))) in
      check "native type parameters cannot shadow a configured module path"
        (contains (text type_name_module) "fn unbox_generic<U>(" && contains (text type_name_module) "T::Box<U>");
      run_candidate type_name_module {|struct MoveOnly;
let _: MoveOnly = api::unbox_generic(api::T::Box(MoveOnly));|};
      let private_sibling = {modules with values = List.map (fun (binding : Layout.binding) ->
          if Layout.basename binding.constant = "flip" then
            {binding with destination = {binding.destination with visibility = Private}} else binding) modules.values} in
      check "private Rust sibling helpers are refused without widening their visibility"
        (refused Problem.FunctionalVisibility (Rust_functional.lower Rust_backend.defaults private_sibling));
      let collision = {modules with values = List.map (fun (binding : Layout.binding) ->
          if Layout.basename binding.constant = "make_spine" then
            {binding with destination = {binding.destination with name = "model"}} else binding) modules.values} in
      check "Rust module and item namespace collisions are explained"
        (refused Problem.FunctionalName (Rust_functional.lower Rust_backend.defaults collision));
      let invalid = {modules with values = List.map (fun (binding : Layout.binding) ->
          {binding with destination = {binding.destination with modules = ["self"]}}) modules.values} in
      check "Rust module path segments use the target identifier policy"
        (refused Problem.FunctionalName (Rust_functional.lower Rust_backend.defaults invalid)));

  run "functional Rust refuses unsupported callable and layout representations" (fun () ->
      let refused code result = match result with Error problems -> List.exists (fun problem -> problem.Problem.code = code) problems | Ok _ -> false in
      check "a returned callback parameter is a returned callable"
        (Result.is_ok (Rust_functional.lower Rust_backend.defaults (rust_input ["callback_return"])));
      check "higher-order function items need an additional callable representation"
        (refused Problem.FunctionalHigherOrder (Rust_functional.lower Rust_backend.defaults (rust_input ["higher_callback"])));
      check "recursive functions need operational evidence"
        (refused Problem.FunctionalRecursion (Rust_functional.lower Rust_backend.defaults (rust_input ["wrapped"])));
      let input = rust_input ["twice"] in
      check "all representations must be placed" (refused Problem.FunctionalLayout (Rust_functional.lower Rust_backend.defaults {input with datatypes = []}));
      check "public APIs cannot expose private types" (refused Problem.FunctionalVisibility (Rust_functional.lower Rust_backend.defaults
        {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          {binding with destination = {binding.destination with visibility = Private}}) input.datatypes}));
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "native Rust lowering shares request budget"
        (try ignore (Rust_functional.lower ~control Rust_backend.defaults input); false with Search_control.Resource_limit _ -> true));

  (* A call's sole argument is laid out both on the call's line and
     overflowed; printing each way afresh would take steps exponential in
     the depth of a chain of such calls, and exhaust the budget. *)
  run "a chain of sole-argument calls prints in Rust in steps linear in its depth" (fun () ->
      let program = chosen (Rust_functional.lower Rust_backend.defaults (rust_input ["flipped"])) in
      let control = Search_control.start {Search_control.default with max_steps = 4 * chain_depth} in
      let candidate = chosen (Rust_functional.serialize ~control Rust_backend.defaults ~linker:(fun _ -> None) program) in
      let text = (List.find (fun artifact -> artifact.Native.role = Source) candidate.artifacts).contents in
      check "the chain is printed" (contains text "flip(flip(flip(value)))"));

  run "functional generation resolves real helper and datatype layouts" (fun () ->
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.twice"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."ExportExample.twice"]
name = "twice_bit"
parameters = ["input_flag"]
[targets.rs.datatypes."ExportExample.bit"]
name = "Flag"
constructors = [["ExportExample.Zero", "Off"], ["ExportExample.One", "On"]]
|})) in
      let target = List.hd configuration.targets in
      let plan = Plan.build ~registry:Backend.defaults ~profile:target.profile ~contexts:[theory] theory configuration.roots in
      let events = ref [] in
      let result = Generation.build ~on_functional_event:(fun event -> events := event :: !events)
          ~registry:Backend.defaults ~target theory plan in
      check "complete functional candidate" (Generation.successful result);
      let candidate = Option.get result.candidate in
      let code = (List.find (fun artifact -> artifact.Native.role = Source) candidate.artifacts).contents in
      check "native configured types and variants" (contains code "pub enum Flag" && contains code "Flag::Off" && contains code "Flag::On");
      check "public API, private shared helper" (contains code "pub fn twice_bit" && contains code "fn flip" && not (contains code "pub fn flip"));
      check "configured parameter reaches the native API" (contains code "pub fn twice_bit(input_flag: Flag)" && contains code "flip(flip(input_flag))");
      let bad_parameters = {target with symbols = List.map (fun (symbol : Profile.symbol) -> {symbol with parameters = Some ["gen"]}) target.symbols} in
      let bad_parameters = Generation.build ~registry:Backend.defaults ~target:bad_parameters theory plan in
      check "invalid configured parameters retain their source location" (List.exists (fun problem ->
          problem.Problem.code = Problem.LayoutParameters && Option.is_some problem.primary) bad_parameters.problems);
      check "source clauses visible in detailed progress" (List.exists (fun (event : Functional_program.event) ->
          match event.recovery with Some (Proving_leaf _) -> true | _ -> false) !events);
      let report = Generation.json result in
      check "functional proof claims remain source-only" (Graded_wire.Json.member "sourceCertified" report = Graded_wire.Json.Bool true &&
          Graded_wire.Json.member "certified" report = Graded_wire.Json.Bool false);
      check "every emitted helper and constructor retains a native terminal state"
        (List.length result.native_states = 4 && List.for_all (fun (event : Functional_native.event) -> event.state = Serialized) result.native_states);
      let bad = {target with datatypes = List.map (fun (spec : Profile.datatype) -> {spec with constructors = ["missing", "Off"]}) target.datatypes} in
      let refused = Generation.build ~registry:Backend.defaults ~target:bad theory plan in
      check "unknown constructor overrides fail at the configured source" (List.exists (fun problem ->
          problem.Problem.code = Problem.FunctionalConstructor && Option.is_some problem.primary) refused.problems);
      check "configuration failures still finish every discovered native item"
        (List.length refused.native_states = 4 && List.for_all (fun (event : Functional_native.event) ->
             event.state = Blocked && not (List.is_empty event.problems)) refused.native_states);
      let recursive = Plan.build ~registry:Backend.defaults ~profile:target.profile ~contexts:[theory] theory ["ExportExample.wrapped"] in
      let recursive_target = {target with symbols = []; datatypes = []} in
      let native_events = ref [] in
      let recursive = Generation.build ~registry:Backend.defaults ~target:recursive_target theory recursive
          ~on_native_event:(fun event -> native_events := event :: !native_events) in
      check "recursive functions and their callers are retained in native failure tracing"
        (List.for_all (fun name -> List.exists (fun (event : Functional_native.event) ->
             fst (Syntax.destruct_constant event.constant) = "ExportExample." ^ name && event.state = Blocked
             && event.cause = Some Functional_native.Generation_failure
             && List.exists (fun problem -> problem.Problem.code = Problem.FunctionalRecursion) recursive.problems)
             recursive.native_states) ["alternate"; "wrapped"]);
      check "the progress stream matches the complete recursion failure ledger"
        (List.length !native_events = List.length recursive.native_states);
      let repeated = Generation.build ~registry:Backend.defaults ~target theory plan in
      check "the sole generation path applies functional layouts deterministically"
        (Generation.successful repeated &&
         (Option.get repeated.candidate).artifacts = (Option.get result.candidate).artifacts);
      let mixed = Plan.build ~registry:Backend.defaults ~profile:target.profile ~contexts:[theory] theory ["ExportExample.higher_callback"; "ExportExample.twice"] in
      let failed = Generation.build ~registry:Backend.defaults ~target theory mixed in
      check "native failure identifies the actual unsupported source declaration"
        (List.exists (fun (event : Functional_native.event) -> event.state = Failed &&
            fst (Syntax.destruct_constant event.constant) = "ExportExample.higher_callback" &&
            List.exists (fun problem -> problem.Problem.code = Problem.FunctionalHigherOrder) event.problems) failed.native_states);
      check "other native declarations are blocked and source proofs survive"
        (List.exists (fun (event : Functional_native.event) -> event.state = Blocked) failed.native_states &&
          Graded_wire.Json.member "sourceCertified" (Generation.json failed) = Graded_wire.Json.Bool true));

  run "wrong functional presentations cannot obtain correspondence" (fun () ->
      let node = find (plan ["ExportExample.flip"]) "flip" in
      let symbol = match node.constant with Kernel.Constant (symbol, _) -> symbol | _ -> assert false in
      let entry = Option.get (Code_registry.find (Theory.environment theory).code symbol) in
      let wrong = Kernel.make_constant (Theory.signature theory) ("ExportExample.Zero", []) in
      let presentation = {entry.presentation with clauses = List.map (fun (clause : Match_spec.clause) ->
          {clause with body = wrong}) entry.presentation.clauses} in
      check "changed semantics rejected"
        (Result.is_error (Functional_lower.compile ~presentation ~equations:node.equations theory node.constant)));

  run "functional refinements check semantics and parameter scope" (fun () ->
      let get name =
        let node = find (plan ["ExportExample." ^ name]) name in
        match Functional_lower.compile ~equations:node.equations theory node.constant with
        | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      let identity = get "identity" in
      let parameter = List.hd identity.parameters in
      check "source-level replacement reconstructed"
        (Result.is_ok (Functional_lower.refine theory identity parameter));
      let fresh = Kernel.make_variable ("outside", Kernel.type_of parameter) in
      check "out-of-scope proposal rejected" (match Functional_lower.refine theory identity fresh with
        | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.ExpressionScope) problems
        | Ok _ -> false);
      let flip = get "flip" in
      let zero = Kernel.make_constant (Theory.signature theory) ("ExportExample.Zero", []) in
      check "wrong replacement rejected" (Result.is_error (Functional_lower.refine theory flip zero));
      check "open evidence rejected" (match Functional_lower.refine ~equations:[Conversion.assumption Syntax.truth_term] theory identity parameter with
        | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.EquationOpen) problems
        | Ok _ -> false));

  run "selected equations supply the functional implementation body" (fun () ->
      let node = find (plan ["ExportExample.twice"]) "twice" in
      let equations = (Theory.fact theory (Ident.of_string "ExportExample.twice_identity")).theorems in
      let origin = {Equation_bundle.label = "ExportExample.twice_identity"; source = None} in
      let select equations = match Equation_bundle.entry (Theory.signature theory) ~constant:node.constant ~equations ~origin with
        | Ok entry -> entry | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      let entry = select equations in
      let presentation = match Equation_bundle.presentation (Theory.syntax theory) entry with
        | Ok presentation -> presentation | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      check "optimized body uses the selected argument" (match (List.hd presentation.clauses).body with Kernel.Variable _ -> true | _ -> false);
      let recovered = match Functional_lower.compile ~presentation ~equations theory node.constant with
        | Ok result -> result | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      check "selected implementation has checked correspondence"
        (Kernel.Signature.admits (Theory.signature theory) recovered.correspondence);
      let flip_node = find (plan ["ExportExample.flip"]) "flip" in
      let constructor_entry = match Equation_bundle.entry (Theory.signature theory) ~constant:flip_node.constant
          ~equations:flip_node.equations ~origin with
        | Ok entry -> entry | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      let constructor_presentation = match Equation_bundle.presentation (Theory.syntax theory) constructor_entry with
        | Ok presentation -> presentation | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      check "selected constructor clauses reconstruct correspondence"
        (Result.is_ok (Functional_lower.compile ~presentation:constructor_presentation ~equations:flip_node.equations theory flip_node.constant));
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "selected presentation shares the work budget"
        (try ignore (Equation_bundle.presentation ~control (Theory.syntax theory) constructor_entry); false
         with Search_control.Resource_limit _ -> true);
      let variable = List.hd recovered.parameters in
      let flip = flip_node.constant in
      let argument = Kernel.make_application (flip, variable) in
      let theorem = Logic.specialise argument (List.hd equations) |> Logic.generalise variable in
      check "non-constructor input applications are refused" (match Equation_bundle.presentation (Theory.syntax theory) (select [theorem]) with
        | Error problems -> List.exists (fun problem -> problem.Problem.code = Problem.EquationPattern) problems
        | Ok _ -> false));

  run "functional recovery keeps control and callback failures distinct" (fun () ->
      let node = find (plan ["ExportExample.flip"]) "flip" in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "shared resource exhaustion propagates"
        (try ignore (Functional_lower.compile ~control ~equations:node.equations theory node.constant); false
         with Search_control.Resource_limit _ -> true);
      check "callback faults are not reported as rejected mathematics"
        (try ignore (Functional_lower.compile ~on_event:(fun _ -> failwith "trace callback")
                       ~equations:node.equations theory node.constant); false
         with Failure message -> message = "trace callback"));

  run "lawful datatype forms bind actual constructors and complete field slots" (fun () ->
      let input = functional_input ["duo_constructor"] in
      let duo = List.find (fun (binding : Functional_native.datatype_binding) ->
          binding.destination.name = "duo") input.datatypes in
      let replace representation = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if Kernel.type_equal binding.source duo.source then {binding with representation = Some representation}
          else binding) input.datatypes} in
      let field name = {Functional_native.name; visibility = Layout.Public; projection = None} in
      let refused code result = match result with Error problems -> List.exists (fun p -> p.Problem.code = code) problems | Ok _ -> false in
      check "two actual fields admit a record layout"
        (Result.is_ok (Datatype_layout.build (replace (Record [field "first"; field "second"]))));
      check "record slot omissions refused" (refused Problem.FunctionalRepresentation
          (Datatype_layout.build (replace (Record [field "first"]))));
      check "duplicate field names refused" (refused Problem.FunctionalName
          (Datatype_layout.build (replace (Record [field "same"; field "same"]))));
      check "single constructor admits tuples" (Result.is_ok (Datatype_layout.build (replace Tuple)));
      check "explicit tuples reach the OCaml consumer"
        (Result.is_ok (Ocaml_functional.lower Ocaml_backend.defaults (replace Tuple)));
      let bit = List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "bit") input.datatypes in
      let polarity false_constructor true_constructor = {input with datatypes = List.map (fun (binding : Functional_native.datatype_binding) ->
          if Kernel.type_equal binding.source bit.source then
            {binding with representation = Some (Native_boolean {false_constructor; true_constructor})}
          else binding) input.datatypes} in
      let first = fst (List.nth bit.constructors 0) and second = fst (List.nth bit.constructors 1) in
      check "native Boolean binds explicit constructor polarity"
        (Result.is_ok (Datatype_layout.build (polarity first second)));
      check "reversing explicit polarity is a lawful distinct layout"
        (Result.is_ok (Datatype_layout.build (polarity second first)));
      check "duplicated polarity refused" (refused Problem.FunctionalRepresentation
          (Datatype_layout.build (polarity first first)));
      check "foreign constructor identity refused" (refused Problem.FunctionalRepresentation
          (Datatype_layout.build (polarity first (fst (List.hd duo.constructors))))));

  run "datatype profile forms reject incomplete and incompatible settings" (fun () ->
      let configuration tail = {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.duo_constructor"]
[targets.ml]
profile = "ocaml-5.5-v1"
[targets.ml.datatypes."ExportExample.duo"]
|} ^ tail in
      let form tail = (List.hd (List.hd (chosen (Profile.parse (source (configuration tail)))).targets).datatypes).form in
      check "explicit tables default to explicit variants" (form "" = Profile.Variant);
      check "record field order and privacy retained"
        (form "form = 'record'\nfields = [['left', 'private'], ['right', 'public']]" =
         Profile.Record [{name = "left"; visibility = Private; projection = None}; {name = "right"; visibility = Public; projection = None}]);
      check "tuple form retained" (form "form = 'tuple'" = Profile.Tuple);
      let target = List.hd (chosen (Profile.parse (source (configuration "form = 'record'\nfields = [['left', 'private'], ['right', 'public']]")))).targets in
      let input = functional_input ["duo_constructor"] in
      let resolved = chosen (Functional_configuration.resolve ~policy:Ocaml_backend.policy ~default_file:"functional.ml"
          ~datatype_name:Ocaml_functional.datatype_name ~constructor_name:Ocaml_functional.constructor_name
          theory target input.source) in
      let duo = List.find (fun (binding : Functional_native.datatype_binding) -> binding.destination.name = "duo") resolved.datatypes in
      check "explicit form and original configuration origin retained"
        (Option.is_some duo.layout_source && duo.representation = Some (Record
          [{name = "left"; visibility = Private; projection = None}; {name = "right"; visibility = Public; projection = None}]));
      check "implicit dependency layouts remain distinguishable"
        (List.exists (fun (binding : Functional_native.datatype_binding) -> binding.representation = None) resolved.datatypes);
      List.iter (fun tail -> check "incomplete or incompatible form refused"
          (Result.is_error (Profile.parse (source (configuration tail)))))
        ["form = 'record'"; "form = 'tuple'\nfields = []"; "fields = []";
         "form = 'native_boolean'\nfalse_constructor = 'Zero'";
         "form = 'tuple'\nconstructors = [['Duo', 'Other']]";
         "form = 'variant'\ntrue_constructor = 'One'"; "form = 'struct'"]);

  run "record projection receipts revalidate at each shared datatype instance" (fun () ->
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.boxed"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.datatypes."ExportExample.box ExportExample.bit"]
generic = true
form = "record"
fields = [["value", "public", "ExportExample.unbox_generic"]]
|})) in
      let input = functional_input ["boxed"; "boxed_spine"; "unbox_generic"] in
      let input = chosen (Functional_configuration.resolve ~polymorphic_datatypes:true ~policy:Rust_functional.policy
          ~default_file:"functional.rs" ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
          theory (List.hd configuration.targets) input.source) in
      let layout = chosen (Datatype_layout.build input) in
      let boxes = List.filter (fun (group : Datatype_layout.group) -> group.binding.destination.name = "Box") (Datatype_layout.groups layout) in
      check "all concrete and schematic instances share the checked projection family"
        (match boxes with [group] -> List.length group.instances >= 3 &&
            (match group.binding.representation with Some (Record [field]) -> Option.is_some field.projection
              && Functional_native.field_documentation input group.binding field = None | _ -> false)
         | _ -> false));

  run "profiles and compiler compatibility are explicit" (fun () ->
      let parsed = match Profile.parse (source profile) with Ok parsed -> parsed | Error problems -> failwith (String.concat "; " (List.map Problem.text problems)) in
      check "both targets parsed" (List.length parsed.targets = 2);
      check "constructive default" (World.equal parsed.world World.intuitionistic);
      check "minimum accepted but not falsely tested" (Compatibility.compiler Compatibility.ocaml (Compatibility.version "5.5.1") = Ok false);
      check "older compiler refused" (Result.is_error (Compatibility.compiler Compatibility.rust (Compatibility.version "1.91.0")));
      let version = Compatibility.version in
      check "build qualifier read and kept" ((version "5.5.1+flambda").qualifier = "+flambda"
                                             && Compatibility.version_string (version "5.5.1+flambda") = "5.5.1+flambda");
      check "build qualifier meets its release's minimum" (Compatibility.compiler Compatibility.ocaml (version "5.5.1+flambda") = Ok false);
      check "a later nightly meets the minimum" (Result.is_ok (Compatibility.compiler Compatibility.rust (version "1.93.0-nightly")));
      check "a pre-release precedes its release" (Compatibility.compare_version (version "5.6.0~alpha1") (version "5.6.0") < 0
                                                  && Compatibility.compare_version (version "5.6.0~alpha1") (version "5.5.9") > 0);
      check "a pre-release of the minimum is refused" (Result.is_error (Compatibility.compiler Compatibility.rust (version "1.92.0-beta.3")));
      check "a build qualifier does not reorder" (Compatibility.compare_version (version "5.5.1+flambda") (version "5.5.1") = 0);
      let tested = Compatibility.make ~id:"t" ~backend:"ocaml" ~semantic_model:None ~edition:None ~minimum:"5.5.0"
          ~tested:["5.5.1"] ~capabilities:[] in
      check "an exact tested release matches" (Compatibility.compiler tested (version "5.5.1") = Ok true);
      check "a qualified build of a tested release is not that release" (Compatibility.compiler tested (version "5.5.1+flambda") = Ok false);
      let shape = "expected major.minor[.patch][+build|~pre|-pre], not " in
      List.iter (fun (text, expected) ->
          invalid_with ("malformed version " ^ text ^ " refused") expected (fun () -> version text))
        ["5", shape ^ "5"; "5.5.1+", "empty compiler version qualifier in 5.5.1+"; "+flambda", shape ^ "+flambda";
         "5.x.1", "invalid compiler version x"; "5.5.1.2", shape ^ "5.5.1.2"; "", shape];
      check "edition explicit" (Compatibility.rust.edition = Some "2024");
      check "unavailable semantics explicit" (Option.is_none Compatibility.rust.semantic_model);
      check "missing capability rejected" (Result.is_error (Compatibility.require Compatibility.ocaml ["arbitrary-ffi"]));
      let capacity backend profile storage_bits =
        let (module B : Backend.S) = Option.get (Backend.find Backend.defaults backend) in
        B.unsigned_capacity ~profile ~storage_bits in
      check "OCaml int holds 62 bits and the boxed containers their width"
        (List.map (capacity "ocaml" Compatibility.ocaml) [16; 32; 63; 64] = [None; Some 32; Some 62; Some 64]);
      check "Rust primitives hold their width"
        (List.map (capacity "rust" Compatibility.rust) [8; 16; 32; 63; 64; 128] = [Some 8; Some 16; Some 32; None; Some 64; None]);
      check "a foreign profile has no container" (capacity "ocaml" Compatibility.rust 64 = None);
      List.iter (fun text -> check "invalid profile rejected" (Result.is_error (Profile.parse (source text))))
        [profile ^ "\nunknown = true"; "version = 1\nversion = 1"; "version = 2";
         "ver+sion = 1";
         profile ^ "\n[targets.rs]\nprofile = 'rust-2024-v1'";
         "version = 1\ntheories = [\"ExportExample\"]\nroots = []"];
      let remaining = String.sub profile (String.length "version = 1")
          (String.length profile - String.length "version = 1") in
      List.iter (fun spelling -> check "non-TOML integer rejected"
          (Result.is_error (Profile.parse (source ("version = " ^ spelling ^ remaining))))) ["01"; "+01"; "-01"]);

  run "source package selectors retain individual quoted ranges" (fun () ->
      let text = profile ^ "\nmappings = [\n 'First.view',\n \"Second.view\",\n]\n" in
      let parsed = chosen (Profile.parse (source text)) in
      let target = List.find (fun (target : Profile.target) -> target.name = "rs") parsed.targets in
      check "source names retain their configured order"
        (List.map (fun (selection : Profile.mapping_selection) -> selection.package) target.mappings = ["First.view"; "Second.view"]);
      check "each source range covers its own complete quoted string"
        (List.map (fun (selection : Profile.mapping_selection) -> Source.slice selection.source) target.mappings
         = ["'First.view'"; "\"Second.view\""]);
      check "pending package selections are located before generation"
        (match Mapping_configuration.pending target with [problem] ->
           Option.map Source.slice problem.primary = Some "'First.view'" | _ -> false);
      List.iter (fun contents -> check "package selectors require a string array"
          (Result.is_error (Profile.parse (source (profile ^ "\nmappings = " ^ contents)))))
        ["'First.view'"; "[1]"; "[['First.view']]"]);

  run "profile strings and input obey TOML Unicode boundaries" (fun () ->
      let quoted contents = profile ^ "\n[targets.extra]\nprofile = " ^ contents ^ "\n" in
      List.iter (fun contents -> check "invalid string rejected"
          (Result.is_error (Profile.parse (source (quoted contents)))))
        ["'raw\000control'"; "\"\\ud800\""; "\"\\ud834\\udd1e\"";
         "\"slash\\/escape\""];
      check "bare carriage return rejected" (Result.is_error (Profile.parse (source (profile ^ "\r"))));
      check "CRLF accepted" (Result.is_ok (Profile.parse (source (String.concat "\r\n" (String.split_on_char '\n' profile)))));
      check "scalar escape accepted" (Result.is_ok (Profile.parse (source (quoted "\"\\u03b1\"")))));

  run "profile reader bounds input and diagnoses malformed encoding" (fun () ->
      let file = Filename.temp_file "graded-profile-" ".toml" in
      Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
          let read text =
            Out_channel.with_open_bin file (fun channel -> Out_channel.output_string channel text);
            In_channel.with_open_bin file (Profile.read ~uri:file) in
          let message text expected = match read text with
            | Ok _ -> check "malformed profile rejected" false
            | Error problems -> check "specific input diagnosis"
                (List.exists (fun p -> String.equal p.Problem.message expected) problems) in
          message (profile ^ "\255") "profile is not valid UTF-8";
          message (String.make 1_048_576 ' ' ^ "α") "profile exceeds 1 MiB";
          check "valid file read" (Result.is_ok (read profile))));

  run "named implementations and dotted tables are explicit configuration" (fun () ->
      let text = {|version = 1
theories = ['ExportExample']
roots = ['ExportExample.identity']
implementations.fast.constant = 'ExportExample.identity'
implementations.fast.equations = ['ExportExample.identity.def']
targets.ml.profile = 'ocaml-5.5-v1'
targets.ml.implementations = ['fast']
|} in
      let parsed = match Profile.parse (source text) with Ok parsed -> parsed
        | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "implicit target table retained" (List.length parsed.targets = 1);
      check "target selection retained" ((List.hd parsed.targets).implementations = ["fast"]);
      check "implicit implementation table retained" (List.length parsed.implementations = 1);
      let unknown = profile ^ "\n[targets.extra]\nprofile = 'rust-2024-v1'\nimplementations = ['missing']" in
      check "unknown selection refused" (Result.is_error (Profile.parse (source unknown)));
      let empty = profile ^ "\n[implementations.empty]\nconstant = 'ExportExample.identity'\nequations = []" in
      check "empty implementation refused" (Result.is_error (Profile.parse (source empty))));

  run "a third backend needs no frontend dispatch change" (fun () ->
      let backends = Backend.register Backend.defaults (module Toy) in
      check "registered" (List.mem "test-language" (Backend.names backends));
      check "planned" (Plan.successful (Plan.build ~registry:backends ~profile:"test-v1" ~contexts:[theory] theory ["ExportExample.flip"])));

  run "one backend can configure distinct language profiles independently" (fun () ->
      let configured = ref [] in
      let module Versioned = struct
        include Toy
        let id = "versioned"
        let profiles = List.map (fun (id, edition) ->
            Compatibility.make ~id ~backend:"versioned" ~semantic_model:None ~edition
              ~minimum:"1.0" ~tested:[] ~capabilities:[])
            ["versioned-legacy", None; "versioned-next", Some "next"]
        let toolchain = Toolchain.make ~backend:id ~program:"test-compiler" ~arguments:["--version"]
            ~parse:(fun _ -> Ok (Compatibility.version "1.0"))
        let settings ~profile _ = configured := profile.Compatibility.id :: !configured; Ok ()
        let requirements ~profile _ = if profile.Compatibility.edition = Some "next" then ["next-feature"] else []
      end in
      let registry = Backend.register Backend.defaults (module Versioned) in
      let legacy = Plan.build ~registry ~profile:"versioned-legacy" ~contexts:[theory] theory ["ExportExample.identity"] in
      let next = Plan.build ~registry ~profile:"versioned-next" ~contexts:[theory] theory ["ExportExample.identity"] in
      check "requirements depend on the selected edition"
        (Plan.successful legacy && (find next "identity").state = Failed &&
         List.exists (fun problem -> contains problem.Problem.message "next-feature") (find next "identity").problems);
      let target = List.hd (chosen (Profile.parse (source profile))).targets in
      let target = {target with Profile.profile = "versioned-legacy"} in
      let generation = Generation.build ~registry ~target theory legacy in
      ignore (Native_validation.run ~registry ~target ~directory:"." generation);
      check "generation and compiler validation receive the same selected profile"
        (!configured = ["versioned-legacy"; "versioned-legacy"]);
      let (module B) = Option.get (Backend.find Backend.defaults "ocaml") in
      check "a builtin backend refuses another language's profile"
        (Result.is_error (B.settings ~profile:Compatibility.rust [])));

  run "registered generators share the general typed contract" (fun () ->
      let constant = (find (plan ["ExportExample.flip"]) "flip").constant in
      let foreign = Mapping_entry.provider ~name:"external-operation"
          ~subject:(fun () -> Mapping_entry.Operation constant) ~validate:(fun _ () -> Ok ())
          ~evidence:(fun () -> []) ~protection:(fun () -> {Mapping_entry.types=[];terms=[]}) in
      let contract = Mapping.{label="typed-generator";statement="Total pure source operation";source=None} in
      let operation = chosen (Mapping.external_operation (Theory.signature theory) ~source:constant
          ~target:["Native";"flip"] ~kind:Function ~contract) in
      let mapped_entry = List.hd (Mapping.entries (chosen (Mapping.make ~operations:[operation] ~representations:[]))) in
      List.iter (fun profile ->
          let (module B) = Option.get (Backend.find Backend.defaults profile.Compatibility.backend) in
          let settings = chosen (B.settings ~profile []) in
          let (module G) = Option.get B.generator in
          let control = Search_control.start Search_control.default in
          check "general generator exposes actual external support"
            (G.mapping_support ~control settings mapped_entry=Ok ());
          check "same-name foreign provider remains unsupported"
            (match G.mapping_support ~control settings (Mapping_entry.pack foreign ()) with
             | Error problems -> List.exists (fun problem -> problem.Problem.code=Problem.MappingUnsupported) problems
             | Ok () -> false)) [Compatibility.ocaml;Compatibility.rust]);

  run "planning-only backends refuse native generation" (fun () ->
      let module Planning = struct
        include Toy
      end in
      let registry = Backend.register Backend.defaults (module Planning) in
      let plan = Plan.build ~registry ~profile:"test-v1" ~contexts:[theory] theory ["ExportExample.identity"] in
      let target = List.hd (chosen (Profile.parse (source profile))).targets in
      let target = {target with Profile.profile = "test-v1"; symbols = []; datatypes = []} in
      let generated = Generation.build ~registry ~target theory plan in
      check "only the shared contract supplies native generation"
        (not (Generation.successful generated) && List.exists (fun problem ->
             problem.Problem.code = Problem.Backend) generated.problems));

  run "shared generation failures are emitted once and referenced by blocked native items" (fun () ->
      let problems = List.init 100 (fun index -> Problem.make Problem.PartialEmpty
          (string_of_int index ^ ": " ^ String.make 2048 'x')) in
      let module Failing = struct
        include Ocaml_functional
        let mapping_support ~control _ entry =
          Mapping_consumption.require_external_entries ~control ~backend:"test" ~consumer:"test generator" [entry]
        let lower ?control:_ ?on_event:_ _ _ = Error problems
      end in
      let module Failing_backend = struct
        include Toy
        type settings = Ocaml_backend.settings
        let settings ~profile:_ _ = Ok Ocaml_backend.defaults
        let document _ ~linker doc = Doc_ir.markdown ~target_language:"test" ~linker doc
        let generator = Some (module Failing : Generator.S with type settings = settings)
      end in
      let registry = Backend.register Backend.defaults (module Failing_backend) in
      let plan = Plan.build ~registry ~profile:"test-v1" ~contexts:[theory] theory ["ExportExample.boxed"] in
      let target = List.hd (chosen (Profile.parse (source profile))).targets in
      let target = {target with Profile.profile = "test-v1"; symbols = []; datatypes = []} in
      let groups = ref [] and sequence = ref [] in
      let generated = Generation.build ~registry ~target theory plan
          ~on_diagnostics:(fun problems -> groups := problems :: !groups; sequence := "diagnostics" :: !sequence)
          ~on_native_event:(fun _ -> sequence := "native" :: !sequence) in
      check "the complete failure list survives exactly once in the diagnostics stream"
        (!groups = [problems] && generated.problems = problems && List.hd (List.rev !sequence) = "diagnostics");
      check "all discovered native items retain terminal states and causal references"
        (List.length generated.native_states >= 6 && List.for_all (fun (event : Functional_native.event) ->
             event.state = Blocked && event.cause = Some Generation_failure && List.length event.problems = 1) generated.native_states);
      check "generation reports stay within the ordinary JSON limit without dropping causes"
        (String.length (Graded_wire.Json.encode (Generation.json generated)) < 1_000_000);
      check "diagnostic observer cancellation propagates without becoming a refusal"
        (try ignore (Generation.build ~registry ~target theory plan
             ~on_diagnostics:(fun _ -> raise Search_control.Cancelled)); false
         with Search_control.Cancelled -> true);
      check "diagnostic observer defects propagate without becoming source failures"
        (try ignore (Generation.build ~registry ~target theory plan
             ~on_diagnostics:(fun _ -> invalid_arg "diagnostic observer")); false
         with Invalid_argument message -> message = "diagnostic observer");
      List.iter (fun event ->
          check "event references identify the enclosing complete problem ledger"
            (Graded_wire.Json.member "blockedBy" (Functional_native.event_json event) =
             Graded_wire.Json.Object ["scope", String "generation"; "field", String "problems"])) generated.native_states);

  run "typed instances and dependency failures stay distinct" (fun () ->
      let result = plan ["ExportExample.boxed"] in
      check "polymorphic program admitted" (Plan.successful result);
      let generic = Kernel.make_constant (Theory.signature theory) ("ExportExample.identity", []) in
      let instances = List.filter (fun node -> String.equal (name node) "ExportExample.identity"
          && not (Kernel.term_equal node.Plan.constant generic)) result.symbols in
      check "two actual instances" (List.length instances = 2);
      check "the generic constant is planned beside them"
        (List.exists (fun node -> Kernel.term_equal node.Plan.constant generic) result.symbols);
      let expected = Syntax.function_symbol.name ^ "(ExportExample.box(ExportExample.bit), ExportExample.box(ExportExample.bit))" in
      check "diagnostic types retain constructor and argument order"
        (List.exists (fun node -> Graded_wire.Json.member "type" (Plan.reference node.Plan.constant) = Graded_wire.Json.String expected) instances);
      let module Restricted = struct
        include Toy
        let id = "restricted"
        let toolchain = Toolchain.make ~backend:id ~program:"test-compiler" ~arguments:["--version"]
            ~parse:(fun _ -> Ok (Compatibility.version "1.0"))
        let profiles = [Compatibility.make ~id:"restricted-v1" ~backend:id ~semantic_model:None ~edition:None
            ~minimum:"1.0" ~tested:[] ~capabilities:[]]
        let requirements ~profile:_ entry = if String.equal entry.Code_registry.symbol.name "ExportExample.flip" then ["unavailable"] else []
      end in
      let registry = Backend.register Backend.defaults (module Restricted) in
      let result = Plan.build ~registry ~profile:"restricted-v1" ~contexts:[theory] theory ["ExportExample.twice"; "ExportExample.wrapped"; "ExportExample.One"] in
      check "dependency is original failure" ((find result "flip").state = Plan.Failed);
      check "caller is blocked" ((find result "twice").state = Plan.Blocked);
      check "failure reaches recursive component" ((find result "alternate").state = Plan.Blocked);
      check "failure leaves recursive component" ((find result "wrapped").state = Plan.Blocked);
      check "blocked caller names its direct failed dependency" (List.exists (fun problem ->
          problem.Problem.code = Problem.Dependency && String.starts_with ~prefix:"blocked by dependency ExportExample.alternate : " problem.message)
          (find result "wrapped").problems);
      check "independent constructor admitted" ((find result "One").state = Plan.Admitted);
      check "dependency path retained" ((find result "flip").path = ["ExportExample.twice"; "ExportExample.flip"]));

  run "an exhausted budget is reported as a problem naming the roots" (fun () ->
      let limited () = Search_control.start {Search_control.default with max_steps = 1} in
      let exhausted problems = match problems with
        | [problem] -> problem.Problem.code = Problem.ResourceLimit
            && String.equal problem.message "search step budget exhausted while exporting ExportExample.wrapped"
        | _ -> false in
      let planned = Plan.build ~control:(limited ()) ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[theory] theory ["ExportExample.wrapped"] in
      check "planning reports the exhausted budget" (exhausted planned.problems && not (Plan.successful planned));
      let configuration = chosen (Profile.parse (source {|version = 1
theories = ["ExportExample"]
roots = ["ExportExample.wrapped"]
[targets.ml]
profile = "ocaml-5.5-v1"
|})) in
      let generated = Generation.build ~control:(limited ()) ~registry:Backend.defaults
          ~target:(List.hd configuration.targets) theory (plan ["ExportExample.wrapped"]) in
      check "generation reports the exhausted budget" (exhausted generated.problems
        && not (Generation.successful generated)
        && List.for_all (fun (root : Generation.root) -> root.state = Generation.Blocked && exhausted root.problems) generated.roots
        && List.length generated.roots = 1));

  run "documentation conversion preserves content and isolates examples" (fun () ->
      let doc = documentation "/// A *bit* and `value`.\n///\n/// ```\n/// flip Zero\n/// ```\n///\n/// ```rust\n/// assert!(true);\n/// ```" |> Doc_ir.of_documentation in
      let rust = Doc_ir.markdown ~target_language:"rust" ~linker:(fun _ -> None) doc in
      check "foreign fence explicitly text" (String.split_on_char '\n' rust.body |> List.mem "```text");
      check "native fence retained" (String.split_on_char '\n' rust.body |> List.mem "```rust");
      check "original companion kept" (String.equal rust.companion doc.original);
      let ocaml = Doc_ir.odoc ~linker:(fun _ -> None) doc in
      check "native emphasis" (String.contains ocaml.body '{');
      let dangerous = documentation "/// A quoted \"value\", and *) outside (* delimiters." |> Doc_ir.of_documentation
        |> Doc_ir.ocaml_doc ~linker:(fun _ -> None) in
      check "unsafe comment becomes string attribute" (match fst dangerous with Doc_ir.Attribute _ -> true | Comment _ -> false));

  run "documentation references follow target allocation and retain prose" (fun () ->
      let doc = Option.get (find (plan ["ExportExample.twice"]) "twice").documentation |> Doc_ir.of_documentation in
      let linker _ = Some {Doc_ir.name = "invert"; uri = Some "#invert"} in
      let rendered = Doc_ir.markdown ~target_language:"rust" ~linker doc in
      check "reference renamed" (String.equal rendered.body "Leaves a bit unchanged using [`invert`](#invert).");
      let source = Source.make ~uri:"file:///Labels.grd" ~version:1 "/// Use [the inverse][`flip`]." in
      let tokens = Lexer.scan ~documentation:true (Source.whole source) |> Array.to_list
          |> List.filter (fun token -> match token.Lexer.kind with Documentation _ -> true | _ -> false) in
      let doc, _ = Documentation.analyse (Documentation.block tokens) ~resolve:(fun _ _ ->
          [{Documentation.kind = Constant; name = Ident.of_string "ExportExample.flip"}]) in
      let rendered = Doc_ir.markdown ~target_language:"rust" ~linker (Doc_ir.of_documentation doc) in
      check "explicit prose retained" (String.equal rendered.body "Use [the inverse](#invert)."));
  finish ()
