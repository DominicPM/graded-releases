(** Unknown providers cannot be silently consumed through legacy projections. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec search index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || search (index + 1)) in
  search 0
let theory = Foundation.create (Bootstrap.create ())
let signature = Theory.signature theory
let source text = Source.whole (Source.make ~uri:("memory:///" ^ text) ~version:0 text)
let declaration = source "provider" and selection = source "selection"
let contract = Mapping.{label = "explicit external assumption"; statement = "Total pure conversions and operation"; source = Some declaration}
let mappings = chosen (Mapping.make
    ~operations:[chosen (Mapping.external_operation signature ~source:Syntax.zero_term ~target:["External"; "zero"] ~kind:Constant ~contract)]
    ~representations:[chosen (Mapping.external_representation signature ~source_type:Syntax.nat_type
      ~target:["External"; "natural"] ~codecs:{Mapping.to_native = ["External"; "encode"]; from_native = ["External"; "decode"]; constant_safe = false} ~contract)])
let calls = ref 0
let fake subject name = Mapping_entry.provider ~name ~subject:(fun () -> subject)
    ~validate:(fun _ () -> incr calls; Ok ()) ~evidence:(fun () -> [])
    ~protection:(fun () -> {Mapping_entry.types = []; terms = []})
let inspect ?control entries = Mapping_consumption.require_external_entries ?control ~backend:"test" ~consumer:"test consumer" entries
let () =
  run "only actual builtin provider identities are supported" (fun () ->
      check "ordinary external entries remain consumable" (Mapping_consumption.require_external ~backend:"test" ~consumer:"test" mappings = Ok ());
      let builtins = Mapping.entries mappings in
      let unknown = List.map (fun entry -> Mapping_entry.pack ~declaration ~selection
          (fake (Mapping_entry.subject entry) (Mapping_entry.provider_name entry)) ()) builtins in
      check "unknown envelopes can be valid source proposals" (List.for_all (fun entry ->
          Mapping_entry.validate (Mapping_entry.context theory) entry = Ok ()) unknown);
      calls := 0;
      (match inspect (builtins @ unknown) with
       | Ok () -> check "same-spelling providers must be rejected" false
       | Error problems ->
           check "both operation and representation are refused" (List.length problems = 2);
           List.iter (fun problem ->
               check "precise unsupported capability code" (problem.Problem.code = Problem.MappingUnsupported);
               check "diagnostic identifies backend and consumer" (contains problem.message "test consumer for backend test");
               check "diagnostic identifies provider" (contains problem.message "external-");
               check "selection is primary" (Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some selection));
               check "declaration remains separate" (match problem.related with
                 | [range, _] -> Source.compare_range range declaration = 0 | _ -> false)) problems);
      check "capability recognition does not execute a semantic validation callback" (!calls = 0));
  run "missing selection origins fall back without duplicate related locations" (fun () ->
      let provider = fake (Mapping_entry.Representation Syntax.nat_type) "unknown" in
      let entries = [Mapping_entry.pack ~declaration provider (); Mapping_entry.pack provider ()] in
      match inspect entries with
      | Error [first; second] ->
          check "declaration fallback" (Option.equal (fun a b -> Source.compare_range a b = 0) first.primary (Some declaration));
          check "no duplicate related source" (first.related = []);
          check "unlocated proposals remain unlocated" (second.primary = None && second.related = [])
      | _ -> check "both unknown entries refused" false);
  run "shared controls and diagnostic limits propagate" (fun () ->
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "supported entries still spend the request budget" (try
          ignore (Mapping_consumption.require_external ~control:limited ~backend:"test" ~consumer:"test" mappings); false
        with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      cancelled := true;
      check "empty selections poll cancellation" (try ignore (inspect ~control []); false with Search_control.Cancelled -> true);
      check "empty mapping wrappers poll cancellation" (try
          ignore (Mapping_consumption.require_external ~control ~backend:"test" ~consumer:"test" Mapping.empty); false
        with Search_control.Cancelled -> true);
      let entry = Mapping_entry.pack (fake (Mapping_entry.Representation Syntax.nat_type) "unknown") () in
      check "many refusals cannot allocate unbounded diagnostics" (try
          ignore (inspect (List.init 3000 (fun _ -> entry))); false with Search_control.Resource_limit _ -> true));
  run "a concrete nominal handler receives the shared control" (fun () ->
      let first = fake (Mapping_entry.Operation Syntax.zero_term) "same" in
      let other = fake (Mapping_entry.Operation Syntax.zero_term) "same" in
      let original = Mapping_entry.pack first () and foreign = Mapping_entry.pack other () in
      let control = Search_control.start Search_control.default in
      let support ~control:actual entry =
        check "actual request control, not a new budget" (actual == control);
        Search_control.step actual;
        match Mapping_entry.project first entry with Some () -> Ok ()
        | None -> Error [Problem.make ~primary:selection Problem.PartialEmpty "different provider"] in
      check "implemented nominal provider is supported"
        (Mapping_consumption.require_supported_entries ~control ~support [original] = Ok ());
      check "same printed provider does not gain the handler"
        (match Mapping_consumption.require_supported_entries ~control ~support [original; foreign] with
         | Error [problem] -> problem.Problem.code = Problem.PartialEmpty &&
             Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some selection)
         | _ -> false);
      check "an empty diagnostic list cannot turn a hook refusal into support"
        (match Mapping_consumption.require_supported_entries
            ~support:(fun ~control:_ _ -> Error []) [original] with
         | Error [problem] -> problem.Problem.code = Problem.MappingSupport | _ -> false);
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "handler iteration shares exhaustion" (try
          ignore (Mapping_consumption.require_supported_entries ~control:limited
            ~support:(fun ~control _ -> Search_control.step control; Ok ()) [original]); false
        with Search_control.Resource_limit _ -> true));
  run "the actual Rust generator owns its fail-closed mapping capability" (fun () ->
      let control = Search_control.start Search_control.default in
      List.iter (fun entry -> match Mapping_entry.subject entry with
        | Operation _ -> check "external operations retain support" (Rust_functional.mapping_support ~control Rust_backend.defaults entry = Ok ())
        | Representation _ -> check "external conversion provider has a concrete boundary consumer"
            (Rust_functional.mapping_support ~control Rust_backend.defaults entry = Ok ())
        | Presentation _ -> check "only external providers are listed" false) (Mapping.entries mappings);
      let unknown = Mapping_entry.pack ~selection (fake (Mapping_entry.Representation Syntax.nat_type) "external-representation") () in
      check "same-spelling foreign providers remain refused by the actual generator"
        (match Rust_functional.mapping_support ~control Rust_backend.defaults unknown with
         | Error [problem] -> problem.Problem.code = Problem.MappingUnsupported &&
             Option.equal (fun a b -> Source.compare_range a b = 0) problem.primary (Some selection)
         | _ -> false));
  finish ()
