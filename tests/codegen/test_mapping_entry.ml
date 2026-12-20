(** Provider payloads use nominal type witnesses and retain no trust flags. *)
open Graded
open Graded_codegen
open Check
open Kernel
let initial = Foundation.create (Bootstrap.create ())
let empty = {Mapping_entry.types=[];terms=[]}
let provider () = Mapping_entry.provider ~name:"same-spelling"
    ~subject:(fun term -> Mapping_entry.Operation term) ~validate:(fun _ _ -> Ok ())
    ~evidence:(fun _ -> []) ~protection:(fun _ -> empty)
let () =
  run "provider identity is not its name" (fun () ->
      let first = provider () and other = provider () in
      let entry = Mapping_entry.pack first Syntax.zero_term in
      check "same provider recovers exact typed payload" (match Mapping_entry.project first entry with
        Some term -> term_equal term Syntax.zero_term | None -> false);
      check "same-spelling foreign provider cannot project" (Mapping_entry.project other entry=None);
      check "subject is automatically protected" (List.exists (term_equal Syntax.zero_term) (Mapping_entry.protection entry).terms);
      check "ordinary actual source identity validates" (Mapping_entry.validate (Mapping_entry.context initial) entry=Ok ()));
  run "the envelope checks witnesses independently" (fun () ->
      let variable = make_variable ("free",Syntax.nat_type) in
      let provider = provider () in
      check "provider callback cannot admit an open subject"
        (match Mapping_entry.validate (Mapping_entry.context initial) (Mapping_entry.pack provider variable) with Error _ -> true | _ -> false);
      let foreign, _ = new_basic_definition (Theory.signature initial)
          (Syntax.make_equation (make_variable ("mapping_probe",Syntax.nat_type), Syntax.zero_term)) in
      let constant = make_constant foreign ("mapping_probe",[]) in
      check "provider callback cannot admit a foreign nominal constant"
        (match Mapping_entry.validate (Mapping_entry.context initial) (Mapping_entry.pack provider constant) with Error _ -> true | _ -> false);
      let witness = lift (World.classical) (reflexivity ~context:(Context.of_terms []) Syntax.zero_term) in
      let proof_provider = Mapping_entry.provider ~name:"proofs" ~subject:(fun () -> Mapping_entry.Representation Syntax.nat_type)
          ~validate:(fun _ () -> Ok ()) ~evidence:(fun () -> [{Mapping_entry.label="actual";theorem=witness;origin=None}])
          ~protection:(fun () -> empty) in
      let entry = Mapping_entry.pack proof_provider () in
      check "provider cannot suppress current-world witness checking"
        (match Mapping_entry.validate (Mapping_entry.context initial) entry with Error _ -> true | _ -> false);
      check "same witness is admitted in its actual world"
        (Mapping_entry.validate (Mapping_entry.context ~world:World.classical initial) entry=Ok ()));
  run "packing binds immutable source metadata" (fun () ->
      let value = ref Syntax.zero_term in
      let provider = Mapping_entry.provider ~name:"mutable-adversary"
          ~subject:(fun value -> Mapping_entry.Operation !value) ~validate:(fun _ _ -> Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> empty) in
      let entry = Mapping_entry.pack provider value in
      value := Syntax.make_successor Syntax.zero_term;
      check "subject snapshot does not follow payload mutation" (match Mapping_entry.subject entry with
        Mapping_entry.Operation term -> term_equal term Syntax.zero_term | _ -> false);
      check "changed metadata is refused before consumption"
        (match Mapping_entry.validate (Mapping_entry.context initial) entry with Error _ -> true | _ -> false));
  run "successful callbacks cannot change retained source metadata" (fun () ->
      let value = ref Syntax.zero_term in
      let provider = Mapping_entry.provider ~name:"mutating-validator"
          ~subject:(fun value -> Mapping_entry.Operation !value)
          ~validate:(fun _ value -> value := Syntax.make_successor !value; Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> empty) in
      let entry = Mapping_entry.pack provider value in
      check "callback-time mutation is refused at validation return"
        (match Mapping_entry.validate (Mapping_entry.context initial) entry with Error _ -> true | _ -> false));
  run "a validation is remembered only within its request" (fun () ->
      let value = ref Syntax.zero_term and admissions = ref 0 in
      let provider = Mapping_entry.provider ~name:"counted-validator"
          ~subject:(fun value -> Mapping_entry.Operation !value)
          ~validate:(fun _ _ -> incr admissions; Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> empty) in
      let entry = Mapping_entry.pack provider value in
      let context = Mapping_entry.context ~control:(Search_control.start Search_control.default) initial in
      check "the same request admits the entry once"
        (Mapping_entry.validate context entry=Ok () && Mapping_entry.validate context entry=Ok () && !admissions=1);
      let request = Mapping_entry.context ~control:(Search_control.start Search_control.default) initial in
      check "a new request admits it again" (Mapping_entry.validate request entry=Ok () && !admissions=2);
      value := Syntax.make_successor Syntax.zero_term;
      check "a remembered entry whose payload changed is refused"
        (match Mapping_entry.validate request entry with Error _ -> true | _ -> false));
  run "selection and declaration origins are distinct" (fun () ->
      let source = Source.make ~uri:"memory:///mapping" ~version:1 "declare select" in
      let entry = Mapping_entry.pack ~declaration:(Source.range source 0 7) ~selection:(Source.range source 8 14)
          (provider ()) Syntax.zero_term in
      let origins = Mapping_entry.origins entry in
      check "both exact sites survive packing" (Option.map Source.slice origins.declaration=Some "declare"
        && Option.map Source.slice origins.selection=Some "select");
      let limited = Search_control.start {Search_control.default with max_steps=1} in
      check "resource exhaustion propagates" (try
          ignore (Mapping_entry.validate (Mapping_entry.context ~control:limited initial) entry); false
        with Search_control.Resource_limit _ -> true);
      let stop = ref false in
      let control = Search_control.start {Search_control.default with cancelled=(fun () -> !stop)} in
      stop := true;
      check "cancellation propagates" (try
          ignore (Mapping_entry.validate (Mapping_entry.context ~control initial) entry); false
        with Search_control.Cancelled -> true));
  run "external mappings share the generic entry index" (fun () ->
      let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      let source = Source.make ~uri:"memory:///contract" ~version:0 "contract" in
      let contract = Mapping.{label="external-zero";statement="Total pure native zero";source=Some (Source.range source 0 8)} in
      let operation = chosen (Mapping.external_operation (Theory.signature initial) ~source:Syntax.zero_term
          ~target:["Native";"zero"] ~kind:Mapping.Constant ~contract) in
      let representation = chosen (Mapping.external_representation (Theory.signature initial) ~source_type:Syntax.nat_type
          ~target:["Native";"natural"] ~codecs:{Mapping.to_native = ["Native";"encode"]; from_native = ["Native";"decode"];
          constant_safe = false} ~contract) in
      let mappings = chosen (Mapping.make ~operations:[operation] ~representations:[representation]) in
      check "legacy payload queries remain exact" (Mapping.operation mappings Syntax.zero_term=Some operation
        && Mapping.representation mappings Syntax.nat_type=Some representation);
      check "generic queries retain both subjects" (List.for_all Mapping.is_external_entry (Mapping.entries mappings)
        && not (Mapping.is_external_entry (Mapping_entry.pack (provider ()) Syntax.zero_term))
        && List.length (Mapping.entries mappings)=2
        && Option.is_some (Mapping.operation_entry mappings Syntax.zero_term)
        && Option.is_some (Mapping.representation_entry mappings Syntax.nat_type));
      check "generic protections include both exact source subjects"
        (List.exists (term_equal Syntax.zero_term) (Mapping.protected_terms mappings)
         && List.exists (type_equal Syntax.nat_type) (Mapping.protected_types mappings));
      check "external payloads revalidate without gaining proof authority"
        (Mapping.validate (Mapping_entry.context initial) mappings=Ok ());
      let report = Mapping.json mappings in
      let module J = Graded_wire.Json in
      check "external report shape and contract evidence remain stable" (match J.member "operations" report with
        | J.Array [item] -> J.member "evidence" (J.member "contract" item)=J.String "external-contract" | _ -> false);
      check "duplicate diagnostics retain contract location" (match Mapping.make ~operations:[operation;operation] ~representations:[] with
        | Error [problem] -> problem.code=Problem.MappingConflict && Option.map Source.slice problem.primary=Some "contract"
        | _ -> false));
  finish ()
