(** A checked representation remains distinct from source execution or arithmetic. *)
open Graded
open Graded_codegen
open Check
module R = Native_mapping_registry
module U = Mapping_unsigned
let foundation = Foundation.create (Bootstrap.create ())
let theory = Library_fixture.load foundation "Language.Extraction.Mappings.UnsignedWord"
let package = Word_views.instance theory 4
let target = R.target package ~backend:"rust"
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let mappings entry = chosen (Mapping.make_entries [entry])
let context = Mapping_entry.context theory
let refused = function Error (_::_) -> true | _ -> false
let fake () = Mapping_entry.provider ~name:"checked-unsigned-view"
    ~subject:(fun () -> Mapping_entry.Representation package.source_type)
    ~validate:(fun _ () -> Ok ()) ~evidence:(fun () -> [])
    ~protection:(fun () -> {Mapping_entry.types=[];terms=[]})
let () =
  run "unsigned views use the general mapping collection" (fun () ->
      let packed = U.pack package target in
      let mappings = mappings packed in
      check "nominal projection retains immutable package and request"
        (match U.project packed with Some view -> U.entry view==package && U.target view==target | None -> false);
      check "current source evidence validates" (Mapping.validate context mappings=Ok ());
      check "exact opaque source type resolves" (match chosen (U.resolve context mappings package.source_type) with
        Some view -> Kernel.type_equal (U.entry view).source_type package.source_type | None -> false);
      check "unselected actual type has no view" (U.resolve context mappings Syntax.nat_type=Ok None);
      check "view grants no operation mapping" (Mapping.operations mappings=[] && Mapping.operation_entry mappings package.encode=None);
      check "all seven actual source witnesses are retained" (List.length (Mapping_entry.evidence packed)=7);
      let protected = Mapping_entry.protection packed in
      check "exact subject and model terms are protected"
        (List.exists (Kernel.type_equal package.source_type) protected.types
         && List.for_all (fun term -> List.exists (Kernel.term_equal term) protected.terms)
              [package.encode;package.decode;Native_natural_model.addition package.model;
               Native_natural_model.powers_of_two package.model;Native_natural_model.remainder package.model]);
      check "declaration and stored target selection retain authentic sites"
        ((Mapping_entry.origins packed).declaration=package.origin && (Mapping_entry.origins packed).selection=target.origin);
      let source = Source.make ~uri:"memory:///profile.toml" ~version:0 "selected" in
      let selection = Source.whole source in
      let explicit = U.pack ~selection package target in
      check "profile selection does not replace declaration"
        ((Mapping_entry.origins explicit).declaration=package.origin
         && (Mapping_entry.origins explicit).selection=Some selection));
  run "a target request is not inferred from its width or provider spelling" (fun () ->
      List.iter (fun altered ->
          check "altered exact target request is refused"
            (refused (U.resolve context (mappings (U.pack package altered)) package.source_type)))
        [{target with backend="missing"};{target with storage_bits=128};{target with narrowing=R.Exact};
         {target with origin=None}];
      let packed = Mapping_entry.pack (fake ()) () in
      check "same-spelling provider has no unsigned identity" (U.project packed=None);
      check "an unknown provider cannot grant opaque admission"
        (U.resolve context (mappings packed) package.source_type=Ok None));
  run "unsigned view admission is bound to the current signature and world" (fun () ->
      let packed = U.pack package target in
      check "stale foreign signature is refused"
        (refused (U.resolve (Mapping_entry.context foundation) (mappings packed) package.source_type));
      let certificate = {package.certificate with
        theorem=Kernel.lift (World.classical) package.certificate.theorem} in
      let classical = R.make (Theory.signature theory) ~name:package.name ~source_type:package.source_type
          ~width:package.width ~encode:package.encode ~decode:package.decode ~model:package.model
          ~certificate ~width_equality:package.width_equality ~requests:package.requests ~origin:package.origin in
      let mappings = mappings (U.pack classical target) in
      check "actual classical certificate refuses intuitionistic use"
        (refused (U.resolve context mappings package.source_type));
      check "same certificate resolves in its actual world"
        (Option.is_some (chosen (U.resolve (Mapping_entry.context ~world:World.classical theory) mappings package.source_type))));
  run "view validation shares cancellation and resource controls" (fun () ->
      let scenarios = [mappings (U.pack package target); Mapping.empty;
        mappings (Mapping_entry.pack (fake ()) ())] in
      List.iter (fun mappings ->
          let stop = ref false in
          let control = Search_control.start {Search_control.default with cancelled=(fun () -> !stop)} in
          stop:=true;
          check "cancellation propagates" (try
              ignore (U.resolve (Mapping_entry.context ~control theory) mappings package.source_type); false
            with Search_control.Cancelled -> true);
          let control = Search_control.start {Search_control.default with max_steps=1} in
          Search_control.step control;
          check "precharged shared allowance propagates exhaustion" (try
              ignore (U.resolve (Mapping_entry.context ~control theory) mappings package.source_type); false
            with Search_control.Resource_limit _ -> true)) scenarios);
  run "source package selectors reject partial and conflicting selections" (fun () ->
      let name = "Language.Extraction.Mappings.UnsignedWord.word_view" in
      let configured names =
        let text = Printf.sprintf "version=1\ntheories=['Unused']\nroots=['Unused.keep']\n[targets.api]\nprofile='rust-2024-v1'\nmappings=[%s]\n"
            (String.concat ", " (List.map (Printf.sprintf "%S") names)) in
        List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///selected-packages.toml" ~version:0 text))).targets in
      let selected, consumed = chosen (Mapping_configuration.assemble ~backend:"rust" theory (configured [name])) in
      check "assembly consumes selections while retaining the actual family"
        (consumed.mappings=[] && Mapping_configuration.pending consumed=[] &&
         Mapping.entries selected=[] && List.length (Mapping.families selected)=1);
      let failure names backend = match Mapping_configuration.resolve ?backend theory (configured names) with
        | Ok _ -> failwith "invalid source package selection succeeded"
        | Error problems -> problems in
      let missing = List.hd (failure [name;"Missing.package"] (Some "rust")) in
      check "an unresolved selector after a valid one cannot return a filtered success"
        (missing.code=Problem.MappingSource && Option.map Source.slice missing.primary=Some "\"Missing.package\"");
      let duplicate = List.hd (failure [name;name] (Some "rust")) in
      check "duplicate packages retain the two distinct quoted selection sites"
        (duplicate.code=Problem.MappingConflict &&
         match duplicate.primary,duplicate.related with
         | Some current,(previous,_)::_ -> Source.slice current=Printf.sprintf "%S" name &&
             Source.slice previous=Source.slice current && Source.compare_range previous current<>0
         | _ -> false);
      List.iter (fun backend ->
          let problem = List.hd (failure [name] backend) in
          check "a missing backend request is located at the actual selector with its declaration"
            (Option.map Source.slice problem.primary=Some (Printf.sprintf "%S" name) &&
             List.exists (fun (site,_) -> Option.fold ~none:false ~some:(fun declared -> Source.compare_range site declared=0) package.origin) problem.related))
        [None;Some "unavailable-backend"];
      let certificate = {package.certificate with origin=None;
        theorem=Kernel.lift (World.classical) package.certificate.theorem} in
      let classical = R.make (Theory.signature theory) ~name:(Ident.of_string "SelectorWorld.view")
          ~source_type:package.source_type ~width:package.width ~encode:package.encode ~decode:package.decode
          ~model:package.model ~certificate ~width_equality:package.width_equality ~requests:package.requests ~origin:None in
      let extended,_ = Theory.run theory (fun environment ->
          Environment.register_target_mapping environment (Native_unsigned_package.pack classical)) in
      let target = configured [Ident.to_string classical.name] in
      check "the selector refuses an actual classical certificate in the default world"
        (Result.is_error (Mapping_configuration.resolve ~backend:"rust" extended target));
      check "the same registered certificate selects only in its admitted world"
        (Result.is_ok (Mapping_configuration.resolve ~world:World.classical ~backend:"rust" extended target)));
  finish ()
