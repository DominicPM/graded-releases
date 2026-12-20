(** Source packages remain nominal proposals with independent source checks. *)
open Graded
open Check
open Kernel
module P = Target_mapping_package
module R = Target_mapping_registry
let initial = Foundation.create (Bootstrap.create ())
let signature = Theory.signature initial
let description term = P.{name=Ident.of_string "Example.native";origin=None;
  types=[Syntax.nat_type];terms=[term];evidence=[]}
let provider () = P.provider ~name:"same-name" ~describe:description ~validate:(fun _ _ -> ())
    ~same:(fun control a b -> Search_control.step control; term_equal a b)
    ~map_origins:(fun control _ value -> Search_control.step control; value)
let () =
  run "source package and provider identities remain distinct" (fun () ->
      let first = provider () and foreign = provider () in
      let package = P.pack first Syntax.zero_term in
      check "only the actual provider projects its payload" (P.project foreign package=None
        && Option.is_some (P.project first package));
      P.validate signature package;
      let state = R.register R.empty package in
      check "absent package lookup stays absent" (R.find R.empty (Ident.of_string "Example.native")=None);
      check "idempotent import retains one declaration" (List.length (R.entries (R.merge [state;state]))=1);
      refused_with "same printed provider is not an import authority"
        "conflicting target mapping packages named Example.native"
        (fun () -> ignore (R.register state (P.pack foreign Syntax.zero_term)));
      check "identity relocation preserves the actual registry snapshot" (R.map_origins Fun.id state == state);
      check "own-package subtraction uses declaration names" (R.entries (R.difference state state)=[]));
  run "generic source admission checks actual terms and worlds" (fun () ->
      let variable = make_variable ("open",Syntax.nat_type) in
      refused_with "callback cannot admit open terms"
        "target mapping package: foreign, open or unavailable source term"
        (fun () -> P.validate signature (P.pack (provider ()) variable));
      let foreign, _ = new_basic_definition signature
        (Syntax.make_equation (make_variable ("native_package_foreign",Syntax.nat_type), Syntax.zero_term)) in
      refused_with "callback cannot admit foreign identities"
        "target mapping package: foreign, open or unavailable source term"
        (fun () -> P.validate signature
        (P.pack (provider ()) (make_constant foreign ("native_package_foreign",[]))));
      let witness = lift (World.classical) (reflexivity ~context:(Context.of_terms []) Syntax.zero_term) in
      let provider = P.provider ~name:"witness" ~describe:(fun () ->
          {(description Syntax.zero_term) with evidence=[{P.label="actual";theorem=witness;origin=None}]})
          ~validate:(fun _ () -> ()) ~same:(fun _ () () -> true) ~map_origins:(fun _ _ () -> ()) in
      let package = P.pack provider () in
      refused_with "world is checked independently of callback"
        "target mapping package: foreign, open or unavailable source witness"
        (fun () -> P.admit ~bound:(World.intuitionistic) signature package);
      P.admit ~bound:(World.classical) signature package);
  run "package callbacks retain source snapshots and shared control" (fun () ->
      let mutable_provider = P.provider ~name:"mutation" ~describe:(fun value -> description !value)
          ~validate:(fun _ value -> value:=Syntax.make_successor !value)
          ~same:(fun _ a b -> term_equal !a !b) ~map_origins:(fun _ _ value -> value) in
      refused_with "callback mutation is detected"
        "target mapping package: description changed during validation"
        (fun () -> P.validate signature (P.pack mutable_provider (ref Syntax.zero_term)));
      let dishonest = P.provider ~name:"bad-relocation" ~describe:description ~validate:(fun _ _ -> ())
          ~same:(fun _ a b -> term_equal a b) ~map_origins:(fun _ _ value -> Syntax.make_successor value) in
      refused_with "relocation cannot rewrite source identities"
        "target mapping package: relocation changed source identities or provider semantics" (fun () ->
          ignore (P.map_origins Fun.id (P.pack dishonest Syntax.zero_term)));
      (* A control polls on the first of every few charges, so each operation
         gets its own: the first thing it charges finds the cancellation. *)
      let cancelled () =
        let stop = ref false in
        let control = Search_control.start {Search_control.default with cancelled=(fun () -> !stop)} in
        stop:=true;
        control in
      List.iter (fun action -> check "empty registries observe cancellation" (try action (cancelled ());false
          with Search_control.Cancelled -> true))
        [(fun control -> ignore (R.merge ~control []));
         (fun control -> ignore (R.map_origins ~control Fun.id R.empty))];
      List.iter (fun action ->
          let control = Search_control.start {Search_control.default with max_steps=1} in
          Search_control.step control;
          check "empty registries observe an already exhausted budget" (try action control;false
            with Search_control.Resource_limit _ -> true))
        [(fun control -> ignore (R.merge ~control []));
         (fun control -> ignore (R.map_origins ~control Fun.id R.empty))];
      check "cancellation propagates" (try P.validate ~control:(cancelled ()) signature (P.pack (provider ()) Syntax.zero_term); false
        with Search_control.Cancelled -> true);
      let merge_limit = Search_control.start {Search_control.default with max_steps=2} in
      check "merging empty source registries charges input traversal" (try
          ignore (R.merge ~control:merge_limit [R.empty;R.empty;R.empty]);false
        with Search_control.Resource_limit _ -> true);
      let control = Search_control.start {Search_control.default with max_steps=1} in
      check "resources propagate" (try P.validate ~control signature (P.pack (provider ()) Syntax.zero_term); false
        with Search_control.Resource_limit _ -> true));
  finish ()
