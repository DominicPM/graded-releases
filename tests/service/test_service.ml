(** Untrusted reference claims and failed batches cannot manufacture proofs or
    leak declarations into the published theory. *)
open Graded
open Kernel_request
open Check

let id = Ident.of_string
let theory_name = Theory_name.of_string

let result step = Result {step; item = 0}

let success = function
  | Ok value -> value
  | Error (error : Kernel_service.error) -> failwith (error.code ^ ": " ^ error.message)

let rejected name code = function
  | Ok _ -> check (name ^ ": accepted") false
  | Error (error : Kernel_service.error) -> check (name ^ ": " ^ error.code) (error.code = code)

let singleton = function
  | [[reference]] -> reference
  | _ -> failwith "expected one result reference"

(* Host-side declarations: the service protocol cannot declare anything. *)
let declare theory extend =
  fst (Theory.run theory (fun environment -> Environment.declare environment (fun signature -> extend signature, ())))

let () =
  let bootstrap = Bootstrap.create () in
  let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "ServiceTest") in
  let service = Kernel_service.create theory in
  let truth = singleton (success (Kernel_service.batch service
      [Make_term (Constant_instance (Logical Truth, []))])) in

  run "forged, cross-session and withdrawn references" (fun () ->
      rejected "forged slot" "reference.unknown"
        (Kernel_service.render service {truth with slot = max_int});
      let other = Kernel_service.create theory in
      rejected "cross-session theorem" "reference.session" (Kernel_service.theorem other truth);
      rejected "term as theorem" "reference.kind" (Kernel_service.theorem service truth);
      rejected "kind checked in batch" "reference.kind"
        (Kernel_service.batch service [Infer (Transitivity (Existing truth, Existing truth))]);
      let retained = singleton (success (Kernel_service.batch other [Make_type (Type_variable "α")])) in
      let withdrawn = Kernel_service.invocation other (fun () ->
          singleton (success (Kernel_service.batch other [Make_type (Type_variable "β")]))) in
      rejected "invocation reference withdrawn" "reference.unknown" (Kernel_service.kind other withdrawn);
      check "earlier reference retained" (success (Kernel_service.kind other retained) = Kernel_service.Type_kind));

  run "completed invocations return their objects to the table" (fun () ->
      let limited = Kernel_service.create ~max_objects:4 theory in
      for _ = 1 to 10_000 do
        Kernel_service.invocation limited (fun () ->
            ignore (success (Kernel_service.batch limited [Make_type (Type_application (id "prop", []));
                Make_term (Variable ("x", result 0)); Infer (Assume ([result 1], result 1))])))
      done;
      match Kernel_service.batch limited (List.init 5 (fun _ -> Make_type (Type_variable "α"))) with
      | Ok _ -> check "object limit enforced" false
      | Error error -> check_eq "capacity diagnostic states the limit" ~show:Fun.id
          "service.capacity: kernel object limit of 4 reached" (error.code ^ ": " ^ error.message));

  run "atomic batch and nominal identities" (fun () ->
      let failure = Kernel_service.batch service [
          Make_type (Type_variable "α");
          Make_term (Variable ("x", result 0));
          Infer (Reflexivity ([], result 1));
        ] in
      rejected "uncovered variable" "kernel.rejected" failure;
      check "failing step identified" (match failure with Error error -> error.step = Some 2 | Ok _ -> false);
      let fresh = singleton (success (Kernel_service.batch service [Make_type (Type_variable "α")])) in
      check "failed allocations not reused" (fresh.slot >= truth.slot + 3);
      List.iter (fun slot -> rejected (Printf.sprintf "failed allocation %d unpublished" slot) "reference.unknown"
          (Kernel_service.kind service {fresh with slot})) [fresh.slot - 1; fresh.slot - 2];
      rejected "future batch result" "batch.reference"
        (Kernel_service.batch service [Make_term (Variable ("cycle", result 0))]);
      rejected "negative result index" "batch.reference"
        (Kernel_service.batch service [Make_type (Type_variable "α");
            Make_term (Variable ("x", Result {step = 0; item = -1}))]));

  run "extension invocation rollback spans successful requests" (fun () ->
      let escaped = ref None in
      let failed = match
          Kernel_service.transaction service (fun () ->
              escaped := Some (singleton (success (Kernel_service.batch service
                  [Make_type (Type_variable "γ")])));
              ignore (success (Kernel_service.batch service [Make_type (Type_variable "β")]));
              failwith "extension callback failed") with
        | _ -> "no failure"
        | exception Failure message -> message in
      check_eq "callback failure propagated" ~show:Fun.id "extension callback failed" failed;
      let old = Option.get !escaped in
      rejected "rolled back reference rejected" "reference.unknown" (Kernel_service.kind service old);
      let fresh = singleton (success (Kernel_service.batch service
          [Make_type (Type_variable "γ")])) in
      check "reference identities never reused" (fresh.slot > old.slot));

  run "grades are computed by the kernel" (fun () ->
      let service = Kernel_service.create theory in
      let references = success (Kernel_service.batch service [Axiom_fact (id "excluded_middle")]) in
      let proof = singleton references in
      let theorem = success (Kernel_service.theorem service proof) in
      check "the schema's world is retained" (Kernel.grade theorem = World.classical);
      rejected "cannot lower a grade" "kernel.rejected"
        (Kernel_service.batch service [Infer (Lift (World.intuitionistic, Existing proof))]));

  run "inspection and antiquotation publication" (fun () ->
      let description = success (Kernel_service.inspect service truth) in
      check "constant description" (match description with
        | Kernel_service.Term_view (Constant_view (symbol, typ)) ->
            symbol.name = "T" && success (Kernel_service.kind service typ) = Type_kind
        | _ -> false);
      let definition = singleton (success (Kernel_service.batch service
          [Definition_fact (Logical Conjunction)])) in
      check "logical definition is certified" (success (Kernel_service.kind service definition) = Theorem_kind);
      let foreign = Check.empty_type Kernel.Signature.initial ("Foreign", 0) in
      let variable = Kernel.make_variable ("foreign", Kernel.make_type foreign ("Foreign", [])) in
      rejected "foreign antiquotation" "reference.signature" (Kernel_service.publish_term service variable));

  run "a host object's size is checked once, and its parts are not checked again" (fun () ->
      let service = Kernel_service.create theory in
      let conjunction = Kernel.make_constant (Theory.signature theory) ("/\\", []) in
      let rec chain n = if n = 0 then Syntax.truth_term
        else Kernel.make_application (Kernel.make_application (conjunction, Syntax.truth_term), chain (n - 1)) in
      (* Measured against the same requests on a small object, whose own
         size is all that a check of it costs. *)
      let small = success (Kernel_service.publish_term service (chain 1))
      and large = success (Kernel_service.publish_term service (chain 100)) in
      let cost request reference = snd (work (fun () -> ignore (success (request service reference)))) in
      let first = cost Kernel_service.kind large in
      ignore (cost Kernel_service.kind small);
      check "the first use under a budget traverses the published object" (first > 100);
      check_eq "a later use does not" ~show:string_of_int (cost Kernel_service.kind small) (cost Kernel_service.kind large);
      check_eq "its parts are within the limits it met" ~show:string_of_int
        (cost Kernel_service.inspect small) (cost Kernel_service.inspect large));

  run "capacity failure is atomic" (fun () ->
      let limited = Kernel_service.create ~max_objects:1 theory in
      rejected "object budget" "service.capacity" (Kernel_service.batch limited [
          Make_type (Type_variable "α"); Make_type (Type_variable "β")]);
      let reference = singleton (success (Kernel_service.batch limited [Make_type (Type_variable "γ")])) in
      check "failed reference skipped" (reference.slot > 0);
      rejected "old failed slot cannot be resurrected" "reference.unknown"
        (Kernel_service.kind limited {reference with slot = 0}));
  run "context changes recheck retained handles against nominal signatures" (fun () ->
      let scoped theory = declare theory (fun signature -> Check.empty_type signature ("Scoped", 0)) in
      let declared = scoped theory in
      let session = Kernel_service.create declared in
      let reference = singleton (success (Kernel_service.batch session
          [Make_type (Type_application (id "Scoped", []))])) in
      Kernel_service.rebase session theory;
      rejected "sibling declaration is unavailable" "reference.signature" (Kernel_service.kind session reference);
      Kernel_service.rebase session (scoped theory);
      rejected "same spelling does not restore nominal admission" "reference.signature" (Kernel_service.kind session reference);
      Kernel_service.rebase session declared;
      check "actual imported declaration restores admission"
        (success (Kernel_service.kind session reference) = Kernel_service.Type_kind));
  finish ()
