(** A native search provider proposes certificates for certified search
    whatever equations it was generated for, and the checker decides every
    certificate it proposes: a stale provider still closes the goal with a
    certificate the kernel checks, a stale provider whose certificate is not
    accepted fails the claim at once as an out-of-date build, naming its
    export, and the kernel's search never replaces a current provider's, nor
    stands in for a missing provider of a search that expects one, unless
    [GRADED_NATIVE=fallback] allows it, and then with a [proof.fallback]
    warning; a kernel search is the kernel's by design. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end)

let definitions = {|theory NativeSearchFixture where
open import Data.Boolean.Basic

/// The proposition a Boolean problem denotes.
def denotes : bool → prop where
  denotes p = lift p

/// A certificate accepts only a true problem and a true witness.
def accepts : bool → bool → prop where
  accepts p c = lift (p && c)

/// Accepted certificates prove their problems.
lemma accepts_sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)

/// A search proposing the witness true.
def propose : bool → bool where
  propose p = True

/// A search proposing the witness false, which the checker refuses.
def mislead : bool → bool where
  mislead p = False

/// A denoted problem holds.
lemma claim_holds:
  shows ∀p. denotes p ⇒ lift p
by (auto simp: denotes.def)

/// Booleans decided by proposing a witness, a search computed in the kernel
/// by design.
reflection booleans : bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term kernel_search = propose,
  fact claim = claim_holds
}

/// Booleans decided by the same search, expected to have a native provider.
reflection expected : bool → bool → bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose,
  fact claim = claim_holds
}

/// Booleans whose search proposes a refused witness.
reflection misled : bool → bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = mislead,
  fact claim = claim_holds
}
|}

let check_text ?on_warning text =
  match parse_theory (Source.make ~uri:"memory:///NativeSearchFixture.grd" ~version:0 (definitions ^ text)) with
  | Error diagnostic -> Error diagnostic
  | Ok document ->
      Theory_document.check ~options:{Theory_document.default_check_options with on_warning}
        (Theory.import ~name:document.name Fixture.theory []) document

let fallback (warning : Diagnostic.t) = warning.code = Diagnostic.Proof_fallback

(* A proof that checks, with the fallback warnings its commands report and
   those reported to [on_warning] as they were given. *)
let proves name text =
  let early = ref [] in
  match check_text ~on_warning:(fun warning -> early := warning :: !early) text with
  | Ok checked ->
      List.concat_map (fun (result : Theory_document.result) -> List.filter fallback result.warnings) checked.results,
      List.filter fallback !early
  | Error diagnostic -> Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) false; [], []
let refuses name expected text = match check_text text with
  | Ok _ -> Check.check (name ^ ": the proof was accepted") false
  | Error diagnostic ->
      Check.check (name ^ ": " ^ diagnostic.Diagnostic.message) (contains diagnostic.Diagnostic.message expected)
let unwarned name text =
  let reported, early = proves name text in
  Check.check (name ^ ": no fallback is reported: "
               ^ String.concat "; " (List.map (fun (w : Diagnostic.t) -> w.message) (reported @ early)))
    (reported = [] && early = [])

(* Run an action with [GRADED_NATIVE] set to a value, and unset after it. *)
let native value action =
  Unix.putenv "GRADED_NATIVE" value;
  Fun.protect ~finally:(fun () -> Unix.putenv "GRADED_NATIVE" "") action

(* What a refusal of the kernel's fallback says. *)
let strict_refusal = "only where GRADED_NATIVE=fallback allows it"

let true_holds = {|
/// The truth of true.
lemma true_holds:
  shows lift True
by (certify misled)
|}

(* The fixture's theory, the equations its computations read, and a search
   constant and Boolean constructor of it. *)
let theory = match check_text "" with
  | Ok checked -> checked.theory
  | Error diagnostic -> failwith diagnostic.Diagnostic.message
let equations = Theory.constant_equations theory
let constant name = Kernel.make_constant (Theory.signature theory) (name, [])
let mislead = constant "NativeSearchFixture.mislead"
let digest = Native_search.digest equations mislead
let boolean value = constant (if value then "Data.Boolean.Basic.True" else "Data.Boolean.Basic.False")
(* A provider given its certificate reads nothing through the kernel. *)
let read = {Native_search.evaluated = 0; seconds = 0.; notes = []; reports = []}
let register ?(digest = digest) search provider =
  Native_search.register ~export:"fixture" ~search ~digest
    ~equations:(Native_search.equation_digests equations (constant search)) provider
let provide ?digest certificate =
  register ?digest "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> boolean certificate, read)

let () =
  (* First, before any proof has installed them. *)
  run "the native providers install once from several domains at once" (fun () ->
      let installers = List.init 4 (fun _ -> Domain.spawn (fun () ->
          match Native_providers.install () with
          | () -> true
          | exception _ -> false)) in
      check "every domain returns with the providers installed" (List.for_all Domain.join installers));

  run "the digest covers the search and every equation it reaches" (fun () ->
      check "the digest is stable" (digest = Native_search.digest equations mislead);
      check "another search has another digest"
        (digest <> Native_search.digest equations (constant "NativeSearchFixture.propose"));
      check "a search without equations has another digest"
        (digest <> Native_search.digest (fun _ -> []) mislead);
      (* A request pays alike whatever earlier ones digested. *)
      let again, charges = Work_budget.measured (fun () -> Native_search.digest equations mislead) in
      check "a digest charges no work budget" (charges = 0 && again = digest));

  run "a current provider proposes the certificate the checker accepts" (fun () ->
      refuses "without a provider the claim is refused, not computed by the kernel" strict_refusal true_holds;
      native "fallback" (fun () ->
          refuses "without a provider the misleading kernel search is refused when allowed" "computes to false" true_holds);
      provide true;
      unwarned "the native certificate is accepted" true_holds;
      Native_search.unregister "NativeSearchFixture.mislead");

  (* The kernel's own search proposes a refused witness, so only a native
     certificate, checked by the kernel, proves these claims. *)
  run "a provider generated for other equations still proposes the certificate the kernel checks" (fun () ->
      provide ~digest:(String.make 64 '0') true;
      unwarned "the stale provider's certificate is accepted" true_holds;
      Native_search.unregister "NativeSearchFixture.mislead");

  run "the provider generated for these equations is consulted first, and the others after it" (fun () ->
      provide true;
      provide ~digest:(String.make 64 '0') false;
      unwarned "the current provider's certificate is used, though registered first" true_holds;
      Native_search.unregister "NativeSearchFixture.mislead";
      provide false;
      provide ~digest:(String.make 64 '0') true;
      unwarned "the stale provider's certificate is checked after the current one's is refused" true_holds;
      Native_search.unregister "NativeSearchFixture.mislead");

  run "a provider's runtime fault refuses the claim, or, where allowed, falls back to the kernel's search" (fun () ->
      register "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> invalid_arg "index out of bounds");
      refuses "the provider's fault is named" "failed: Invalid_argument" true_holds;
      refuses "the kernel's search is not run in its place" strict_refusal true_holds;
      native "fallback" (fun () ->
          refuses "the kernel's misleading search is used, and the provider's fault is named"
            "failed: Invalid_argument" true_holds;
          refuses "the kernel computed the search" "computes to false" true_holds);
      Native_search.unregister "NativeSearchFixture.mislead");

  run "a provider's refusals and recoverable faults are its reasons, and its other faults escape" (fun () ->
      List.iter (fun (name, fault, reason) ->
          register "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> raise fault);
          refuses ("a provider's " ^ name ^ " is named as its failure") reason true_holds;
          Native_search.unregister "NativeSearchFixture.mislead")
        ["Not_found", Not_found, "failed: Not_found";
         "Division_by_zero", Division_by_zero, "failed: Division_by_zero"];
      List.iter (fun (name, fault, report) ->
          register "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> raise fault);
          check ("a provider's " ^ name ^ " is a defect of the checker, not a refusal or a fallback")
            (match check_text true_holds with
             | Ok _ -> false
             | Error diagnostic ->
                 contains diagnostic.Diagnostic.message "This is a defect of the checker"
                 && contains diagnostic.Diagnostic.message report
             | exception _ -> false);
          Native_search.unregister "NativeSearchFixture.mislead")
        ["Assert_failure", Assert_failure ("provider.ml", 1, 2), "Assertion failed";
         "Match_failure", Match_failure ("provider.ml", 3, 4), "Pattern matching failed";
         "Failure", Failure "the table is empty", "the table is empty"];
      register "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> raise Out_of_memory);
      check "a provider's Out_of_memory is not recovered from"
        (match check_text true_holds with
         | _ -> false
         | exception Out_of_memory -> true);
      Native_search.unregister "NativeSearchFixture.mislead");

  run "a refused certificate from a current provider fails at once, without the kernel's search" (fun () ->
      provide false;
      let early = ref [] in
      (match check_text ~on_warning:(fun warning -> early := warning :: !early) true_holds with
       | Ok _ -> check "the refused certificate proves nothing" false
       | Error diagnostic ->
           List.iter (fun expected -> check ("the refusal says " ^ expected ^ ": " ^ diagnostic.message) (contains diagnostic.message expected))
             ["finds no certificate the checker accepts";
              "NativeSearchFixture.mislead computed";
              "False";
              "computing the search in the kernel would give the same answer"]);
      check "no fallback is reported" (List.filter fallback !early = []);
      Native_search.unregister "NativeSearchFixture.mislead");

  run "a stale provider whose certificate is refused fails the claim, naming its export" (fun () ->
      (* Generated when the equations of propose were others. *)
      Native_search.register ~export:"fixture" ~search:"NativeSearchFixture.propose" ~digest:(String.make 64 '0')
        ~equations:(List.map (fun (name, digest) ->
            name, if name = "NativeSearchFixture.propose" then String.make 64 '0' else digest)
            (Native_search.equation_digests equations (constant "NativeSearchFixture.propose")))
        (fun ~allowance:_ _ _ _ -> boolean false, read);
      let early = ref [] in
      (match check_text ~on_warning:(fun warning -> early := warning :: !early) {|
/// The truth of true, with only a stale native provider.
lemma true_holds:
  shows lift True
by (certify booleans)
|} with
       | Ok _ -> check "the stale provider's refused certificate proves nothing" false
       | Error diagnostic ->
           List.iter (fun expected -> check ("the refusal says " ^ expected ^ ": " ^ diagnostic.message)
                         (contains diagnostic.message expected))
             ["the fixture export was generated for other equations of NativeSearchFixture.propose";
              "the equations of NativeSearchFixture.propose changed, in NativeSearchFixture";
              "regenerate the fixture export with `make regenerate-exports EXPORT=fixture` and rebuild the prover"]);
      check "the kernel's search is not run in its place" (List.filter fallback !early = []);
      Native_search.unregister "NativeSearchFixture.propose");

  run "an export generated for other equations than the library's is stale for any use of it" (fun () ->
      let environment theory =
        let control = Search_control.start Search_control.default in
        Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
      let table = Native_search.equation_digests equations (constant "NativeSearchFixture.propose") in
      check "the fixture's search reaches constants with equations" (table <> []);
      let staleness ?(theory = theory) table =
        Native_search.record ~export:"staleness" table;
        Native_search.export_staleness (environment theory) ~export:"staleness" in
      check "an export without a table cannot be compared"
        (Native_search.export_staleness (environment theory) ~export:"unknown" = None);
      check "an export generated for the library's equations is current" (staleness table = None);
      let altered name = List.map (fun (known, digest) -> known, if known = name then String.make 64 '0' else digest) table in
      let changed = fst (List.hd table) in
      (match staleness (altered changed) with
       | None -> check "the changed equations are noticed" false
       | Some reason ->
           List.iter (fun expected -> check ("the refusal says " ^ expected ^ ": " ^ reason) (contains reason expected))
             ["the staleness export was generated for other equations";
              "the equations of " ^ changed ^ " changed";
              "make regenerate-exports EXPORT=staleness"]);
      (* The first theory asked about need not have every constant: one that
         has them later is still compared. *)
      let own = "NativeSearchFixture.propose" in
      let late = altered own in
      check "a theory without the changed constant finds nothing" (staleness ~theory:Fixture.theory late = None);
      check "a theory with it does, though another was asked first" (staleness late <> None);
      (* A theory checked again after an edit declares its constants anew. *)
      let revised = match check_text "" with
        | Ok checked -> checked.theory
        | Error diagnostic -> failwith diagnostic.Diagnostic.message in
      check "another declaration of the constant is compared afresh"
        (staleness ~theory:revised late <> None && staleness ~theory:revised table = None));

  run "a constant's code equations are compared only where the theory has them" (fun () ->
      let text = {|
/// A Boolean, by its cases.
def twice : bool → bool where
  twice b = (if b then True else False)
|} and code = {|
/// The same Boolean, without a test.
lemma twice_code [code]:
  shows twice b = b
by (cases b; simp add: twice.def)
|} in
      let checked text = match check_text text with
        | Ok checked -> checked.theory
        | Error diagnostic -> failwith diagnostic.Diagnostic.message in
      let before = checked text and after = checked (text ^ code) in
      let table theory = Native_search.equation_digests (Theory.constant_equations theory)
          (Kernel.make_constant (Theory.signature theory) ("NativeSearchFixture.twice", [])) in
      let staleness theory table =
        Native_search.record ~export:"code" table;
        let control = Search_control.start Search_control.default in
        Native_search.export_staleness ~export:"code"
          (Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory)))) in
      let recorded = table after in
      check "the code equations are part of what was exported" (recorded <> table before);
      check "a theory with them is current" (staleness after recorded = None);
      check "a theory before them is not stale" (staleness before recorded = None);
      let name = "NativeSearchFixture.twice" in
      let other = List.map (fun (known, digest) -> known, if known = name then String.make 64 '0' else digest) recorded in
      check "changed code equations are noticed" (staleness after other <> None));

  run "sat and smt refuse a stale export they may call, and try no other route" (fun () ->
      let altered = List.map (fun (name, _) -> name, String.make 64 '0') (Native_search.equation_digests equations mislead) in
      let recorded export = Option.value ~default:[] (List.assoc_opt export Graded_solvers.Export_equations.tables) in
      List.iter (fun (method_, export) ->
          let claim = Printf.sprintf {|
/// A proposition implies itself.
lemma reflexive:
  shows P ⇒ P
by %s
|} method_ in
          Native_search.record ~export (recorded export);
          unwarned (method_ ^ " proves it with a current export") claim;
          Fun.protect ~finally:(fun () -> Native_search.record ~export (recorded export)) (fun () ->
              Native_search.record ~export altered;
              refuses (method_ ^ " names the command") ("make regenerate-exports EXPORT=" ^ export) claim))
        ["sat", "bitwise"; "sat", "bitvector_compiler"; "smt", "lra"; "smt", "integers"]);

  run "every export called directly records the equations it was generated for" (fun () ->
      List.iter (fun export ->
          check (Printf.sprintf "src/automation/solvers/%s.equations is missing, so a stale %s is not noticed; \
                                 regenerate it with: make regenerate-exports EXPORT=%s" export export export)
            (List.mem_assoc export Graded_solvers.Export_equations.tables))
        ["lra"; "integers"; "bitwise"; "bitvector_compiler"]);

  run "a constant the export's table lacks, as a primitive that has since gained equations, is reported as changed" (fun () ->
      (* Generated when propose had no equations, so its table left it out. *)
      Native_search.register ~export:"fixture" ~search:"NativeSearchFixture.propose" ~digest:(String.make 64 '0')
        ~equations:(List.filter (fun (name, _) -> name <> "NativeSearchFixture.propose")
            (Native_search.equation_digests equations (constant "NativeSearchFixture.propose")))
        (fun ~allowance:_ _ _ _ -> boolean false, read);
      refuses "the refusal names the constant that gained equations"
        "the equations of NativeSearchFixture.propose changed, in NativeSearchFixture" {|
/// The truth of true, with only a provider generated before propose had equations.
lemma true_holds:
  shows lift True
by (certify booleans)
|};
      Native_search.unregister "NativeSearchFixture.propose");

  run "a kernel search is left to the kernel without a warning, within its bound" (fun () ->
      unwarned "the kernel's search is the registration's route" {|
/// The truth of true, by the kernel's search.
lemma true_holds:
  shows lift True
by (certify booleans)
|};
      refuses "a kernel search exceeding its bound says why the kernel computed it"
        "the kernel computed the search NativeSearchFixture.propose, which its registration computes in the kernel" {|
/// The truth of true, by a kernel search without room for a rewrite.
lemma true_holds:
  shows lift True
by (certify (limit 0) booleans)
|});

  run "where allowed, a search that expects a native provider warns when none is registered" (fun () ->
      native "fallback" @@ fun () ->
      let reported, early = proves "the kernel's search still proves the claim" {|
/// The truth of true, by a search whose provider is missing.
lemma true_holds:
  shows lift True
by (certify expected)
|} in
      let names (warnings : Diagnostic.t list) = List.exists (fun (warning : Diagnostic.t) ->
          contains warning.message "NativeSearchFixture.propose since no native provider of it is registered"
          && contains warning.message "kernel_search") warnings in
      check "the method's warning names the missing provider and both remedies" (names reported);
      check "the warning is given as the fallback starts" (names early);
      refuses "a kernel search exceeding its bound says that no provider is registered"
        "the kernel computed the search NativeSearchFixture.propose since no native provider of it is registered" {|
/// The truth of true, by a search without its provider or room for a rewrite.
lemma true_holds:
  shows lift True
by (certify (limit 0) expected)
|});

  run "by default the kernel's routes to a slow search are refused, naming the remedies" (fun () ->
      let missing = {|
/// The truth of true, by a search whose provider is missing.
lemma true_holds:
  shows lift True
by (certify expected)
|} in
      let refused name text =
        match check_text text with
        | Ok _ -> check (name ^ ": the proof was accepted") false
        | Error diagnostic ->
            List.iter (fun expected ->
                check (name ^ " says " ^ expected ^ ": " ^ diagnostic.message) (contains diagnostic.message expected))
              [strict_refusal; "set GRADED_NATIVE=fallback"] in
      List.iter (fun setting ->
          native setting (fun () ->
              refused ("a search without a provider, GRADED_NATIVE=" ^ setting) missing;
              refuses "the refusal names the missing provider"
                "NativeSearchFixture.propose since no native provider of it is registered" missing;
              refuses "the refusal says to export the search or declare a kernel search" "kernel_search" missing;
              register "NativeSearchFixture.mislead" (fun ~allowance:_ _ _ _ -> invalid_arg "index out of bounds");
              refused ("a provider that could not run, GRADED_NATIVE=" ^ setting) true_holds;
              Native_search.unregister "NativeSearchFixture.mislead";
              unwarned "a kernel search that is the registration's route is still run" {|
/// The truth of true, by the kernel's search.
lemma true_holds:
  shows lift True
by (certify booleans)
|}))
        [""; "strict"];
      native "fallback" (fun () -> ignore (proves "GRADED_NATIVE=fallback lets the kernel prove the claim" missing));
      native "fallbak" (fun () ->
          refuses "another setting is refused, naming the ones there are" "GRADED_NATIVE must be strict or fallback" missing));

  run "a registration declares one search" (fun () ->
      refuses "a search and a kernel search together are refused" "declares both a search and a kernel search" {|
/// Booleans with two searches.
reflection doubled : bool → bool → bool → bool by certify where {
  checker = accepts,
  interpretation = denotes,
  soundness = accepts_sound,
  term search = propose,
  term kernel_search = propose,
  fact claim = claim_holds
}

/// The truth of true, by a registration with two searches.
lemma true_holds:
  shows lift True
by (certify doubled)
|});

  run "a search that spends its allowance is not run again, nor another registration tried" (fun () ->
      let runs = ref 0 in
      register "NativeSearchFixture.mislead"
        (fun ~allowance:_ _ _ _ -> incr runs; raise (Native_search.Allowance_spent "the steps are spent"));
      refuses "the exhaustion refuses the proof, though the next registration would prove it"
        "ran out: the steps are spent" {|
/// The truth of true, after an exhausted search.
lemma true_holds:
  shows lift True
by (certify misled booleans)
|};
      check_eq "the exhausted search ran once" ~show:string_of_int 1 !runs;
      Native_search.unregister "NativeSearchFixture.mislead");

  finish ()
