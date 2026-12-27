(** The supports and laws of the definition principles, and the order of the worlds, agree between
    the kernel and the formalisation.

    {!Kernel_cases} drives the kernel over a scenario; the Graded prover checks, in a generated
    theory over [Logic.Graded.Declarations.Support], [Logic.Graded.Derivation.Provided] and
    [Logic.Graded.Worlds], that the formal supports, laws and order are the kernel's. Negative
    controls change one fact and require the failure to be reported at its lemma. *)
open Graded
open Check

let name = "KernelGradeDrift"

let () =
  let scenario = Kernel_cases.scenario () in
  let text = Kernel_cases.support_theory_text ~name scenario in
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--dump" then (helper (); print_string text) else begin

    run "the kernel's records" (fun () ->
        List.iter (fun (d : Kernel_cases.declaration) ->
            List.iter (fun law ->
                check (Kernel_cases.label d ^ ": its laws are at its support")
                  (World.equal (Kernel.grade law) d.support)) d.laws)
          scenario.declarations;
        List.iter (fun (label, tm) -> match tm with
            | Kernel.Variable { var_ty = ty; _ } ->
                check (label ^ ": a free variable is supported by its type")
                  (World.equal (Kernel.term_support tm) (Kernel.type_support ty))
            | _ -> ()) scenario.terms;
        check "the scenario is deterministic"
          (String.equal text (Kernel_cases.support_theory_text ~name (Kernel_cases.scenario ()))));

    let failure_at message candidate =
      match Drift_check.line_of_failure message with
      | Some line -> (match Drift_check.lemma_at candidate line with Some l -> l | None -> "no lemma")
      | None -> "no position" in

    run "the formalisation agrees with the kernel" (fun () ->
        let verdict = Drift_check.verdict name text in
        check (match verdict with
            | None -> "the formalisation agrees with the kernel"
            | Some message -> Printf.sprintf "disagreement at lemma %s\n%s" (failure_at message text) message)
          (Option.is_none verdict));

    (* Negative controls on small texts, so that each costs little: one fact is changed and the failure must be
       reported at the lemma that states it. *)
    let detected control ~rows ~prefix mutate expected =
      run control (fun () ->
          let small = Kernel_cases.support_theory_text ~rows ~prefix ~name scenario in
          let mutated = mutate small in
          check (control ^ ": the text changed") (not (String.equal mutated small));
          let changed_name = name ^ "Changed" in
          let renamed = Drift_check.replace_once ~sub:("theory " ^ name) ~by:("theory " ^ changed_name) mutated in
          match Drift_check.verdict changed_name renamed with
          | None -> check (control ^ ": the prover accepted a changed fact") false
          | Some message ->
              let lemma = failure_at message renamed in
              check_eq (control ^ ": the failure names the lemma") ~show:Fun.id expected
                (if String.length lemma >= String.length expected then String.sub lemma 0 (String.length expected) else lemma)) in
    detected "a changed support is detected" ~rows:false ~prefix:6
      (Drift_check.replace_after ~marker:"lemma support_5_" ~sub:")) = (Below KreiselPutnam CountableChoice)"
         ~by:")) = (Below Intuitionistic NoChoice)")
      "support_5_";
    detected "a changed join of worlds is detected" ~rows:true ~prefix:0
      (Drift_check.replace_after ~marker:"lemma world_join_3:" ~sub:"= (Below KreiselPutnam NoChoice)) ∧"
         ~by:"= (Below Intuitionistic NoChoice)) ∧")
      "world_join_3";
    detected "a changed law is detected" ~rows:false ~prefix:28
      (Drift_check.replace_after ~marker:"lemma injectivity_27_" ~sub:"(declared 4 " ~by:"(declared 3 ")
      "injectivity_27_"
  end;
  finish ()
