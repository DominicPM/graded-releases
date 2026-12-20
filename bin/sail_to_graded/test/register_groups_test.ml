(* The rules of a table of register groups: patterns, the first match, and
   the check that a table divides a model's registers. *)

let table lines = Register_groups.parse ~file:"table" lines

let fails f =
  match f () with
  | _ -> false
  | exception Failure _ -> true

let failure f =
  match f () with
  | _ -> assert false
  | exception Failure message -> message

let contains text part =
  let n = String.length part in
  let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
  go 0

let () =
  let open Register_groups in
  assert (matches "R*" "R0" && matches "R*" "R" && not (matches "R*" "SP"));
  assert (matches "*_EL1" "TCR_EL1" && not (matches "*_EL1" "TCR_EL12"));
  assert (matches "PSTATE" "PSTATE" && not (matches "PSTATE" "PSTATES"));
  assert (matches "A*B*C" "AxxBC" && not (matches "A*B*C" "AxxCB"));
  let general = table [
    "# A comment, and a blank line.";
    "";
    "group\tgeneral\tThe general-purpose registers.";
    "group\tprocess\tThe process state.";
    "registers\tPSTATE\tprocess";
    "registers\tR*\tgeneral";
    "registers\tSP_*\tgeneral" ] in
  assert (List.map (fun group -> group.name) (groups general) = [ "general"; "process" ]);
  let assigned = assign general [ "R0"; "PSTATE"; "SP_EL1"; "R1" ] in
  let names = List.map (fun (register, group) -> register, Option.map (fun group -> group.name) group) in
  assert (names assigned =
          [ "R0", Some "general"; "PSTATE", Some "process"; "SP_EL1", Some "general"; "R1", Some "general" ]);
  let nested = table [
    "group\tstatus\tStatus.";
    "subgroup\tstatus\ttimers\tTimers.";
    "subgroup\ttimers\tvirtual_timers\tVirtual timers.";
    "registers\tCNTV*\tvirtual_timers" ] in
  let paths = List.map (fun (register, owner) ->
      register, Option.fold ~none:[] ~some:(fun group -> List.map (fun part -> part.name) (path group)) owner) in
  assert (paths (assign nested ["CNTV_CTL_EL0"]) = ["CNTV_CTL_EL0", ["status"; "timers"; "virtual_timers"]]);
  assert (fails (fun () -> table ["subgroup\tstatus\ttimers\tUndeclared parent."]));
  let placed = table [
    "group\tstatus\tStatus.";
    "subgroup\tstatus\ttimers\tTimers.";
    "theory\ttimers\tClock.Banks.Timers";
    "record_theory\tstatus\tClock.Status";
    "registers\tCNTV*\ttimers" ] in
  assert (theory_path placed ~record:false "timers" = Some "Clock.Banks.Timers");
  assert (theory_path placed ~record:false "status" = None);
  assert (theory_path placed ~record:true "status" = Some "Clock.Status");
  assert (paths (assign placed ["CNTV_CTL_EL0"]) = ["CNTV_CTL_EL0", ["status"; "timers"]]);
  assert (fails (fun () -> table ["theory\ttimers\tClock.Timers"]));
  assert (fails (fun () -> table ["group\ttimers\tTimers."; "theory\ttimers\tClock..Timers"]));
  assert (fails (fun () -> table ["group\ttimers\tTimers."; "theory\ttimers\tFirst"; "theory\ttimers\tSecond"]));
  (* The first match wins, so a specific rule precedes a general one. *)
  let ordered = table [
    "group\tspe\tThe statistical profiling extension.";
    "group\tpmu\tThe performance monitors.";
    "registers\tPMS*\tspe";
    "registers\tPMCR_EL0\troot";
    "registers\tPM*\tpmu" ] in
  assert (names (assign ordered [ "PMSCR_EL1"; "PMCR_EL0"; "PMCCNTR_EL0" ]) =
          [ "PMSCR_EL1", Some "spe"; "PMCR_EL0", None; "PMCCNTR_EL0", Some "pmu" ]);
  (* Every register in a group, and no rule or group the model does not use. *)
  assert (contains (failure (fun () -> assign general [ "R0"; "PSTATE"; "SP_EL1"; "FPCR" ]))
            "the register FPCR matches no rule");
  assert (contains (failure (fun () -> assign general [ "R0"; "PSTATE" ]))
            "table:7: the pattern SP_* is the first match of no register");
  let shadowed = table [
    "group\tpmu\tThe performance monitors.";
    "group\tspe\tThe statistical profiling extension.";
    "registers\tPM*\tpmu";
    "registers\tPMS*\tspe" ] in
  let message = failure (fun () -> assign shadowed [ "PMSCR_EL1"; "PMCR_EL0" ]) in
  assert (contains message "the pattern PMS* is the first match of no register");
  assert (contains message "the group spe has no register");
  (* Malformed rows. *)
  assert (fails (fun () -> table [ "group\tGeneral\tUpper case." ]));
  assert (fails (fun () -> table [ "group\troot\tReserved." ]));
  assert (fails (fun () -> table [ "group\tgeneral\t" ]));
  assert (fails (fun () -> table [ "group\tgeneral\tOnce."; "group\tgeneral\tTwice." ]));
  assert (fails (fun () -> table [ "registers\tR*\tgeneral" ]));
  assert (fails (fun () -> table [ "group\tgeneral\tG."; "registers\tR*\tgeneral"; "registers\tR*\tgeneral" ]));
  assert (fails (fun () -> table [ "R0\tgeneral" ]));
  (* A table given on the command line parses, as the Arm model's does. *)
  Array.iteri (fun i path -> if i > 0 then ignore (load path)) Sys.argv
