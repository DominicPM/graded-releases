(* The word splitter on names whose words are easy to get wrong: versions,
   which start a word, and the ordinary names that look like them but do
   not; Arm's mixed-case acronyms; and runs of capitals. Constructors are
   checked too, since they are UpperCamelCase from the same words. *)

let cases =
  [ ("PMUv3p5", "pmu_v3p5"); ("GICv3", "gic_v3"); ("MPAMv2_MSC", "mpam_v2_msc"); ("Debugv8p9", "debug_v8p9");
    ("rev16", "rev16"); ("prev2", "prev2"); ("ELUsingAArch32", "el_using_aarch32");
    ("TakeUnmaskedPhysicalSErrorInterrupts", "take_unmasked_physical_serror_interrupts");
    ("CP15RTTrap", "cp15rt_trap"); ("EL2Enabled", "el2_enabled"); ("AddWithCarry", "add_with_carry");
    ("HaveSVE2p1", "have_sve2p1") ]

(* Constructors of the model's exception type, which share its prefix. *)
let exceptions =
  [ "Exception_SError"; "Exception_IRQ"; "Exception_FIQ"; "Exception_PCAlignment"; "Exception_NV2DataAbort";
    "Exception_SoftwareBreakpoint"; "Exception_AArch32_NonDebugState" ]

let constructors =
  List.combine exceptions
    [ "SError"; "Irq"; "Fiq"; "PcAlignment"; "Nv2DataAbort"; "SoftwareBreakpoint"; "AArch32NonDebugState" ]

let () =
  let split name = String.concat "_" (Naming.words name) in
  let word_failures = List.filter (fun (name, expected) -> split name <> expected) cases in
  List.iter (fun (name, expected) -> Printf.printf "%s: expected %s, split as %s\n" name expected (split name))
    word_failures;
  let constructor name = Naming.constructor ~siblings:exceptions name in
  let constructor_failures = List.filter (fun (name, expected) -> constructor name <> expected) constructors in
  List.iter (fun (name, expected) ->
    Printf.printf "%s: expected the constructor %s, named %s\n" name expected (constructor name))
    constructor_failures;
  if word_failures <> [] || constructor_failures <> [] then exit 1
