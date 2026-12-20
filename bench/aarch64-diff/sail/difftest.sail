/* Differential-testing entry point for the Sail Arm-A model.

   This file replaces the model's elfmain.sail. It resets the model, asks the C
   side (difftest_sail.c) to load one test case into memory, installs the
   system-register configuration the C side supplies, enters EL0 by an
   architectural exception return, and steps the model until it leaves EL0.
   Every case ends in an exception: the sentinel BRK at the end of the code,
   or a fault on the way. The C side then reads the final state back through
   difftest_put and from the emulator's memory.

   All values live on the C side, so changing a configuration or a case never
   regenerates the model. */

val difftest_setup = impure {c: "difftest_setup"} : unit -> unit
val difftest_get = impure {c: "difftest_get"} : (string, bits(8)) -> bits(64)
val difftest_put = impure {c: "difftest_put"} : (string, bits(8), bits(64)) -> unit
val difftest_finish = impure {c: "difftest_finish"} : unit -> unit

val step_model : unit -> unit

function step_model() = {
  SEE = -1;
  __TopLevel();
  __CycleEnd()
}

val install_state : unit -> unit

function install_state() = {
  let none : bits(8) = 0x00;
  SCR_EL3 = Mk_SCR_EL3_Type(difftest_get("SCR_EL3", none));
  HCR_EL2 = Mk_HCR_EL2_Type(difftest_get("HCR_EL2", none));
  CPTR_EL3 = Mk_CPTR_EL3_Type(difftest_get("CPTR_EL3", none));
  CPTR_EL2 = Mk_CPTR_EL2_Type(difftest_get("CPTR_EL2", none));
  CPACR_EL1 = Mk_CPACR_EL1_Type(difftest_get("CPACR_EL1", none));
  MDSCR_EL1 = Mk_MDSCR_EL1_Type(difftest_get("MDSCR_EL1", none));
  MAIR_EL1 = Mk_MAIR_EL1_Type(difftest_get("MAIR_EL1", none));
  TCR_EL1 = Mk_TCR_EL1_Type(difftest_get("TCR_EL1", none));
  _TTBR0_EL1 = Mk_TTBR0_EL1_Type(ZeroExtend(difftest_get("TTBR0_EL1", none), 128));
  SCTLR_EL1 = Mk_SCTLR_EL1_Type(difftest_get("SCTLR_EL1", none));
  VBAR_EL1 = difftest_get("VBAR_EL1", none);
  foreach (n from 0 to 30) {
    X_set(n, 64, difftest_get("x", get_slice_int(8, n, 0)))
  };
  SP_EL0 = difftest_get("sp", none);
  foreach (n from 0 to 31) {
    let index = get_slice_int(8, n, 0);
    let high = difftest_get("vhigh", index);
    let low = difftest_get("vlow", index);
    _Z[n] = ZeroExtend(high @ low, MAX_VL)
  };
  FPCR = Mk_FPCR_Type(difftest_get("fpcr", none));
  FPSR = Mk_FPSR_Type(difftest_get("fpsr", none));
  AArch64_ExceptionReturn(difftest_get("pc", none), difftest_get("spsr", none))
}

val report_state : unit -> unit

function report_state() = {
  let none : bits(8) = 0x00;
  foreach (n from 0 to 30) {
    difftest_put("x", get_slice_int(8, n, 0), X_read(n, 64))
  };
  difftest_put("sp", none, SP_EL0);
  foreach (n from 0 to 31) {
    let index = get_slice_int(8, n, 0);
    let v = V_read(n, 128);
    difftest_put("vhigh", index, v[127 .. 64]);
    difftest_put("vlow", index, v[63 .. 0])
  };
  difftest_put("fpcr", none, FPCR.bits);
  difftest_put("fpsr", none, FPSR.bits);
  difftest_put("el", none, ZeroExtend(PSTATE.EL, 64));
  difftest_put("pc", none, _PC);
  difftest_put("ESR_EL1", none, ESR_EL1.bits);
  difftest_put("FAR_EL1", none, FAR_EL1);
  difftest_put("ELR_EL1", none, ELR_EL1);
  difftest_put("SPSR_EL1", none, SPSR_EL1.bits);
  difftest_put("ESR_EL2", none, ESR_EL2.bits);
  difftest_put("ESR_EL3", none, ESR_EL3.bits)
}

val main : unit -> unit

function main() = {
  try {
    __InitSystem();
    difftest_setup();
    install_state();
    let limit = difftest_get("steps", 0x00);
    steps : bits(64) = Zeros(64);
    while PSTATE.EL == EL0 & steps != limit do {
      step_model();
      steps = steps + 1
    };
    difftest_put("steps", 0x00, steps);
    report_state();
    difftest_finish()
  } catch {
    Error_ImplementationDefined(s) => {
      print(concat_str("difftest: unsupported implementation defined behaviour: ", s));
      difftest_finish()
    }
  }
}
