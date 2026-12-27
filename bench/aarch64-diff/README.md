# EL0 differential testing of the AArch64 model

This harness compares EL0 test cases on an Apple silicon Mac and on the C
emulator generated from the Arm Sail model (sail-arm `7d058164`,
`arm-v9.4-a`, Sail 0.20.3). A third comparison with Graded is planned.
When results differ, check the test case, the host configuration, the
runners and the model before attributing the difference to any one of them.

| File | Role |
| --- | --- |
| `src/state.{h,c}` | the case and result format, shared by every runner |
| `src/generate.c` | deterministic case generator |
| `src/run_hardware.c` | runs cases at EL0 on this processor |
| `src/run_sail.c`, `sail/difftest.sail` | run cases on the Sail emulator |
| `src/compare.c` | compares two result streams |
| `check_encodings.py` | cross-checks encodings against AARCHMRS and LLVM |
| `corpus/` | the two corpora and their pinned expectations |
| `check.sh` | the regression test |

## Use

Run these commands in `bench/aarch64-diff` on macOS arm64. For `check`,
`corpus` and `encodings`, set `AARCHMRS` to the directory containing the
unpacked 2026-09 release (build 868). The encoding check needs Python 3 and
Apple’s LLVM tools. For the optional emulator, first run `make sail-arm-sources`
from the repository root and set up the [Sail toolchain](../../bin/sail_to_graded/README.md#toolchain).

```
make                # the generator, the hardware runner and the comparer
make check          # the regression test
make sail           # the Sail emulator (slow: see below)
make corpus         # regenerate the corpus and its expectations from this machine
make encodings      # the encoding cross-check alone
```

After `make sail`, you can also compare a fresh sample manually.

```
_build/generate --seed 7 --count 5000 > /tmp/random.cases
_build/run_hardware < /tmp/random.cases > /tmp/random.hardware
_build/run_sail < /tmp/random.cases > /tmp/random.sail
_build/compare --hardware /tmp/random.hardware /tmp/random.sail
```

## The format (version 1)

Cases and results use one `key value` pair per line. Hexadecimal values
use lower-case digits, a fixed width and no `0x` prefix. Readers skip blank
lines and lines starting with `#`. They require the version and layout below
and a step bound.

```
format 1
layout code 0000400000000000 data 0000400000010000 page 4000 window 100
steps 4096
```

The decimal `steps` field bounds the number of instructions retired
after the ERET into EL0. A run that reaches the bound without taking an
exception stops with outcome `timeout`.

A case is an initial EL0 state:

```
case <name>
code <w0> <w1> ...          32-bit words, little-endian from the code address;
                            the last is the sentinel d43a3fe0 (BRK #0xd1ff)
window <512 hex digits>     the first 256 bytes of the data page
x0 <16 digits> ... x30      x18 is always 0
sp <16>                     SP_EL0
pc <16>                     the code address
nzcv <1 digit>              N, Z, C, V as bits 3 to 0
fpcr <8>
fpsr <8>
v0 <32 digits> ... v31      the high 64 bits first
end
```

A result is the state at the first exception taken from EL0:

```
result <name>
outcome exception | timeout | unsupported <layer>: <reason>
esr <16>                    ESR_EL1
far <16>                    FAR_EL1, or 0 unless the exception class makes it
                            valid (0x20 to 0x25, 0x34, 0x35)
x0 ... v31                  as in a case; pc is ELR_EL1, nzcv is SPSR_EL1[31:28]
window <512>                the same 256 bytes after the run
page_hash <16>              FNV-1a (64-bit) of the whole 16 KiB data page
end
```

A `timeout` or `unsupported` result has only its outcome line. An unsupported
outcome names the layer that could not judge the case (`hardware`, `sail`,
`translator`, `graded`) and why. It is reported, never skipped.

## The machine every case runs on

Memory:
- The code page is 16 KiB at the code address. It is readable and executable
  at EL0, not writable, and zero apart from the code (zero is `UDF #0`).
- The data page is 16 KiB at the data address. It is readable and writable,
  never executable, and zero beyond the window.
- Everything else is unmapped.

The generator (`src/generate.c`) follows these conventions for reproducible runs.
- x18 is never written, since macOS reserves it;
- x28 and SP are the base registers, kept inside the window on every path;
- branches go only forward, never into the middle of a multi-instruction
  group, so a run retires fewer instructions than its code has words, far
  below the step bound;
- in the `seed` corpus, one case in eight contains a deliberate fault:
  - UDF, BRK, HVC, SMC;
  - an EL1 register read;
  - a load from an unmapped address;
  - a store to the code page;
  - an SP-alignment fault;
  - a branch to a misaligned address.

### EL0 system configuration

The Sail run starts from the model's cold reset at EL3. It installs these
values, then enters EL0 through the architecture's own `AArch64_ExceptionReturn`
with SPSR = the case's NZCV and EL0t, DAIF clear. The values are the
`configuration` table of `src/run_sail.c`. They model the EL0 environment
that macOS provides to a process.

| Register | Value | Meaning |
| --- | --- | --- |
| SCR_EL3 | `0x431` | NS: lower levels Non-secure; RW: lower levels AArch64; bits 5:4 RES1 |
| HCR_EL2 | `0x80000000` | RW: EL1 is AArch64; no virtualisation and no traps |
| CPTR_EL3 | `0` | no FP/SIMD trap; SVE and SME trapped (EZ = ESM = 0) |
| CPTR_EL2 | `0x33ff` | TFP = 0; TZ, TSM and the RES1 bits set |
| CPACR_EL1 | `0x300000` | FPEN = 11: FP/SIMD at EL0 and EL1; SVE, SME disabled |
| MDSCR_EL1 | `0` | no debug, no single step |
| MAIR_EL1 | `0xff` | attribute 0: Normal, inner and outer write-back |
| TCR_EL1 | `0x580903510` | T0SZ = 16, 4 KiB granule, walks write-back inner shareable, EPD1, IPS = 48 bits, TBI0 = 0 |
| TTBR0_EL1 | `0x10000000` | four-level identity map of the two pages |
| SCTLR_EL1 | `0x34d5d81d` | M, C, SA, SA0, EOS, I, DZE, UCT, nTWI, nTWE, TSCXT, EIS, SPAN, UCI, nTLSMD, LSMAOE; A = 0 (no alignment checking); pointer authentication, BTI, MTE off |
| VBAR_EL1 | `0` | the run stops before the vector |

The page tables live at physical `0x10000000` to `0x10003fff`, outside the
memory any case can reach. Features and IMPDEF choices are the model's
defaults (see the IMPDEF table below).
`run_sail -C name=value` passes a profile's settings to the model's
`__SetConfig`.

### IMPDEF choices

The Sail model answers each IMPLEMENTATION DEFINED question by its ASL string,
in `ImpDefBool`, `ImpDefInt` and `ImpDefBits` of the pinned `src/impdefs.sail`.
Most answers are constants compiled into the model. A few read a
configuration register (named in the table), which `-C` can set. The table
lists the questions an EL0 case can reach, with the model's answer and why the
corpus does not depend on it.

| ASL string | Model | Why the corpus does not depend on it |
| --- | --- | --- |
| `Support trapping of floating-point exceptions` | true | FPCR trap enables are always zero: the generator writes only RMode, FZ and DN |
| `IMPLEMENTED_trapping of floating-point exceptions` | true | as above |
| `Floating-Point Traps Information` | true | as above |
| `vector instructions set TFV to 1` | true | as above: no floating-point trap is taken |
| `FEAT_LSE2: access is atomic` | false | single-copy atomicity is invisible to a single-threaded run |
| `Apply effective shareability at stage 1` | true (`__apply_effective_shareability`) | the identity map gives every page one memory type |
| `Permission fault on EL0 IC_IVAU execution` | false | no case issues cache maintenance |
| `Reserved Control Space EL0 Trapped` | true | no case uses the reserved system-register space |
| `Fault on TxSZ value below minimum`, `Fault on TxSZ value above maximum` | false | T0SZ = 16 is in range |
| `Maximum Physical Address Size` | 56 (`__supported_pa_size`) | every address the identity map uses lies below 2^47, inside the 48-bit IPS of TCR_EL1 |

A case that reaches a choice not listed here is a generator change: add the
row, with the processor's behaviour, before committing the case.

## Comparing hardware with a model

`compare --hardware` masks exactly two things when one side ran on the
processor. Both are properties of the environment, not of the architecture:

- macOS reports only ESR[31:0], so ESR[63:32] (ISS2) is not compared.
- The level of a translation fault depends on the page-table geometry: macOS
  uses a 16 KiB granule, the Sail run a 4 KiB one. So the level bits of a
  translation-fault status code (DFSC/IFSC `0001LL`) are not compared.

Without `--hardware`, the comparator applies neither mask.

## The hardware runner

`run_hardware` needs macOS on arm64. It runs as an ordinary process: no
entitlements and no hardened runtime. The results in `corpus/` come from macOS
26.2 (25C56) on an Apple M5, and every hardware result stream names its host
in a comment.

- **Mapping.** The two pages are mapped at their fixed addresses. The code page
  is written while read-write and then, after `sys_icache_invalidate`, made
  read-execute with `mprotect`, so no page is ever writable and executable at
  once. `MAP_JIT` is not used, because macOS refuses `MAP_FIXED` with it and
  ignores an address hint. The runner refuses to start if either address is
  taken.
- **Entry and exit.** These go through signal frames, so no harness code runs
  inside a case. A trap's handler overwrites its ucontext with the case's
  registers and returns into the code. The exception that ends the case, the
  sentinel BRK or a fault, arrives in the same handler on an alternate stack.
  The handler records the ucontext with ESR and FAR and jumps back.
- **Step bound.** EL0 cannot count retired instructions, so the step bound
  holds by the corpus's forward-only branches. A half-second wall-clock limit
  guards the runner, and reports `unsupported hardware` if it ever fires.
- **BRK immediates.** macOS kills a process that executes `BRK #0xb000` to
  `#0xbfff` instead of raising SIGTRAP, so the generator never emits them.

## The Sail emulator

`make sail` builds the emulator in `_build/sail` (`SAIL_BUILD`). It uses the
graded-sail opam switch and the pinned sail-arm sources (`SAIL_ARM`, by default
the checkout that the repository's `make sail-arm-sources` clones), with
`sail/difftest.sail` as the entry point in place of the model's
`elfmain.sail`. `make check`, `make corpus` and `make encodings` need
`AARCHMRS`, the directory of an unpacked AARCHMRS release.

- **Cost.** Generating and compiling the model takes tens of minutes and
  several gigabytes of memory, so both steps run under `nice`.
- **What the C side controls.** The entry point takes every value from
  `src/run_sail.c`. A new case or configuration rebuilds only the small C glue,
  never the model.
- **Isolation.** Each case runs in a forked child of an initialised model, so
  cases cannot affect each other. A model assertion or uncaught Sail exception
  becomes `unsupported sail`.

## Planned comparison with Graded

Neither `make check` nor `check.sh` runs Graded. The committed results come
from hardware. The proposed third runner would use private Graded MCP proofs
to compare the translated specification with those results.

The [generated specification](../../src/libraries/aarch64/Language/AArch64/Specification/Functions)
already defines instruction fetch (`Other.fetch_instr`), branch decoders
(`Branch.decode_b_condition` and `Branch.decode_ret`), loads and stores
(`LoadStore.decode_ldr_immediate_unsigned` and
`LoadStore.decode_str_immediate_unsigned`) and system instructions and
exceptions (`Decoding.AArch64.Dispatch.decode_mrs`, `decode_svc` and
`decode_brk`). The presence of a decoder alone does not show that a corpus
word reaches it or that a particular environment reproduces the host result.

A first comparison could use the subset of `scalar` expressible by
`Assembly.Instruction.instruction`, such as shifted-register ADD and SUB,
move-wide instructions and multiply-add. For each case the runner would need to

1. recover the typed instructions from the corpus and prove that
   `encode_instruction` reproduces each word,
2. establish the dispatch assumptions of
   [`Fetch.Execute`](../../src/libraries/aarch64-logic/Language/AArch64/ProgramLogic/Fetch/Execute.grd)
   for those words and relate the initial machine state to the case,
3. show that execution reaches the expected exception within the step bound
   and compare the observable state, including memory, under the hardware masks.

The specification permits choices for architecturally unknown values. A
proof that one execution matches the host would leave open whether other
permitted executions differ. A runner should distinguish those claims and
report cases outside its scope as `unsupported graded`.

## Encodings

`check_encodings.py` checks every distinct word of the corpus.

- **Against AARCHMRS.** Instructions.json (AARCHMRS 2026-09, build 868) must
  decode the word to exactly one A64 encoding. The decoder evaluates the
  encodings' field conditions, treating feature tests as true. The word must
  respect the encoding's should-be bits, and the generator's intended mnemonic
  must be the encoding's or one of its aliases'.
- **Against LLVM.** Apple's LLVM (clang's integrated assembler and
  llvm-objdump) must disassemble the word to that mnemonic or an alias.
  Reassembling the disassembly must give the word back. PC-relative targets are
  written as offsets, so the text does not depend on where the word sits.

`corpus/seed.encodings` pins the decoded encoding and LLVM's text of every
word, with the AARCHMRS release and both toolchain versions. Any change shows up
as a difference to review.

## The corpus

There are two corpora, both from seed 20261022:

| Corpus | Generated by | Contents |
| --- | --- | --- |
| `seed` | `generate --seed 20261022 --count 256` | every family: arithmetic, logical, moves, shifts, multiplies, branches, loads and stores, NZCV/FPSR/FPCR transfers, and one deliberate fault in one case in eight |
| `scalar` | `generate --seed 20261022 --count 64 --families scalar` | shifted-register and immediate ADD/SUB, ADC/SBC, shifted-register logical, MOVZ/MOVN/MOVK, variable shifts, MADD/MSUB, branches and NZCV transfers; no memory accesses and no faults |

For each corpus, `corpus/NAME.cases` holds the cases, `corpus/NAME.results`
their results on the host above, and `corpus/NAME.encodings` the pinned
encodings.

`make check` (`check.sh`) does three things for each corpus:
- it reruns the corpus on this processor and requires the committed results
  exactly;
- when the Sail emulator is built, it runs the corpus on Sail and requires the
  same results, up to the two hardware masks;
- it repeats the encoding check.

A changed expectation means a changed generator, toolchain, AARCHMRS release
or processor. Regenerate with `make corpus` and review the difference.
