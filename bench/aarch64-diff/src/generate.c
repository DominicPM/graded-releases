/* Generate test cases: random EL0 instruction sequences from a seed.

   Usage: generate --seed N --count N [--steps N] [--families all|scalar] > cases

   The same seed always gives the same cases. Each case starts from a random
   register file and data window, runs a short straight-line sequence with
   forward branches only, and ends in the sentinel BRK; a fault case puts one
   deliberately faulting instruction somewhere in the sequence. Instructions
   are built field by field from their encodings, and a comment before each
   case lists every word with the mnemonic it is meant to be, which the
   encoding check (check_encodings.py) holds against AARCHMRS and LLVM.
   --families scalar draws only from the families of the Graded leg
   (see README.md), without memory accesses or faults.

   Conventions every sequence keeps, so that runs are deterministic and stay
   inside the two mapped pages:
   - x18 is never written (macOS reserves it) and is zero initially;
   - x28 is the window base pointer, DATA_ADDRESS + 0x80, and is never a
     destination except through bounded writeback;
   - SP is DATA_ADDRESS + 0xc0, changed only by bounded writeback of
     multiples of 16;
   - every load and store addresses the window, unless it is the fault;
   - branches go forward, so a run retires fewer instructions than the code
     has words. */

#include "state.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

/* ---- Deterministic randomness (splitmix64) ---- */

static uint64_t random_state;

static uint64_t next_random(void) {
  uint64_t z = (random_state += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

/* A uniform choice in [0, bound). */
static unsigned below(unsigned bound) { return (unsigned)(next_random() % bound); }

/* A uniform choice in [low, high]. */
static int between(int low, int high) { return low + (int)below((unsigned)(high - low + 1)); }

static bool coin(void) { return next_random() & 1; }

static uint64_t interesting_integer(void) {
  switch (below(12)) {
  case 0: return 0;
  case 1: return 1;
  case 2: return ~0ull;
  case 3: return 0x7fffffffffffffffull;
  case 4: return 0x8000000000000000ull;
  case 5: return 0xffffffffull;
  case 6: return 0x80000000ull;
  case 7: return 0x7fffffffull;
  case 8: return below(64);
  case 9: return (uint64_t)-(int64_t)below(64);
  case 10: return next_random() & 0xffffffffull;
  default: return next_random();
  }
}

static uint64_t interesting_double(void) {
  static const uint64_t values[] = {
    0x0000000000000000ull, 0x8000000000000000ull, 0x3ff0000000000000ull,
    0xbff0000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull,
    0x7ff8000000000000ull, 0x7ff4000000000000ull, 0x0000000000000001ull,
    0x000fffffffffffffull, 0x7fefffffffffffffull, 0x4000000000000000ull,
    0x3fe0000000000000ull, 0x43e0000000000000ull, 0xc3e0000000000000ull,
  };
  return coin() ? values[below(sizeof values / sizeof values[0])] : next_random();
}

static uint32_t interesting_single(void) {
  static const uint32_t values[] = {
    0x00000000u, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x7f800000u,
    0xff800000u, 0x7fc00000u, 0x7fa00000u, 0x00000001u, 0x007fffffu,
    0x7f7fffffu, 0x40000000u, 0x3f000000u, 0x4f000000u, 0xcf000000u,
  };
  return coin() ? values[below(sizeof values / sizeof values[0])] : (uint32_t)next_random();
}

/* ---- Emitting code ---- */

#define BASE 28                     /* the window base pointer */
#define RESERVED 18                 /* the macOS platform register */
#define BASE_START 0x80             /* x28 - DATA_ADDRESS initially */
#define SP_START 0xc0               /* SP - DATA_ADDRESS initially */

struct sequence {
  uint32_t words[MAX_CODE_WORDS];
  const char *mnemonics[MAX_CODE_WORDS];
  unsigned length;   /* words emitted so far */
  unsigned limit;    /* index of the sentinel */
  /* The bounds of x28 - DATA_ADDRESS (index 0) and SP - DATA_ADDRESS
     (index 1) over every path through the sequence: branches may skip a
     writeback, so each base can be anywhere between them. */
  int low[2], high[2];
  /* Instructions that continue a group (a MOVZ and the access that uses
     it, say) and so must not be branch targets. */
  bool joined[MAX_CODE_WORDS];
  /* Branches whose targets are chosen once the sequence is complete. */
  unsigned branches[MAX_CODE_WORDS];
  unsigned branch_count;
};

static void emit(struct sequence *s, uint32_t word, const char *mnemonic) {
  if (s->length >= s->limit) {
    fprintf(stderr, "generate: sequence overflow\n");
    exit(2);
  }
  s->words[s->length] = word;
  s->mnemonics[s->length] = mnemonic;
  s->length++;
}

static unsigned room(const struct sequence *s) { return s->limit - s->length; }

/* Mark the instruction just emitted as the continuation of its group. */
static void join(struct sequence *s) { s->joined[s->length - 1] = true; }

/* A general-purpose destination: never x18 or x28; 31 is the zero register
   only where allowed. */
static unsigned destination(bool zero_register_allowed) {
  for (;;) {
    unsigned r = below(32);
    if (r == RESERVED || r == BASE) continue;
    if (r == 31 && !zero_register_allowed) continue;
    return r;
  }
}

static unsigned source(void) { return below(32); }

/* ---- Integer data processing ---- */

static void add_subtract_shifted(struct sequence *s) {
  unsigned sf = coin(), op = coin(), setflags = coin();
  unsigned shift = below(3), amount = below(sf ? 64 : 32);
  static const char *names[2][2] = {{"add", "adds"}, {"sub", "subs"}};
  emit(s, sf << 31 | op << 30 | setflags << 29 | 0x0b000000u | shift << 22 | source() << 16 |
          amount << 10 | source() << 5 | destination(true),
       names[op][setflags]);
}

static void add_subtract_immediate(struct sequence *s) {
  unsigned sf = coin(), op = coin(), setflags = coin();
  /* Without S, Rd = 31 is SP, which only writeback may change. */
  unsigned rd = destination(setflags);
  static const char *names[2][2] = {{"add", "adds"}, {"sub", "subs"}};
  emit(s, sf << 31 | op << 30 | setflags << 29 | 0x11000000u | (unsigned)coin() << 22 |
          below(4096) << 10 | source() << 5 | rd,
       names[op][setflags]);
}

static void add_subtract_extended(struct sequence *s) {
  unsigned sf = coin(), op = coin(), setflags = coin();
  unsigned rd = destination(setflags);
  static const char *names[2][2] = {{"add", "adds"}, {"sub", "subs"}};
  emit(s, sf << 31 | op << 30 | setflags << 29 | 0x0b200000u | source() << 16 |
          below(8) << 13 | below(5) << 10 | source() << 5 | rd,
       names[op][setflags]);
}

static void add_subtract_carry(struct sequence *s) {
  unsigned sf = coin(), op = coin(), setflags = coin();
  static const char *names[2][2] = {{"adc", "adcs"}, {"sbc", "sbcs"}};
  emit(s, sf << 31 | op << 30 | setflags << 29 | 0x1a000000u | source() << 16 | source() << 5 |
          destination(true),
       names[op][setflags]);
}

static void logical_shifted(struct sequence *s) {
  unsigned sf = coin(), opc = below(4), negate = coin();
  static const char *names[4][2] = {
    {"and", "bic"}, {"orr", "orn"}, {"eor", "eon"}, {"ands", "bics"}};
  emit(s, sf << 31 | opc << 29 | 0x0a000000u | below(4) << 22 | negate << 21 | source() << 16 |
          below(sf ? 64 : 32) << 10 | source() << 5 | destination(true),
       names[opc][negate]);
}

/* A valid bitmask immediate (N:immr:imms) for the given register width. */
static uint32_t bitmask_immediate(unsigned width) {
  unsigned log_element = (unsigned)between(1, width == 64 ? 6 : 5);
  unsigned element = 1u << log_element;
  unsigned ones = (unsigned)between(1, (int)element - 1);
  unsigned rotation = below(element);
  unsigned n = element == 64;
  unsigned imms = ((~(element - 1) << 1) & 0x3f) | (ones - 1);
  return n << 12 | rotation << 6 | imms;
}

static void logical_immediate(struct sequence *s) {
  unsigned sf = coin(), opc = below(4);
  /* Without S, Rd = 31 is SP. */
  unsigned rd = destination(opc == 3);
  static const char *names[4] = {"and", "orr", "eor", "ands"};
  emit(s, sf << 31 | opc << 29 | 0x12000000u | bitmask_immediate(sf ? 64 : 32) << 10 |
          source() << 5 | rd,
       names[opc]);
}

static void move_wide(struct sequence *s) {
  unsigned sf = coin();
  static const unsigned opcodes[3] = {0, 2, 3};
  static const char *names[3] = {"movn", "movz", "movk"};
  unsigned which = below(3);
  emit(s, sf << 31 | opcodes[which] << 29 | 0x12800000u | below(sf ? 4 : 2) << 21 |
          (unsigned)(next_random() & 0xffff) << 5 | destination(true),
       names[which]);
}

static void bitfield(struct sequence *s) {
  unsigned sf = coin(), opc = below(3), width = sf ? 64 : 32;
  static const char *names[3] = {"sbfm", "bfm", "ubfm"};
  emit(s, sf << 31 | opc << 29 | 0x13000000u | sf << 22 | below(width) << 16 | below(width) << 10 |
          source() << 5 | destination(true),
       names[opc]);
}

static void extract(struct sequence *s) {
  unsigned sf = coin();
  emit(s, sf << 31 | 0x13800000u | sf << 22 | source() << 16 | below(sf ? 64 : 32) << 10 |
          source() << 5 | destination(true),
       "extr");
}

static void two_source(struct sequence *s) {
  static const unsigned opcodes[6] = {2, 3, 8, 9, 10, 11};
  static const char *names[6] = {"udiv", "sdiv", "lslv", "lsrv", "asrv", "rorv"};
  unsigned which = below(6);
  emit(s, (unsigned)coin() << 31 | 0x1ac00000u | source() << 16 | opcodes[which] << 10 |
          source() << 5 | destination(true),
       names[which]);
}

static void one_source(struct sequence *s) {
  unsigned sf = coin();
  unsigned opcode = below(6);
  if (!sf && opcode == 3) opcode = 2;  /* REV is opcode 2 at 32 bits */
  static const char *names64[6] = {"rbit", "rev16", "rev32", "rev", "clz", "cls"};
  static const char *names32[6] = {"rbit", "rev16", "rev", "rev", "clz", "cls"};
  emit(s, sf << 31 | 0x5ac00000u | opcode << 10 | source() << 5 | destination(true),
       sf ? names64[opcode] : names32[opcode]);
}

static void three_source(struct sequence *s) {
  /* (sf, op31, o0) and whether Ra is used. */
  static const struct { unsigned sf_any, op31, o0, ra; const char *name; } forms[] = {
    {1, 0, 0, 1, "madd"}, {1, 0, 1, 1, "msub"}, {0, 1, 0, 1, "smaddl"},
    {0, 1, 1, 1, "smsubl"}, {0, 2, 0, 0, "smulh"}, {0, 5, 0, 1, "umaddl"},
    {0, 5, 1, 1, "umsubl"}, {0, 6, 0, 0, "umulh"},
  };
  unsigned which = below(sizeof forms / sizeof forms[0]);
  unsigned sf = forms[which].sf_any ? coin() : 1;
  unsigned ra = forms[which].ra ? source() : 31;
  emit(s, sf << 31 | 0x1b000000u | forms[which].op31 << 21 | source() << 16 |
          forms[which].o0 << 15 | ra << 10 | source() << 5 | destination(true),
       forms[which].name);
}

static void conditional_select(struct sequence *s) {
  unsigned op = coin(), op2 = coin();
  static const char *names[2][2] = {{"csel", "csinc"}, {"csinv", "csneg"}};
  emit(s, (unsigned)coin() << 31 | op << 30 | 0x1a800000u | source() << 16 | below(16) << 12 |
          op2 << 10 | source() << 5 | destination(true),
       names[op][op2]);
}

static void conditional_compare(struct sequence *s) {
  unsigned op = coin(), immediate = coin();
  emit(s, (unsigned)coin() << 31 | op << 30 | 0x3a400000u | below(32) << 16 | below(16) << 12 |
          immediate << 11 | source() << 5 | below(16),
       op ? "ccmp" : "ccmn");
}

static void address(struct sequence *s) {
  unsigned page = coin();
  uint32_t offset = (uint32_t)next_random() & 0x1fffff;
  emit(s, page << 31 | (offset & 3) << 29 | 0x10000000u | (offset >> 2) << 5 | destination(true),
       page ? "adrp" : "adr");
}

/* ---- Branches (forward only) ---- */

/* A branch is emitted with a zero offset; resolve_branches gives it a
   forward target once every instruction, and so every group, is known. */
static void branch(struct sequence *s) {
  s->branches[s->branch_count++] = s->length;
  switch (below(5)) {
  case 0:
    emit(s, 0x14000000u, "b");
    break;
  case 1:
    emit(s, 0x94000000u, "bl");
    break;
  case 2:
    emit(s, 0x54000000u | below(15), "b.cond");
    break;
  case 3: {
    unsigned op = coin();
    emit(s, (unsigned)coin() << 31 | 0x34000000u | op << 24 | source(), op ? "cbnz" : "cbz");
    break;
  }
  default: {
    unsigned bit = below(64), op = coin();
    emit(s, (bit >> 5) << 31 | 0x36000000u | op << 24 | (bit & 31) << 19 | source(),
         op ? "tbnz" : "tbz");
    break;
  }
  }
}

/* Give each branch a target after it, up to the sentinel, that does not
   split a group. */
static void resolve_branches(struct sequence *s) {
  for (unsigned b = 0; b < s->branch_count; b++) {
    unsigned at = s->branches[b], targets[MAX_CODE_WORDS], count = 0;
    for (unsigned target = at + 1; target <= s->length; target++)
      if (target == s->length || !s->joined[target]) targets[count++] = target;
    uint32_t offset = targets[below(count)] - at;
    uint32_t *word = &s->words[at];
    if ((*word & 0x7c000000u) == 0x14000000u) *word |= offset;             /* B, BL */
    else if ((*word & 0x7e000000u) == 0x36000000u) *word |= offset << 5;   /* TBZ, TBNZ */
    else *word |= offset << 5;                                             /* B.cond, CBZ, CBNZ */
  }
}

/* ---- Loads and stores within the window ---- */

/* Whether [offset, offset + size) lies in the window. */
static bool in_window(int offset, int size) {
  return offset >= 0 && offset + size <= (int)WINDOW_BYTES;
}

/* The access forms by (size, opc): the transfer size in bytes, whether it
   loads, and its mnemonic. */
struct access { unsigned size, opc, bytes; bool load; const char *name; };

static const struct access accesses[] = {
  {3, 0, 8, false, "str"},   {3, 1, 8, true, "ldr"},    {2, 0, 4, false, "str"},
  {2, 1, 4, true, "ldr"},    {2, 2, 4, true, "ldrsw"},  {1, 0, 2, false, "strh"},
  {1, 1, 2, true, "ldrh"},   {1, 2, 2, true, "ldrsh"},  {1, 3, 2, true, "ldrsh"},
  {0, 0, 1, false, "strb"},  {0, 1, 1, true, "ldrb"},   {0, 2, 1, true, "ldrsb"},
  {0, 3, 1, true, "ldrsb"},
};

static const struct access *random_access(void) {
  return &accesses[below(sizeof accesses / sizeof accesses[0])];
}

/* A transfer register: never x18 or x28 when loading; 31 is the zero
   register. */
static unsigned transfer_register(bool load) { return load ? destination(true) : source(); }

/* The two base registers: x28, and SP (register 31 as a base). */
static const unsigned base_registers[2] = {BASE, 31};

/* Whether an access of size bytes at offset from the base stays in the
   window on every path. */
static bool fits(const struct sequence *s, unsigned base, int offset, int size) {
  return in_window(s->low[base] + offset, size) && in_window(s->high[base] + offset, size);
}

/* Record a writeback of offset to the base. */
static void write_back(struct sequence *s, unsigned base, int offset) {
  if (offset < 0) s->low[base] += offset; else s->high[base] += offset;
}

/* Choose an offset in [low, high] that is a multiple of step and for which
   an access of size bytes fits; return false if there is none. */
static bool choose_offset(const struct sequence *s, unsigned base, int low, int high, int step,
                          int size, int *offset) {
  int candidates[512], count = 0;
  for (int value = low; value <= high && count < 512; value++)
    if (value % step == 0 && fits(s, base, value, size)) candidates[count++] = value;
  if (!count) return false;
  *offset = candidates[below((unsigned)count)];
  return true;
}

static void load_store_unsigned(struct sequence *s) {
  const struct access *a = random_access();
  unsigned base = below(2);
  int offset;
  if (!choose_offset(s, base, 0, 4095 * (int)a->bytes, (int)a->bytes, (int)a->bytes, &offset))
    return;
  emit(s, a->size << 30 | 0x39000000u | a->opc << 22 | (unsigned)(offset / (int)a->bytes) << 10 |
          base_registers[base] << 5 | transfer_register(a->load),
       a->name);
}

/* LDUR/STUR and friends, and the writeback forms, with a 9-bit offset. */
static void load_store_unscaled(struct sequence *s) {
  const struct access *a = random_access();
  unsigned base = below(2), rn = base_registers[base];
  unsigned mode = below(3);   /* 0 unscaled, 1 post-index, 3 pre-index */
  if (mode == 2) mode = 3;
  /* Writeback keeps SP 16-byte aligned, and the base inside the window. */
  int step = mode != 0 && rn == 31 ? 16 : 1, offset;
  if (mode == 1) {
    if (!fits(s, base, 0, (int)a->bytes)) return;
    if (!choose_offset(s, base, -256, 255, step, 16, &offset)) return;
  } else {
    int size = mode == 3 && (int)a->bytes < 16 ? 16 : (int)a->bytes;
    if (!choose_offset(s, base, -256, 255, step, size, &offset)) return;
  }
  unsigned rt = transfer_register(a->load);
  /* Writeback with Rt = Rn is UNPREDICTABLE; x28 and SP are never transfer
     registers of loads, so only stores need care. */
  if (mode != 0 && rt == rn && rn != 31) rt = 0;
  if (mode != 0) write_back(s, base, offset);
  static const char *unscaled[] = {"stur", "ldur", "stur", "ldur", "ldursw", "sturh", "ldurh",
                                   "ldursh", "ldursh", "sturb", "ldurb", "ldursb", "ldursb"};
  emit(s, a->size << 30 | 0x38000000u | a->opc << 22 | ((unsigned)offset & 0x1ff) << 12 |
          mode << 10 | rn << 5 | rt,
       mode == 0 ? unscaled[a - accesses] : a->name);
}

/* A register offset: the index is set by a MOVZ just before. */
static void load_store_register(struct sequence *s) {
  if (room(s) < 2) return;
  const struct access *a = random_access();
  unsigned base = below(2);
  unsigned scaled = coin();
  int scale = scaled ? 1 << a->size : 1, offset;
  if (!choose_offset(s, base, 0, 255, scale, (int)a->bytes, &offset)) return;
  unsigned rm = destination(false);
  emit(s, 1u << 31 | 0x52800000u | (unsigned)(offset / scale) << 5 | rm, "movz");
  unsigned rt = transfer_register(a->load);
  /* option 011 (LSL) or 111 (SXTX): the index is small and positive. */
  unsigned option = coin() ? 3 : 7;
  emit(s, a->size << 30 | 0x38200800u | a->opc << 22 | rm << 16 | option << 13 | scaled << 12 |
          base_registers[base] << 5 | rt,
       a->name);
  join(s);
}

static void load_store_pair(struct sequence *s) {
  /* opc 00 32-bit, 01 LDPSW (load only), 10 64-bit. */
  unsigned opc = below(3), load = coin();
  if (opc == 1) load = 1;
  int bytes = opc == 2 ? 8 : 4, offset;
  unsigned base = below(2);
  if (!choose_offset(s, base, -64 * bytes, 63 * bytes, bytes, 2 * bytes, &offset)) return;
  unsigned rt = transfer_register(load), rt2 = transfer_register(load);
  if (load && rt == rt2) rt2 = rt == 0 ? 1 : 0;  /* LDP with Rt = Rt2 is UNPREDICTABLE */
  static const char *names[3][2] = {{"stp", "ldp"}, {"", "ldpsw"}, {"stp", "ldp"}};
  emit(s, opc << 30 | 0x29000000u | load << 22 | ((unsigned)(offset / bytes) & 0x7f) << 15 |
          rt2 << 10 | base_registers[base] << 5 | rt,
       names[opc][load]);
}

/* ---- System registers EL0 may use ---- */

static void special_register(struct sequence *s) {
  /* MRS/MSR of NZCV and FPSR; FPCR is written only with values whose
     meaning every configuration shares (rounding mode, FZ, DN). */
  unsigned which = below(5);
  switch (which) {
  case 0: emit(s, 0xd53b4200u | destination(true), "mrs"); break;  /* NZCV */
  case 1: emit(s, 0xd51b4200u | source(), "msr"); break;
  case 2: emit(s, 0xd53b4420u | destination(true), "mrs"); break;  /* FPSR */
  case 3: emit(s, 0xd53b4400u | destination(true), "mrs"); break;  /* FPCR */
  default: {
    if (room(s) < 2) return;
    unsigned rt = destination(false);
    /* MOVZ Xt, #(value >> 16), LSL #16; then MSR FPCR, Xt. */
    unsigned value = below(4) << 6 | (unsigned)coin() << 8 | (unsigned)coin() << 9;
    emit(s, 1u << 31 | 0x52800000u | 1u << 21 | value << 5 | rt, "movz");
    emit(s, 0xd51b4400u | rt, "msr");
    join(s);
    break;
  }
  }
}

/* ---- Floating point and Advanced SIMD ---- */

static void float_two_source(struct sequence *s) {
  static const char *names[9] = {"fmul", "fdiv", "fadd", "fsub", "fmax",
                                 "fmin", "fmaxnm", "fminnm", "fnmul"};
  unsigned opcode = below(9);
  emit(s, 0x1e200800u | below(2) << 22 | below(32) << 16 | opcode << 12 | below(32) << 5 | below(32),
       names[opcode]);
}

static void float_one_source(struct sequence *s) {
  static const struct { unsigned opcode; const char *name; } forms[] = {
    {0, "fmov"}, {1, "fabs"}, {2, "fneg"}, {3, "fsqrt"}, {8, "frintn"}, {9, "frintp"},
    {10, "frintm"}, {11, "frintz"}, {12, "frinta"}, {14, "frintx"}, {15, "frinti"},
  };
  unsigned type = below(2);
  if (coin()) {
    /* FCVT between single and double. */
    emit(s, 0x1e224000u | type << 22 | (type ? 0u : 1u) << 15 | below(32) << 5 | below(32), "fcvt");
    return;
  }
  unsigned which = below(sizeof forms / sizeof forms[0]);
  emit(s, 0x1e204000u | type << 22 | forms[which].opcode << 15 | below(32) << 5 | below(32),
       forms[which].name);
}

static void float_compare(struct sequence *s) {
  unsigned with_zero = coin(), signalling = coin();
  emit(s, 0x1e202000u | below(2) << 22 | (with_zero ? 0u : below(32)) << 16 | below(32) << 5 |
          signalling << 4 | with_zero << 3,
       signalling ? "fcmpe" : "fcmp");
}

static void float_select(struct sequence *s) {
  emit(s, 0x1e200c00u | below(2) << 22 | below(32) << 16 | below(16) << 12 | below(32) << 5 |
          below(32),
       "fcsel");
}

static void float_three_source(struct sequence *s) {
  static const char *names[2][2] = {{"fmadd", "fmsub"}, {"fnmadd", "fnmsub"}};
  unsigned o1 = coin(), o0 = coin();
  emit(s, 0x1f000000u | below(2) << 22 | o1 << 21 | below(32) << 16 | o0 << 15 | below(32) << 10 |
          below(32) << 5 | below(32),
       names[o1][o0]);
}

static void float_integer_conversion(struct sequence *s) {
  unsigned sf = coin(), type = below(2);
  switch (below(5)) {
  case 0: /* FCVTZS/FCVTZU to a general register */ {
    unsigned u = coin();
    emit(s, sf << 31 | 0x1e380000u | type << 22 | u << 16 | below(32) << 5 | destination(true),
         u ? "fcvtzu" : "fcvtzs");
    break;
  }
  case 1: /* FCVTNS/NU, PS/PU, MS/MU, AS/AU */ {
    static const struct { unsigned rmode, opcode; const char *name; } forms[] = {
      {0, 0, "fcvtns"}, {0, 1, "fcvtnu"}, {1, 0, "fcvtps"}, {1, 1, "fcvtpu"},
      {2, 0, "fcvtms"}, {2, 1, "fcvtmu"}, {0, 4, "fcvtas"}, {0, 5, "fcvtau"},
    };
    unsigned which = below(8);
    emit(s, sf << 31 | 0x1e200000u | type << 22 | forms[which].rmode << 19 |
            forms[which].opcode << 16 | below(32) << 5 | destination(true),
         forms[which].name);
    break;
  }
  case 2: /* SCVTF/UCVTF from a general register */ {
    unsigned u = coin();
    emit(s, sf << 31 | 0x1e220000u | type << 22 | u << 16 | source() << 5 | below(32),
         u ? "ucvtf" : "scvtf");
    break;
  }
  case 3: /* FMOV to a general register, matching widths */
    emit(s, sf << 31 | 0x1e260000u | sf << 22 | below(32) << 5 | destination(true), "fmov");
    break;
  default: /* FMOV from a general register */
    emit(s, sf << 31 | 0x1e270000u | sf << 22 | source() << 5 | below(32), "fmov");
    break;
  }
}

static void vector_integer(struct sequence *s) {
  unsigned q = coin(), size = below(4);
  if (size == 3) q = 1;  /* .1D is reserved */
  switch (below(4)) {
  case 0: {
    unsigned u = coin();
    emit(s, q << 30 | u << 29 | 0x0e208400u | size << 22 | below(32) << 16 | below(32) << 5 |
            below(32),
         u ? "sub" : "add");
    break;
  }
  case 1: {
    if (size == 3) size = 2;
    emit(s, q << 30 | 0x0e209c00u | size << 22 | below(32) << 16 | below(32) << 5 | below(32), "mul");
    break;
  }
  case 2: {
    static const char *names[2][4] = {{"and", "bic", "orr", "orn"}, {"eor", "bsl", "bit", "bif"}};
    unsigned u = coin(), opc2 = below(4);
    emit(s, (unsigned)coin() << 30 | u << 29 | 0x0e201c00u | opc2 << 22 | below(32) << 16 |
            below(32) << 5 | below(32),
         names[u][opc2]);
    break;
  }
  default: {
    /* CMEQ, CMGT, CMHI, CMGE, CMHS (register) */
    static const struct { unsigned u, opcode; const char *name; } forms[] = {
      {1, 0x11, "cmeq"}, {0, 0x06, "cmgt"}, {1, 0x06, "cmhi"}, {0, 0x07, "cmge"}, {1, 0x07, "cmhs"},
    };
    unsigned which = below(5);
    emit(s, q << 30 | forms[which].u << 29 | 0x0e200400u | size << 22 | below(32) << 16 |
            forms[which].opcode << 11 | below(32) << 5 | below(32),
         forms[which].name);
    break;
  }
  }
}

static void vector_float(struct sequence *s) {
  /* FADD, FSUB, FMUL (vector), single or double precision. */
  unsigned sz = coin(), q = sz ? 1 : coin();
  static const struct { unsigned u, a, opcode; const char *name; } forms[] = {
    {0, 0, 0x1a, "fadd"}, {0, 1, 0x1a, "fsub"}, {1, 0, 0x1b, "fmul"}, {1, 0, 0x1f, "fdiv"},
  };
  unsigned which = below(4);
  emit(s, q << 30 | forms[which].u << 29 | 0x0e200400u | forms[which].a << 23 | sz << 22 |
          below(32) << 16 | forms[which].opcode << 11 | below(32) << 5 | below(32),
       forms[which].name);
}

/* ---- Faults ---- */

/* One instruction, or a short sequence ending in one, that takes a
   synchronous exception other than the sentinel. */
static void fault(struct sequence *s) {
  switch (below(8)) {
  case 0: /* permanently undefined */
    emit(s, (uint32_t)(next_random() & 0xffff), "udf");
    break;
  case 1: /* a breakpoint other than the sentinel */ {
    /* macOS kills a process on BRK #0xb000 to #0xbfff instead of raising
       SIGTRAP, so the hardware cannot report those. */
    unsigned immediate;
    do immediate = below(0x10000);
    while (immediate == SENTINEL_IMMEDIATE || (immediate & 0xf000) == 0xb000);
    emit(s, 0xd4200000u | immediate << 5, "brk");
    break;
  }
  case 2: /* HVC and SMC are undefined at EL0 */
  {
    unsigned smc = coin();
    emit(s, (smc ? 0xd4000003u : 0xd4000002u) | below(0x10000) << 5, smc ? "smc" : "hvc");
    break;
  }
  case 3: /* an EL1 system register */
    emit(s, 0xd5381000u | destination(true), "mrs");  /* MRS Xt, SCTLR_EL1 */
    break;
  case 4: /* a load from an unmapped address */ {
    if (room(s) < 2) { emit(s, 0, "udf"); break; }
    unsigned rt = destination(false);
    emit(s, 1u << 31 | 0x52800000u | 2u << 21 | 0x0080u << 5 | rt, "movz");  /* 0x80_0000_0000 */
    emit(s, 0xf9400000u | rt << 5 | destination(true), "ldr");
    join(s);
    break;
  }
  case 5: /* a store to the code page */ {
    if (room(s) < 2) { emit(s, 0, "udf"); break; }
    unsigned rt = destination(false);
    emit(s, 0x10000000u | rt, "adr");   /* ADR Xt, . */
    emit(s, 0xf9000000u | rt << 5 | source(), "str");
    join(s);
    break;
  }
  case 6: /* an SP-relative access with SP misaligned */ {
    if (room(s) < 2) { emit(s, 0, "udf"); break; }
    /* STR XZR, [SP, #-8]! leaves SP 8-aligned; the access itself is aligned
       to 16 first, so it is the next SP-based access that faults. */
    emit(s, 0xf81f8fffu, "str");
    write_back(s, 1, -8);
    emit(s, 0xf94003e0u | destination(true), "ldr");  /* LDR Xt, [SP] */
    join(s);
    break;
  }
  default: /* a branch to a misaligned address */ {
    if (room(s) < 2) { emit(s, 0, "udf"); break; }
    unsigned rt = destination(false);
    emit(s, 0x10000000u | 2u << 29 | rt, "adr");  /* ADR Xt, . + 2 */
    emit(s, 0xd61f0000u | rt << 5, "br");
    join(s);
    break;
  }
  }
}

/* ---- Cases ---- */

typedef void generator(struct sequence *);

static generator *const ordinary[] = {
  add_subtract_shifted, add_subtract_immediate, add_subtract_extended, add_subtract_carry,
  logical_shifted, logical_immediate, move_wide, bitfield, extract, two_source, one_source,
  three_source, conditional_select, conditional_compare, address, branch,
  load_store_unsigned, load_store_unscaled, load_store_register, load_store_pair,
  special_register, float_two_source, float_one_source, float_compare, float_select,
  float_three_source, float_integer_conversion, vector_integer, vector_float,
};

/* The families of the Graded leg: the data processing that the Graded
   specification executes (Language.AArch64.ProgramLogic.Fetch.Execute), with
   the branches and NZCV transfers it does not yet execute. */

static void variable_shift(struct sequence *s) {
  static const char *names[4] = {"lslv", "lsrv", "asrv", "rorv"};
  unsigned which = below(4);
  emit(s, (unsigned)coin() << 31 | 0x1ac00000u | source() << 16 | (8 + which) << 10 |
          source() << 5 | destination(true),
       names[which]);
}

static void multiply_add(struct sequence *s) {
  unsigned o0 = coin();
  emit(s, (unsigned)coin() << 31 | 0x1b000000u | source() << 16 | o0 << 15 | source() << 10 |
          source() << 5 | destination(true),
       o0 ? "msub" : "madd");
}

static void flag_transfer(struct sequence *s) {
  if (coin()) emit(s, 0xd53b4200u | destination(true), "mrs");  /* MRS Xt, NZCV */
  else emit(s, 0xd51b4200u | source(), "msr");                   /* MSR NZCV, Xt */
}

static generator *const scalar[] = {
  add_subtract_shifted, add_subtract_immediate, add_subtract_carry, logical_shifted, move_wide,
  variable_shift, multiply_add, branch, flag_transfer,
};

static void random_registers(struct registers *r) {
  for (unsigned n = 0; n < 31; n++) r->x[n] = interesting_integer();
  r->x[RESERVED] = 0;
  r->x[BASE] = DATA_ADDRESS + BASE_START;
  r->sp = DATA_ADDRESS + SP_START;
  r->pc = CODE_ADDRESS;
  r->nzcv = below(16);
  r->fpcr = coin() ? 0 : (below(4) << 22 | (unsigned)coin() << 24 | (unsigned)coin() << 25);
  r->fpsr = coin() ? 0 : ((uint32_t)next_random() & 0x0800009fu);
  for (unsigned n = 0; n < 32; n++) {
    switch (below(3)) {
    case 0:
      r->v_low[n] = next_random();
      r->v_high[n] = next_random();
      break;
    case 1:
      r->v_low[n] = interesting_double();
      r->v_high[n] = interesting_double();
      break;
    default:
      r->v_low[n] = (uint64_t)interesting_single() << 32 | interesting_single();
      r->v_high[n] = (uint64_t)interesting_single() << 32 | interesting_single();
      break;
    }
  }
}

/* Generate one case: from every family with occasional faults, or, when
   scalar_only, from the scalar families alone and without faults. */
static void generate_case(unsigned index, bool scalar_only, struct test_case *test,
                          struct sequence *s) {
  memset(test, 0, sizeof *test);
  memset(s, 0, sizeof *s);
  bool faulting = !scalar_only && below(8) == 0;
  snprintf(test->name, sizeof test->name, "%s-%04u",
           scalar_only ? "scalar" : faulting ? "fault" : "run", index);
  random_registers(&test->registers);
  for (unsigned i = 0; i < WINDOW_BYTES; i++) test->window[i] = (uint8_t)next_random();

  s->limit = (unsigned)between(1, 16);
  s->low[0] = s->high[0] = BASE_START;
  s->low[1] = s->high[1] = SP_START;
  unsigned fault_at = faulting ? below(s->limit) : s->limit;
  while (s->length < s->limit) {
    if (s->length == fault_at) {
      fault(s);
      fault_at = s->limit;  /* only one */
      continue;
    }
    if (scalar_only) scalar[below(sizeof scalar / sizeof scalar[0])](s);
    else ordinary[below(sizeof ordinary / sizeof ordinary[0])](s);
  }
  resolve_branches(s);
  memcpy(test->code, s->words, s->length * sizeof s->words[0]);
  test->code[s->length] = SENTINEL_WORD;
  test->code_words = s->length + 1;
}

static void write_mnemonics(FILE *out, const struct test_case *test, const struct sequence *s) {
  fprintf(out, "# encodings");
  for (unsigned i = 0; i < s->length; i++) fprintf(out, " %08x:%s", test->code[i], s->mnemonics[i]);
  fprintf(out, " %08x:brk\n", SENTINEL_WORD);
}

int main(int argc, char **argv) {
  unsigned long long seed = 0, count = 0, steps = 4096;
  const char *families = "all";
  for (int i = 1; i + 1 < argc; i += 2) {
    if (!strcmp(argv[i], "--seed")) seed = strtoull(argv[i + 1], NULL, 10);
    else if (!strcmp(argv[i], "--count")) count = strtoull(argv[i + 1], NULL, 10);
    else if (!strcmp(argv[i], "--steps")) steps = strtoull(argv[i + 1], NULL, 10);
    else if (!strcmp(argv[i], "--families")) families = argv[i + 1];
    else count = 0;
  }
  bool scalar_only = !strcmp(families, "scalar");
  if (!count || steps < MAX_CODE_WORDS || (!scalar_only && strcmp(families, "all"))) {
    fprintf(stderr, "usage: generate --seed N --count N [--steps N >= %u] [--families all|scalar]\n",
            MAX_CODE_WORDS);
    return 2;
  }
  random_state = seed;
  write_header(stdout, steps);
  printf("# generated by: generate --seed %llu --count %llu --steps %llu%s\n", seed, count, steps,
         scalar_only ? " --families scalar" : "");
  struct test_case test;
  struct sequence s;
  for (unsigned i = 0; i < count; i++) {
    generate_case(i, scalar_only, &test, &s);
    write_mnemonics(stdout, &test, &s);
    write_case(stdout, &test);
  }
  return 0;
}
