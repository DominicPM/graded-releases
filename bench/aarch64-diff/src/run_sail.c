/* Run test cases at EL0 on the Sail Arm-A model.

   Usage: run_sail [-C name=value]... < cases > results

   Linked with the C emulator generated from the pinned model and the entry
   point sail/difftest.sail, which calls back into this file: difftest_setup
   loads a case into the emulator's memory, difftest_get supplies the
   system-register configuration and the initial registers, difftest_put
   receives the final state, and difftest_finish ends the run.

   The model is initialised once; each case runs in a forked child, so cases
   cannot influence each other. -C passes a configuration option to the
   model (its __SetConfig, as the stock emulator's -C does) before any case
   runs; the S4 host profile is given this way. */

#define _DARWIN_C_SOURCE

#include "state.h"

#include <gmp.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* ---- The generated model ---- */

typedef int unit;
#define UNIT 0
void model_init(void);
unit zmain(unit);
unit z__SetConfig(const char *, const mpz_t);
extern bool have_exception;

/* The emulator's byte-addressed memory, from the Sail runtime. */
void write_mem(uint64_t address, uint64_t byte);
uint64_t read_mem(uint64_t address);

/* ---- The EL0 configuration ----

   The system-register values the Sail run starts EL0 with. README.md lists
   them with their meaning; they are shared with the S4 host profile, so the
   hardware, Sail and Graded runs all use one configuration. */

/* Stage 1 tables for the EL1&0 regime: 4 KiB granule, 48-bit VA, one table
   per level, identity-mapping the code page (read and execute at EL0, read
   only) and the data page (read and write at EL0, never executable). */
#define TABLE_BASE 0x10000000ull
#define LEVEL0 (TABLE_BASE + 0x0000)
#define LEVEL1 (TABLE_BASE + 0x1000)
#define LEVEL2 (TABLE_BASE + 0x2000)
#define LEVEL3 (TABLE_BASE + 0x3000)

#define DESCRIPTOR_TABLE 0x3ull
#define DESCRIPTOR_PAGE 0x3ull
#define ATTRIBUTE_INDEX_0 (0ull << 2)
#define ACCESS_EL0_READ_WRITE (1ull << 6)
#define ACCESS_EL0_READ_ONLY (3ull << 6)
#define INNER_SHAREABLE (3ull << 8)
#define ACCESS_FLAG (1ull << 10)
#define PRIVILEGED_EXECUTE_NEVER (1ull << 53)
#define UNPRIVILEGED_EXECUTE_NEVER (1ull << 54)

struct setting { const char *name; uint64_t value; };

static const struct setting configuration[] = {
  /* EL3: lower levels Non-secure and AArch64; bits 5:4 are RES1. */
  {"SCR_EL3", 1ull << 0 | 3ull << 4 | 1ull << 10},
  /* EL2: EL1 is AArch64; no virtualisation, no traps. */
  {"HCR_EL2", 1ull << 31},
  /* No FP/SIMD traps to EL3 or EL2; SVE and SME stay trapped (RES1 bits
     and TZ, TSM set in CPTR_EL2). */
  {"CPTR_EL3", 0},
  {"CPTR_EL2", 0x33ff},
  /* EL0 and EL1 may use FP/SIMD (FPEN = 11); SVE and SME are disabled. */
  {"CPACR_EL1", 3ull << 20},
  {"MDSCR_EL1", 0},
  /* Attribute 0: Normal memory, inner and outer write-back. */
  {"MAIR_EL1", 0xff},
  /* T0SZ = 16, walks inner/outer write-back, inner shareable, 4 KiB granule;
     TTBR1 walks disabled; 48-bit IPS; no top-byte ignore. */
  {"TCR_EL1", 16ull | 1ull << 8 | 1ull << 10 | 3ull << 12 | 16ull << 16 | 1ull << 23 |
                  2ull << 30 | 5ull << 32},
  {"TTBR0_EL1", LEVEL0},
  /* M, C, SA, SA0, EOS, I, DZE, UCT, nTWI, nTWE, TSCXT, EIS, SPAN, UCI,
     nTLSMD, LSMAOE; alignment checking (A) off; pointer authentication,
     BTI and MTE checks off. */
  {"SCTLR_EL1", 1ull << 0 | 1ull << 2 | 1ull << 3 | 1ull << 4 | 1ull << 11 | 1ull << 12 |
                    1ull << 14 | 1ull << 15 | 1ull << 16 | 1ull << 18 | 1ull << 20 |
                    1ull << 22 | 1ull << 23 | 1ull << 26 | 1ull << 28 | 1ull << 29},
  {"VBAR_EL1", 0},
};

/* ---- One run ---- */

static struct test_case current_case;
static struct test_result current_result;
static uint64_t step_bound, steps_taken, exception_level, saved_program_status;
static uint64_t syndromes[4], fault_address, link_address;
static bool finished;

static void write_word(uint64_t address, uint64_t value, unsigned bytes) {
  for (unsigned i = 0; i < bytes; i++) write_mem(address + i, (value >> (8 * i)) & 0xff);
}

unit difftest_setup(unit u) {
  (void)u;
  for (unsigned i = 0; i < current_case.code_words; i++)
    write_word(CODE_ADDRESS + 4 * i, current_case.code[i], 4);
  for (unsigned i = 0; i < WINDOW_BYTES; i++)
    write_mem(DATA_ADDRESS + i, current_case.window[i]);
  /* Both pages share every table above level 3. */
  uint64_t index0 = (CODE_ADDRESS >> 39) & 511, index1 = (CODE_ADDRESS >> 30) & 511,
           index2 = (CODE_ADDRESS >> 21) & 511;
  if (index0 != ((DATA_ADDRESS >> 39) & 511) || index1 != ((DATA_ADDRESS >> 30) & 511) ||
      index2 != ((DATA_ADDRESS >> 21) & 511)) {
    fprintf(stderr, "run_sail: the code and data pages need separate tables\n");
    exit(2);
  }
  write_word(LEVEL0 + 8 * index0, LEVEL1 | DESCRIPTOR_TABLE, 8);
  write_word(LEVEL1 + 8 * index1, LEVEL2 | DESCRIPTOR_TABLE, 8);
  write_word(LEVEL2 + 8 * index2, LEVEL3 | DESCRIPTOR_TABLE, 8);
  for (uint64_t offset = 0; offset < PAGE_SIZE_BYTES; offset += 0x1000) {
    uint64_t code = CODE_ADDRESS + offset, data = DATA_ADDRESS + offset;
    write_word(LEVEL3 + 8 * ((code >> 12) & 511),
               code | DESCRIPTOR_PAGE | ATTRIBUTE_INDEX_0 | ACCESS_EL0_READ_ONLY | INNER_SHAREABLE |
                   ACCESS_FLAG | PRIVILEGED_EXECUTE_NEVER,
               8);
    write_word(LEVEL3 + 8 * ((data >> 12) & 511),
               data | DESCRIPTOR_PAGE | ATTRIBUTE_INDEX_0 | ACCESS_EL0_READ_WRITE | INNER_SHAREABLE |
                   ACCESS_FLAG | PRIVILEGED_EXECUTE_NEVER | UNPRIVILEGED_EXECUTE_NEVER,
               8);
  }
  return UNIT;
}

static void unknown_name(const char *name) {
  fprintf(stderr, "run_sail: the entry point asked for unknown value \"%s\"\n", name);
  exit(2);
}

uint64_t difftest_get(const char *name, uint64_t index) {
  const struct registers *r = &current_case.registers;
  for (size_t i = 0; i < sizeof configuration / sizeof configuration[0]; i++)
    if (!strcmp(name, configuration[i].name)) return configuration[i].value;
  if (!strcmp(name, "x")) return r->x[index];
  if (!strcmp(name, "sp")) return r->sp;
  if (!strcmp(name, "vhigh")) return r->v_high[index];
  if (!strcmp(name, "vlow")) return r->v_low[index];
  if (!strcmp(name, "fpcr")) return r->fpcr;
  if (!strcmp(name, "fpsr")) return r->fpsr;
  if (!strcmp(name, "pc")) return r->pc;
  /* EL0t with the case's flags; DAIF clear, as at EL0 under macOS. */
  if (!strcmp(name, "spsr")) return (uint64_t)r->nzcv << 28;
  if (!strcmp(name, "steps")) return step_bound;
  unknown_name(name);
  return 0;
}

unit difftest_put(const char *name, uint64_t index, uint64_t value) {
  struct registers *r = &current_result.registers;
  if (!strcmp(name, "x")) r->x[index] = value;
  else if (!strcmp(name, "sp")) r->sp = value;
  else if (!strcmp(name, "vhigh")) r->v_high[index] = value;
  else if (!strcmp(name, "vlow")) r->v_low[index] = value;
  else if (!strcmp(name, "fpcr")) r->fpcr = (uint32_t)value;
  else if (!strcmp(name, "fpsr")) r->fpsr = (uint32_t)value;
  else if (!strcmp(name, "el")) exception_level = value;
  else if (!strcmp(name, "pc")) {}  /* the model's PC is the vector; ELR_EL1 is the result */
  else if (!strcmp(name, "steps")) steps_taken = value;
  else if (!strcmp(name, "ESR_EL1")) syndromes[1] = value;
  else if (!strcmp(name, "ESR_EL2")) syndromes[2] = value;
  else if (!strcmp(name, "ESR_EL3")) syndromes[3] = value;
  else if (!strcmp(name, "FAR_EL1")) fault_address = value;
  else if (!strcmp(name, "ELR_EL1")) link_address = value;
  else if (!strcmp(name, "SPSR_EL1")) saved_program_status = value;
  else unknown_name(name);
  return UNIT;
}

unit difftest_finish(unit u) {
  (void)u;
  finished = true;
  return UNIT;
}

/* Turn what the entry point reported into a result. */
static void conclude(void) {
  struct test_result *result = &current_result;
  if (!finished || exception_level > 3) {
    result->outcome = OUTCOME_UNSUPPORTED;
    snprintf(result->reason, sizeof result->reason, "sail: the run did not report its final state");
  } else if (exception_level == 0) {
    result->outcome = steps_taken >= step_bound ? OUTCOME_TIMEOUT : OUTCOME_UNSUPPORTED;
    if (result->outcome == OUTCOME_UNSUPPORTED)
      snprintf(result->reason, sizeof result->reason, "sail: stopped at EL0 after %llu steps",
               (unsigned long long)steps_taken);
  } else if (exception_level != 1) {
    result->outcome = OUTCOME_UNSUPPORTED;
    snprintf(result->reason, sizeof result->reason,
             "sail: the exception was taken to EL%llu, ESR %016llx",
             (unsigned long long)exception_level,
             (unsigned long long)syndromes[exception_level]);
  } else {
    result->outcome = OUTCOME_EXCEPTION;
    result->esr = syndromes[1];
    result->far = far_valid(syndromes[1]) ? fault_address : 0;
    result->registers.pc = link_address;
    result->registers.nzcv = (uint32_t)(saved_program_status >> 28) & 0xf;
    uint8_t page[PAGE_SIZE_BYTES];
    for (unsigned i = 0; i < PAGE_SIZE_BYTES; i++) page[i] = (uint8_t)read_mem(DATA_ADDRESS + i);
    record_page(result, page);
  }
}

/* Run the current case in a child; its result comes back through a file,
   and anything the model prints goes to standard error. */
static void run(FILE *exchange) {
  memset(&current_result, 0, sizeof current_result);
  strcpy(current_result.name, current_case.name);
  fflush(stdout);
  pid_t child = fork();
  if (child < 0) {
    perror("fork");
    exit(2);
  }
  if (child == 0) {
    dup2(STDERR_FILENO, STDOUT_FILENO);
    zmain(UNIT);
    if (have_exception) {
      current_result.outcome = OUTCOME_UNSUPPORTED;
      snprintf(current_result.reason, sizeof current_result.reason,
               "sail: uncaught Sail exception");
    } else {
      conclude();
    }
    write_result(exchange, &current_result);
    fflush(exchange);
    _exit(0);
  }
  int status;
  if (waitpid(child, &status, 0) < 0) {
    perror("waitpid");
    exit(2);
  }
  rewind(exchange);
  struct test_result result;
  if (WIFEXITED(status) && WEXITSTATUS(status) == 0 && read_result(exchange, &result)) {
    write_result(stdout, &result);
  } else {
    memset(&result, 0, sizeof result);
    strcpy(result.name, current_case.name);
    result.outcome = OUTCOME_UNSUPPORTED;
    if (WIFSIGNALED(status))
      snprintf(result.reason, sizeof result.reason, "sail: the model died of signal %d",
               WTERMSIG(status));
    else
      snprintf(result.reason, sizeof result.reason,
               "sail: the model exited with status %d (an assertion or a Sail runtime failure)",
               WEXITSTATUS(status));
    write_result(stdout, &result);
  }
  fflush(stdout);
  if (ftruncate(fileno(exchange), 0)) {
    perror("ftruncate");
    exit(2);
  }
  rewind(exchange);
}

int main(int argc, char **argv) {
  model_init();
  for (int i = 1; i < argc; i++) {
    char name[100];
    unsigned long long value;
    if (strcmp(argv[i], "-C") || i + 1 == argc ||
        sscanf(argv[i + 1], "%99[A-Za-z0-9_.-]=%lli", name, (long long *)&value) != 2) {
      fprintf(stderr, "usage: run_sail [-C name=value]... < cases > results\n");
      return 2;
    }
    mpz_t number;
    mpz_init_set_ui(number, value);
    z__SetConfig(name, number);
    mpz_clear(number);
    i++;
  }
  step_bound = read_header(stdin);
  write_header(stdout, step_bound);
  FILE *exchange = tmpfile();
  if (!exchange) {
    perror("tmpfile");
    return 2;
  }
  while (read_case(stdin, &current_case)) run(exchange);
  return 0;
}
