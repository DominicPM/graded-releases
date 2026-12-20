/* Test cases and results for EL0 differential testing.

   A case is an initial EL0 state: a code page, a data page and the register
   file. A result is the state when the case stops, which is always at a
   synchronous exception: the sentinel BRK that ends the code, or a fault on
   the way. Both are read and written in the line-oriented text format
   described in README.md, which every runner (hardware, the Sail emulator
   and the Graded model) shares. */

#ifndef AARCH64_DIFF_STATE_H
#define AARCH64_DIFF_STATE_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* The fixed layout every case runs in. */
#define CODE_ADDRESS 0x400000000000ull
#define DATA_ADDRESS 0x400000010000ull
#define PAGE_SIZE_BYTES 0x4000u   /* both regions are one 16 KiB page */
#define WINDOW_BYTES 256u         /* the recorded part of the data page */
#define MAX_CODE_WORDS 64u

/* BRK #0xd1ff ends every case. */
#define SENTINEL_IMMEDIATE 0xd1ffu
#define SENTINEL_WORD (0xd4200000u | (SENTINEL_IMMEDIATE << 5))

/* The register file, as both a case and a result record it. */
struct registers {
  uint64_t x[31];
  uint64_t sp;
  uint64_t pc;
  uint32_t nzcv;          /* N, Z, C, V as bits 3 to 0 */
  uint32_t fpcr;
  uint32_t fpsr;
  uint64_t v_low[32];
  uint64_t v_high[32];
};

struct test_case {
  char name[64];
  uint32_t code[MAX_CODE_WORDS]; /* at CODE_ADDRESS, the sentinel last */
  unsigned code_words;
  uint8_t window[WINDOW_BYTES];  /* at DATA_ADDRESS; the rest of the page is zero */
  struct registers registers;    /* pc is CODE_ADDRESS */
};

enum outcome { OUTCOME_EXCEPTION, OUTCOME_TIMEOUT, OUTCOME_UNSUPPORTED };

struct test_result {
  char name[64];
  enum outcome outcome;
  char reason[256];              /* for unsupported: "<layer>: <why>" */
  uint64_t esr;                  /* the syndrome, ESR_EL1 */
  uint64_t far;                  /* zero unless the syndrome makes FAR valid */
  struct registers registers;    /* pc is the preferred return address, ELR_EL1 */
  uint8_t window[WINDOW_BYTES];
  uint64_t page_hash;            /* FNV-1a of the whole data page */
};

/* Every stream of cases or results starts with the format header: the
   format version, the layout it fixes, and the step bound, the number of
   instructions retired after the ERET into EL0 at which a run that has not
   taken an exception stops with outcome timeout. Readers refuse any other
   version or layout; read_header returns the step bound. */
#define FORMAT_VERSION 1
uint64_t read_header(FILE *in);
void write_header(FILE *out, uint64_t steps);

/* Read the next case or result from a stream. Return false at end of input;
   exit with a message on malformed input. */
bool read_case(FILE *in, struct test_case *test);
bool read_result(FILE *in, struct test_result *result);

void write_case(FILE *out, const struct test_case *test);
void write_result(FILE *out, const struct test_result *result);

/* The FNV-1a hash of a byte string. */
uint64_t fnv1a(const uint8_t *bytes, size_t length);

/* Whether FAR_EL1 is valid for an exception with this syndrome. */
bool far_valid(uint64_t esr);

/* Fill a result's name, window and page hash from a data page. */
void record_page(struct test_result *result, const uint8_t *page);

#endif
