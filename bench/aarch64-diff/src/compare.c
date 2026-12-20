/* Compare two result streams case by case.

   Usage: compare [--hardware] LEFT RIGHT

   Every difference is printed, naming the case and the field, and the exit
   status is 1 if there is any. A difference is a defect in one of the layers
   that produced the two streams; nothing is ignored except what --hardware
   says, when one side ran on this machine's processor:
   - macOS reports only ESR[31:0], so ESR[63:32] (ISS2) is not compared;
   - the level of a translation fault depends on the page-table geometry of
     the environment (macOS uses a 16 KiB granule, the Sail run 4 KiB), so
     the level bits of a translation-fault status code are not compared. */

#include "state.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static bool hardware;
static unsigned differences;

static void differ(const char *name, const char *field, const char *left, const char *right) {
  printf("%s: %s differs: %s | %s\n", name, field, left, right);
  differences++;
}

static void compare_value(const char *name, const char *field, uint64_t left, uint64_t right) {
  if (left == right) return;
  char a[32], b[32];
  snprintf(a, sizeof a, "%016" PRIx64, left);
  snprintf(b, sizeof b, "%016" PRIx64, right);
  differ(name, field, a, b);
}

/* The syndrome as compared: masked as --hardware says. */
static uint64_t comparable_syndrome(uint64_t esr) {
  if (!hardware) return esr;
  esr &= 0xffffffffull;
  unsigned class = (unsigned)(esr >> 26) & 0x3f;
  bool abort = class == 0x20 || class == 0x21 || class == 0x24 || class == 0x25;
  if (abort && (esr & 0x3c) == 0x04) esr &= ~0x3ull;  /* translation fault, level 0 to 3 */
  return esr;
}

static void compare_results(const struct test_result *left, const struct test_result *right) {
  const char *name = left->name;
  if (left->outcome != right->outcome || strcmp(left->reason, right->reason)) {
    static const char *outcomes[] = {"exception", "timeout", "unsupported"};
    char a[300], b[300];
    snprintf(a, sizeof a, "%s %s", outcomes[left->outcome], left->reason);
    snprintf(b, sizeof b, "%s %s", outcomes[right->outcome], right->reason);
    differ(name, "outcome", a, b);
    return;
  }
  if (left->outcome != OUTCOME_EXCEPTION) return;
  compare_value(name, "esr", comparable_syndrome(left->esr), comparable_syndrome(right->esr));
  compare_value(name, "far", left->far, right->far);
  const struct registers *l = &left->registers, *r = &right->registers;
  char field[16];
  for (unsigned n = 0; n < 31; n++) {
    snprintf(field, sizeof field, "x%u", n);
    compare_value(name, field, l->x[n], r->x[n]);
  }
  compare_value(name, "sp", l->sp, r->sp);
  compare_value(name, "pc", l->pc, r->pc);
  compare_value(name, "nzcv", l->nzcv, r->nzcv);
  compare_value(name, "fpcr", l->fpcr, r->fpcr);
  compare_value(name, "fpsr", l->fpsr, r->fpsr);
  for (unsigned n = 0; n < 32; n++) {
    snprintf(field, sizeof field, "v%u.high", n);
    compare_value(name, field, l->v_high[n], r->v_high[n]);
    snprintf(field, sizeof field, "v%u.low", n);
    compare_value(name, field, l->v_low[n], r->v_low[n]);
  }
  for (unsigned i = 0; i < WINDOW_BYTES; i++) {
    if (left->window[i] != right->window[i]) {
      snprintf(field, sizeof field, "window[%u]", i);
      compare_value(name, field, left->window[i], right->window[i]);
    }
  }
  compare_value(name, "page_hash", left->page_hash, right->page_hash);
}

static FILE *open_stream(const char *path, uint64_t *steps) {
  FILE *stream = fopen(path, "r");
  if (!stream) {
    perror(path);
    exit(2);
  }
  *steps = read_header(stream);
  return stream;
}

int main(int argc, char **argv) {
  int first = 1;
  if (argc > 1 && !strcmp(argv[1], "--hardware")) {
    hardware = true;
    first = 2;
  }
  if (argc != first + 2) {
    fprintf(stderr, "usage: compare [--hardware] LEFT RIGHT\n");
    return 2;
  }
  uint64_t left_steps, right_steps;
  FILE *left_stream = open_stream(argv[first], &left_steps);
  FILE *right_stream = open_stream(argv[first + 1], &right_steps);
  if (left_steps != right_steps) {
    printf("the step bounds differ: %" PRIu64 " | %" PRIu64 "\n", left_steps, right_steps);
    return 1;
  }
  static struct test_result left, right;
  unsigned cases = 0, differing = 0;
  for (;;) {
    bool more_left = read_result(left_stream, &left);
    bool more_right = read_result(right_stream, &right);
    if (!more_left || !more_right) {
      if (more_left || more_right) {
        printf("the streams have different numbers of results\n");
        differences++;
      }
      break;
    }
    if (strcmp(left.name, right.name)) {
      printf("result %u is %s on the left and %s on the right\n", cases, left.name, right.name);
      return 1;
    }
    unsigned before = differences;
    compare_results(&left, &right);
    cases++;
    if (differences != before) differing++;
  }
  printf("compare: %u cases, %u differ\n", cases, differing);
  return differences ? 1 : 0;
}
