/* Reading and writing cases and results in the shared text format. */

#include "state.h"

#include <inttypes.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

static unsigned line_number;

static void fail(const char *format, ...) {
  va_list arguments;
  va_start(arguments, format);
  fprintf(stderr, "state: line %u: ", line_number);
  vfprintf(stderr, format, arguments);
  fputc('\n', stderr);
  va_end(arguments);
  exit(2);
}

/* Read one line into buffer, without its newline; skip blank lines and
   comments that start with #. Return false at end of input. */
static bool next_line(FILE *in, char *buffer, size_t size) {
  while (fgets(buffer, (int)size, in)) {
    line_number++;
    size_t length = strlen(buffer);
    if (length > 0 && buffer[length - 1] != '\n' && !feof(in))
      fail("line too long");
    while (length > 0 && (buffer[length - 1] == '\n' || buffer[length - 1] == '\r'))
      buffer[--length] = '\0';
    if (length == 0 || buffer[0] == '#') continue;
    return true;
  }
  return false;
}

static int hex_digit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  return -1;
}

/* Parse exactly `digits` lowercase hex digits. */
static uint64_t parse_hex(const char *text, unsigned digits) {
  if (strlen(text) != digits) fail("expected %u hex digits, got \"%s\"", digits, text);
  uint64_t value = 0;
  for (unsigned i = 0; i < digits; i++) {
    int d = hex_digit(text[i]);
    if (d < 0) fail("bad hex digit in \"%s\"", text);
    value = (value << 4) | (uint64_t)d;
  }
  return value;
}

static void parse_bytes(const char *text, uint8_t *bytes, size_t length) {
  if (strlen(text) != 2 * length) fail("expected %zu bytes", length);
  for (size_t i = 0; i < length; i++) {
    int high = hex_digit(text[2 * i]), low = hex_digit(text[2 * i + 1]);
    if (high < 0 || low < 0) fail("bad hex digit in byte string");
    bytes[i] = (uint8_t)(high << 4 | low);
  }
}

/* Split "key value" at the first space. */
static char *split(char *line) {
  char *space = strchr(line, ' ');
  if (!space) fail("expected \"key value\", got \"%s\"", line);
  *space = '\0';
  return space + 1;
}

/* Parse one register line into registers; return false if key is not a
   register. Each register must appear once; seen tracks them. */
static bool parse_register(const char *key, const char *value,
                           struct registers *registers, uint8_t *seen) {
  unsigned n;
  char end;
  if (sscanf(key, "x%u%c", &n, &end) == 1 && n < 31) {
    registers->x[n] = parse_hex(value, 16);
    seen[n]++;
  } else if (sscanf(key, "v%u%c", &n, &end) == 1 && n < 32) {
    if (strlen(value) != 32) fail("expected 32 hex digits for %s", key);
    char half[17];
    memcpy(half, value, 16);
    half[16] = '\0';
    registers->v_high[n] = parse_hex(half, 16);
    registers->v_low[n] = parse_hex(value + 16, 16);
    seen[31 + n]++;
  } else if (!strcmp(key, "sp")) {
    registers->sp = parse_hex(value, 16);
    seen[63]++;
  } else if (!strcmp(key, "pc")) {
    registers->pc = parse_hex(value, 16);
    seen[64]++;
  } else if (!strcmp(key, "nzcv")) {
    registers->nzcv = (uint32_t)parse_hex(value, 1);
    seen[65]++;
  } else if (!strcmp(key, "fpcr")) {
    registers->fpcr = (uint32_t)parse_hex(value, 8);
    seen[66]++;
  } else if (!strcmp(key, "fpsr")) {
    registers->fpsr = (uint32_t)parse_hex(value, 8);
    seen[67]++;
  } else {
    return false;
  }
  return true;
}

#define REGISTER_KEYS 68

static void check_seen(const uint8_t *seen, const char *name) {
  for (unsigned i = 0; i < REGISTER_KEYS; i++)
    if (seen[i] != 1) fail("%s: register %u given %u times", name, i, seen[i]);
}

bool read_case(FILE *in, struct test_case *test) {
  char line[4096];
  if (!next_line(in, line, sizeof line)) return false;
  memset(test, 0, sizeof *test);
  char *value = split(line);
  if (strcmp(line, "case")) fail("expected \"case\"");
  if (strlen(value) >= sizeof test->name) fail("case name too long");
  strcpy(test->name, value);
  uint8_t seen[REGISTER_KEYS] = {0};
  bool code = false, window = false;
  for (;;) {
    if (!next_line(in, line, sizeof line)) fail("%s: missing \"end\"", test->name);
    if (!strcmp(line, "end")) break;
    value = split(line);
    if (parse_register(line, value, &test->registers, seen)) continue;
    if (!strcmp(line, "code")) {
      for (char *word = strtok(value, " "); word; word = strtok(NULL, " ")) {
        if (test->code_words == MAX_CODE_WORDS) fail("too many code words");
        test->code[test->code_words++] = (uint32_t)parse_hex(word, 8);
      }
      code = true;
    } else if (!strcmp(line, "window")) {
      parse_bytes(value, test->window, WINDOW_BYTES);
      window = true;
    } else {
      fail("unknown key \"%s\"", line);
    }
  }
  if (!code || !window) fail("%s: missing code or window", test->name);
  check_seen(seen, test->name);
  return true;
}

static const char *layout_line(void) {
  static char line[128];
  snprintf(line, sizeof line, "layout code %016llx data %016llx page %x window %x",
           (unsigned long long)CODE_ADDRESS, (unsigned long long)DATA_ADDRESS,
           PAGE_SIZE_BYTES, WINDOW_BYTES);
  return line;
}

uint64_t read_header(FILE *in) {
  char line[256], expected[32];
  snprintf(expected, sizeof expected, "format %d", FORMAT_VERSION);
  if (!next_line(in, line, sizeof line) || strcmp(line, expected))
    fail("expected \"%s\"", expected);
  if (!next_line(in, line, sizeof line) || strcmp(line, layout_line()))
    fail("expected \"%s\"", layout_line());
  unsigned long long steps = 0;
  char end;
  if (!next_line(in, line, sizeof line) || sscanf(line, "steps %llu%c", &steps, &end) != 1
      || steps == 0)
    fail("expected \"steps <positive decimal>\"");
  return steps;
}

void write_header(FILE *out, uint64_t steps) {
  fprintf(out, "format %d\n%s\nsteps %llu\n", FORMAT_VERSION, layout_line(),
          (unsigned long long)steps);
}

static const char *outcome_names[] = {"exception", "timeout", "unsupported"};

bool read_result(FILE *in, struct test_result *result) {
  char line[4096];
  if (!next_line(in, line, sizeof line)) return false;
  memset(result, 0, sizeof *result);
  char *value = split(line);
  if (strcmp(line, "result")) fail("expected \"result\"");
  if (strlen(value) >= sizeof result->name) fail("result name too long");
  strcpy(result->name, value);
  uint8_t seen[REGISTER_KEYS] = {0};
  for (;;) {
    if (!next_line(in, line, sizeof line)) fail("%s: missing \"end\"", result->name);
    if (!strcmp(line, "end")) break;
    value = split(line);
    if (parse_register(line, value, &result->registers, seen)) continue;
    if (!strcmp(line, "outcome")) {
      const char *reason = "";
      if (!strncmp(value, "unsupported ", 12)) {
        reason = value + 12;
        value[11] = '\0';
      }
      unsigned i;
      for (i = 0; i < 3 && strcmp(value, outcome_names[i]); i++) {}
      if (i == 3) fail("unknown outcome \"%s\"", value);
      result->outcome = (enum outcome)i;
      if ((i == OUTCOME_UNSUPPORTED) != (*reason != '\0'))
        fail("an unsupported outcome, and only that, gives \"<layer>: <reason>\"");
      if (strlen(reason) >= sizeof result->reason) fail("reason too long");
      strcpy(result->reason, reason);
    } else if (!strcmp(line, "esr")) {
      result->esr = parse_hex(value, 16);
    } else if (!strcmp(line, "far")) {
      result->far = parse_hex(value, 16);
    } else if (!strcmp(line, "window")) {
      parse_bytes(value, result->window, WINDOW_BYTES);
    } else if (!strcmp(line, "page_hash")) {
      result->page_hash = parse_hex(value, 16);
    } else {
      fail("unknown key \"%s\"", line);
    }
  }
  if (result->outcome == OUTCOME_EXCEPTION) check_seen(seen, result->name);
  return true;
}

static void write_registers(FILE *out, const struct registers *r) {
  for (unsigned n = 0; n < 31; n++) fprintf(out, "x%u %016" PRIx64 "\n", n, r->x[n]);
  fprintf(out, "sp %016" PRIx64 "\n", r->sp);
  fprintf(out, "pc %016" PRIx64 "\n", r->pc);
  fprintf(out, "nzcv %x\n", r->nzcv);
  fprintf(out, "fpcr %08x\n", r->fpcr);
  fprintf(out, "fpsr %08x\n", r->fpsr);
  for (unsigned n = 0; n < 32; n++)
    fprintf(out, "v%u %016" PRIx64 "%016" PRIx64 "\n", n, r->v_high[n], r->v_low[n]);
}

static void write_bytes(FILE *out, const char *key, const uint8_t *bytes, size_t length) {
  fprintf(out, "%s ", key);
  for (size_t i = 0; i < length; i++) fprintf(out, "%02x", bytes[i]);
  fputc('\n', out);
}

void write_case(FILE *out, const struct test_case *test) {
  fprintf(out, "case %s\n", test->name);
  fprintf(out, "code");
  for (unsigned i = 0; i < test->code_words; i++) fprintf(out, " %08x", test->code[i]);
  fputc('\n', out);
  write_bytes(out, "window", test->window, WINDOW_BYTES);
  write_registers(out, &test->registers);
  fprintf(out, "end\n");
}

void write_result(FILE *out, const struct test_result *result) {
  fprintf(out, "result %s\n", result->name);
  if (result->outcome == OUTCOME_UNSUPPORTED)
    fprintf(out, "outcome unsupported %s\n", result->reason);
  else
    fprintf(out, "outcome %s\n", outcome_names[result->outcome]);
  if (result->outcome == OUTCOME_EXCEPTION) {
    fprintf(out, "esr %016" PRIx64 "\n", result->esr);
    fprintf(out, "far %016" PRIx64 "\n", result->far);
    write_registers(out, &result->registers);
    write_bytes(out, "window", result->window, WINDOW_BYTES);
    fprintf(out, "page_hash %016" PRIx64 "\n", result->page_hash);
  }
  fprintf(out, "end\n");
}

uint64_t fnv1a(const uint8_t *bytes, size_t length) {
  uint64_t hash = 0xcbf29ce484222325ull;
  for (size_t i = 0; i < length; i++) {
    hash ^= bytes[i];
    hash *= 0x100000001b3ull;
  }
  return hash;
}

bool far_valid(uint64_t esr) {
  unsigned class = (unsigned)(esr >> 26) & 0x3f;
  switch (class) {
  case 0x20: case 0x21:      /* instruction abort */
  case 0x22:                 /* PC alignment fault */
  case 0x24: case 0x25:      /* data abort */
  case 0x34: case 0x35:      /* watchpoint */
    return true;
  default:
    return false;
  }
}

void record_page(struct test_result *result, const uint8_t *page) {
  memcpy(result->window, page, WINDOW_BYTES);
  result->page_hash = fnv1a(page, PAGE_SIZE_BYTES);
}
