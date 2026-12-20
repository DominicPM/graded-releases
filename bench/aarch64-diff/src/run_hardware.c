/* Run test cases at EL0 on this machine's processor.

   Usage: run_hardware < cases > results

   The code and data pages are mapped at the fixed addresses of state.h. A
   case is entered and left through signal frames, so no harness code runs
   between the initial state and the first exception: a trap's handler
   overwrites its ucontext with the case's registers and returns into the
   code, and the exception that ends the case (the sentinel BRK, or a fault)
   arrives in the same handler, which records the ucontext and jumps back to
   the harness. */

#define _DARWIN_C_SOURCE

#include "state.h"

#include <libkern/OSCacheControl.h>
#include <setjmp.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sysctl.h>
#include <sys/time.h>
#include <sys/ucontext.h>

#if !defined(__APPLE__) || !defined(__aarch64__)
#error "run_hardware needs macOS on arm64"
#endif

static uint8_t *code_page;
static uint8_t *data_page;

/* What the next signal means. */
static volatile sig_atomic_t entering;
static const struct test_case *current_case;
static struct test_result *current_result;
static sigjmp_buf harness;

static void die(const char *message) {
  perror(message);
  exit(2);
}

/* Map a page at exactly this address, refusing to replace a mapping. */
static uint8_t *map_fixed(uint64_t address) {
  void *page = mmap((void *)address, PAGE_SIZE_BYTES, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANON, -1, 0);
  if (page == MAP_FAILED) die("mmap");
  if ((uint64_t)page != address) {
    fprintf(stderr, "run_hardware: %#llx is not free\n", (unsigned long long)address);
    exit(2);
  }
  return page;
}

static void load_state(_STRUCT_MCONTEXT64 *context, const struct registers *r) {
  for (unsigned n = 0; n < 29; n++) context->__ss.__x[n] = r->x[n];
  context->__ss.__fp = r->x[29];
  context->__ss.__lr = r->x[30];
  context->__ss.__sp = r->sp;
  context->__ss.__pc = r->pc;
  context->__ss.__cpsr = (context->__ss.__cpsr & 0x0fffffffu) | (r->nzcv << 28);
  for (unsigned n = 0; n < 32; n++)
    context->__ns.__v[n] = ((__uint128_t)r->v_high[n] << 64) | r->v_low[n];
  context->__ns.__fpcr = r->fpcr;
  context->__ns.__fpsr = r->fpsr;
}

static void save_state(const _STRUCT_MCONTEXT64 *context, struct registers *r) {
  for (unsigned n = 0; n < 29; n++) r->x[n] = context->__ss.__x[n];
  r->x[29] = context->__ss.__fp;
  r->x[30] = context->__ss.__lr;
  r->sp = context->__ss.__sp;
  r->pc = context->__ss.__pc;
  r->nzcv = context->__ss.__cpsr >> 28;
  for (unsigned n = 0; n < 32; n++) {
    r->v_high[n] = (uint64_t)(context->__ns.__v[n] >> 64);
    r->v_low[n] = (uint64_t)context->__ns.__v[n];
  }
  r->fpcr = context->__ns.__fpcr;
  r->fpsr = context->__ns.__fpsr;
}

static void handler(int signal, siginfo_t *info, void *opaque) {
  (void)info;
  _STRUCT_MCONTEXT64 *context = ((ucontext_t *)opaque)->uc_mcontext;
  if (entering) {
    entering = 0;
    load_state(context, &current_case->registers);
    return;
  }
  if (signal == SIGALRM) {
    /* EL0 cannot count retired instructions, so the step bound is enforced
       only by the corpus (branches go forward, so a run retires fewer
       instructions than the code has words); a wall-clock expiry is a case
       this runner cannot judge. */
    current_result->outcome = OUTCOME_UNSUPPORTED;
    strcpy(current_result->reason,
           "hardware: wall-clock limit reached; this runner cannot count retired instructions");
  } else {
    current_result->outcome = OUTCOME_EXCEPTION;
    current_result->esr = context->__es.__esr;
    current_result->far = far_valid(context->__es.__esr) ? context->__es.__far : 0;
    save_state(context, &current_result->registers);
  }
  siglongjmp(harness, 1);
}

static void install_handlers(void) {
  static uint8_t alternate_stack[1 << 16];
  stack_t stack = {.ss_sp = alternate_stack, .ss_size = sizeof alternate_stack};
  if (sigaltstack(&stack, NULL)) die("sigaltstack");
  struct sigaction action;
  memset(&action, 0, sizeof action);
  action.sa_sigaction = handler;
  action.sa_flags = SA_SIGINFO | SA_ONSTACK;
  int signals[] = {SIGTRAP, SIGILL, SIGSEGV, SIGBUS, SIGFPE, SIGSYS, SIGALRM};
  for (size_t i = 0; i < sizeof signals / sizeof signals[0]; i++)
    if (sigaction(signals[i], &action, NULL)) die("sigaction");
}

static void set_timer(long microseconds) {
  struct itimerval timer = {.it_value = {.tv_sec = 0, .tv_usec = microseconds}};
  if (setitimer(ITIMER_REAL, &timer, NULL)) die("setitimer");
}

static void run(const struct test_case *test, struct test_result *result) {
  memset(result, 0, sizeof *result);
  strcpy(result->name, test->name);

  if (mprotect(code_page, PAGE_SIZE_BYTES, PROT_READ | PROT_WRITE)) die("mprotect");
  memset(code_page, 0, PAGE_SIZE_BYTES);
  memcpy(code_page, test->code, test->code_words * sizeof test->code[0]);
  sys_icache_invalidate(code_page, PAGE_SIZE_BYTES);
  if (mprotect(code_page, PAGE_SIZE_BYTES, PROT_READ | PROT_EXEC)) die("mprotect");
  memset(data_page, 0, PAGE_SIZE_BYTES);
  memcpy(data_page, test->window, WINDOW_BYTES);

  current_case = test;
  current_result = result;
  if (!sigsetjmp(harness, 1)) {
    entering = 1;
    set_timer(500000);
    __builtin_debugtrap();
    /* Not reached: the handler returns into the case. */
    abort();
  }
  set_timer(0);
  if (result->outcome == OUTCOME_EXCEPTION) record_page(result, data_page);
}

/* A comment naming the machine the results come from. */
static void write_host(FILE *out) {
  char product[64] = "?", build[64] = "?", processor[128] = "?";
  size_t size = sizeof product;
  sysctlbyname("kern.osproductversion", product, &size, NULL, 0);
  size = sizeof build;
  sysctlbyname("kern.osversion", build, &size, NULL, 0);
  size = sizeof processor;
  sysctlbyname("machdep.cpu.brand_string", processor, &size, NULL, 0);
  fprintf(out, "# host: macOS %s (%s), %s\n", product, build, processor);
}

int main(void) {
  code_page = map_fixed(CODE_ADDRESS);
  data_page = map_fixed(DATA_ADDRESS);
  install_handlers();
  struct test_case test;
  struct test_result result;
  write_header(stdout, read_header(stdin));
  write_host(stdout);
  while (read_case(stdin, &test)) {
    run(&test, &result);
    write_result(stdout, &result);
    fflush(stdout);
  }
  return 0;
}
