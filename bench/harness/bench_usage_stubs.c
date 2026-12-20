#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#if defined(__APPLE__)
#include <libproc.h>
#include <mach/mach_time.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

/* The processor seconds this process has used, the seconds of them spent on
   performance cores, the instructions it has retired and its cycles, or an
   empty array where the host cannot report them. On macOS they come from
   proc_pid_rusage, whose RUSAGE_INFO_V6 flavour (macOS 13) separates the
   performance cores; it needs no privilege for the calling process. Its
   times are in Mach absolute time units. */
CAMLprim value graded_bench_core_usage(value unit)
{
  CAMLparam1(unit);
  CAMLlocal1(usage);
#if defined(__APPLE__) && defined(RUSAGE_INFO_V6)
  struct rusage_info_v6 info;
  mach_timebase_info_data_t base;
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V6, (rusage_info_t *) &info) == 0
      && mach_timebase_info(&base) == KERN_SUCCESS && base.denom != 0) {
    double tick = (double) base.numer / (double) base.denom * 1e-9;
    usage = caml_alloc_float_array(4);
    Store_double_flat_field(usage, 0, (double) (info.ri_user_time + info.ri_system_time) * tick);
    Store_double_flat_field(usage, 1, (double) (info.ri_user_ptime + info.ri_system_ptime) * tick);
    Store_double_flat_field(usage, 2, (double) info.ri_instructions);
    Store_double_flat_field(usage, 3, (double) info.ri_cycles);
    CAMLreturn(usage);
  }
#endif
  CAMLreturn(Atom(0));
}
