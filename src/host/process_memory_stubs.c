#include <stdint.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#include <sys/sysctl.h>
#elif defined(__linux__)
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
#include <caml/mlvalues.h>

/* Every measurement is bytes, or zero when the host cannot report it. None
   allocates on the OCaml heap or raises, so their externals are [@@noalloc];
   each is a cheap system call or a few /proc and /sys reads. */

static value bytes_value(uint64_t bytes)
{
  return Val_long(bytes > (uint64_t) Max_long ? Max_long : (intnat) bytes);
}

#if defined(__linux__)
/* One unsigned decimal number from a small file; zero when the file is
   missing, unreadable or not a number, as for a cgroup limit of "max". */
static uint64_t read_number(const char *path)
{
  int descriptor;
  do descriptor = open(path, O_RDONLY | O_CLOEXEC); while (descriptor < 0 && errno == EINTR);
  if (descriptor < 0) return 0;
  char text[64];
  ssize_t length;
  do length = read(descriptor, text, sizeof text - 1); while (length < 0 && errno == EINTR);
  close(descriptor);
  if (length <= 0) return 0;
  text[length] = '\0';
  char *end;
  unsigned long long number = strtoull(text, &end, 10);
  if (end == text || (*end != '\n' && *end != '\0')) return 0;
  return (uint64_t) number;
}

/* The number of kibibytes on the line of a /proc file such as
   /proc/meminfo that starts with [key], as "SwapFree:   1024 kB"; zero when
   there is none. */
static uint64_t read_kibibytes(const char *path, const char *key)
{
  char line[256];
  uint64_t bytes = 0;
  size_t length = strlen(key);
  FILE *file = fopen(path, "re");
  if (file == NULL) return 0;
  while (fgets(line, sizeof line, file) != NULL) {
    if (strncmp(line, key, length) != 0) continue;
    char *end;
    unsigned long long kibibytes = strtoull(line + length, &end, 10);
    if (end != line + length) bytes = (uint64_t) kibibytes * 1024;
    break;
  }
  fclose(file);
  return bytes;
}

/* The smallest memory limit of the control groups containing this process,
   or zero for none. Under cgroup v2, [membership] has a line "0::/path",
   and the limits are the memory.max files of that group and of each of its
   ancestors under [root]; a container usually sees its own group as the
   root. Under cgroup v1 the limit is the memory controller's
   memory.limit_in_bytes, whose value without a limit is a huge number that
   the installed memory then bounds. */
static uint64_t cgroup_limit(const char *root, const char *membership)
{
  char path[4096], line[4096];
  uint64_t limit = 0;
  FILE *groups = fopen(membership, "re");
  if (groups != NULL) {
    while (fgets(line, sizeof line, groups) != NULL) {
      if (strncmp(line, "0::/", 4) != 0) continue;
      char *group = line + 3;
      group[strcspn(group, "\n")] = '\0';
      /* From the process's own group up to the root. */
      for (;;) {
        if (snprintf(path, sizeof path, "%s%s/memory.max", root, group) < (int) sizeof path) {
          uint64_t bytes = read_number(path);
          if (bytes > 0 && (limit == 0 || bytes < limit)) limit = bytes;
        }
        char *slash = strrchr(group, '/');
        if (slash == group && group[1] == '\0') break;
        if (slash == group) group[1] = '\0'; else *slash = '\0';
      }
    }
    fclose(groups);
  }
  if (snprintf(path, sizeof path, "%s/memory/memory.limit_in_bytes", root) < (int) sizeof path) {
    uint64_t bytes = read_number(path);
    if (bytes > 0 && (limit == 0 || bytes < limit)) limit = bytes;
  }
  return limit;
}
#endif

CAMLprim value graded_process_memory_physical(value unit)
{
  (void) unit;
#if defined(__APPLE__)
  uint64_t bytes = 0;
  size_t size = sizeof bytes;
  if (sysctlbyname("hw.memsize", &bytes, &size, NULL, 0) != 0 || size != sizeof bytes) return Val_long(0);
  return bytes_value(bytes);
#elif defined(__linux__)
  long pages = sysconf(_SC_PHYS_PAGES), page = sysconf(_SC_PAGESIZE);
  if (pages <= 0 || page <= 0) return Val_long(0);
  uint64_t bytes = (uint64_t) pages * (uint64_t) page;
  /* A container's memory is what its control group allows. */
  uint64_t limit = cgroup_limit("/sys/fs/cgroup", "/proc/self/cgroup");
  return bytes_value(limit > 0 && limit < bytes ? limit : bytes);
#else
  return Val_long(0);
#endif
}

/* On macOS the physical footprint, which the kernel's memory-pressure
   policy (jetsam) compares with its limits: resident and compressed memory
   the process owns. On Linux the resident set. */
CAMLprim value graded_process_memory_footprint(value unit)
{
  (void) unit;
#if defined(__APPLE__)
  task_vm_info_data_t info;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t) &info, &count) != KERN_SUCCESS
      || count < TASK_VM_INFO_REV1_COUNT) return Val_long(0);
  return bytes_value(info.phys_footprint);
#elif defined(__linux__)
  long page = sysconf(_SC_PAGESIZE);
  if (page <= 0) return Val_long(0);
  int descriptor;
  do descriptor = open("/proc/self/statm", O_RDONLY | O_CLOEXEC); while (descriptor < 0 && errno == EINTR);
  if (descriptor < 0) return Val_long(0);
  char text[128];
  ssize_t length;
  do length = read(descriptor, text, sizeof text - 1); while (length < 0 && errno == EINTR);
  close(descriptor);
  if (length <= 0) return Val_long(0);
  text[length] = '\0';
  /* The fields are total program size then resident set, both in pages. */
  char *end;
  strtoull(text, &end, 10);
  if (end == text) return Val_long(0);
  char *resident = end;
  unsigned long long pages = strtoull(resident, &end, 10);
  if (end == resident) return Val_long(0);
  return bytes_value((uint64_t) pages * (uint64_t) page);
#else
  return Val_long(0);
#endif
}

/* The most the footprint has been: on macOS the ledger's peak physical
   footprint, on Linux the resident set's high-water mark. */
CAMLprim value graded_process_memory_peak_footprint(value unit)
{
  (void) unit;
#if defined(__APPLE__)
  task_vm_info_data_t info;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t) &info, &count) != KERN_SUCCESS
      || count < TASK_VM_INFO_REV3_COUNT || info.ledger_phys_footprint_peak < 0) return Val_long(0);
  return bytes_value((uint64_t) info.ledger_phys_footprint_peak);
#elif defined(__linux__)
  return bytes_value(read_kibibytes("/proc/self/status", "VmHWM:"));
#else
  return Val_long(0);
#endif
}

/* The swap space the whole host is using: what memory beyond physical
   memory has been pushed to disk. */
CAMLprim value graded_process_memory_swap_used(value unit)
{
  (void) unit;
#if defined(__APPLE__)
  struct xsw_usage usage;
  size_t size = sizeof usage;
  if (sysctlbyname("vm.swapusage", &usage, &size, NULL, 0) != 0 || size != sizeof usage) return Val_long(0);
  return bytes_value(usage.xsu_used);
#elif defined(__linux__)
  uint64_t total = read_kibibytes("/proc/meminfo", "SwapTotal:");
  uint64_t unused = read_kibibytes("/proc/meminfo", "SwapFree:");
  return bytes_value(total > unused ? total - unused : 0);
#else
  return Val_long(0);
#endif
}

/* The memory the whole host has available for more work without paging:
   on macOS the share the kernel's memory-status accounting reports as
   [kern.memorystatus_level], of installed memory, which counts free pages
   and those it can reclaim without writing them out; on Linux
   [MemAvailable] of /proc/meminfo, the kernel's estimate of the same,
   for the host rather than a control group. */
CAMLprim value graded_process_memory_available(value unit)
{
  (void) unit;
#if defined(__APPLE__)
  int32_t level = 0;
  uint64_t physical = 0;
  size_t level_size = sizeof level, physical_size = sizeof physical;
  if (sysctlbyname("kern.memorystatus_level", &level, &level_size, NULL, 0) != 0 || level_size != sizeof level
      || sysctlbyname("hw.memsize", &physical, &physical_size, NULL, 0) != 0 || physical_size != sizeof physical
      || level <= 0 || level > 100) return Val_long(0);
  return bytes_value(physical / 100 * (uint64_t) level);
#elif defined(__linux__)
  return bytes_value(read_kibibytes("/proc/meminfo", "MemAvailable:"));
#else
  return Val_long(0);
#endif
}
