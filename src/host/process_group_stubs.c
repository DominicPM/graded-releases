#include <spawn.h>
#include <errno.h>
#include <signal.h>
#include <fcntl.h>
#include <unistd.h>
#include <stdlib.h>
#include <sys/wait.h>
#if defined(__APPLE__)
#include <libproc.h>
#include <mach/mach_time.h>
#elif defined(__linux__)
#include <dirent.h>
#include <stdio.h>
#include <string.h>
#endif
#include <caml/mlvalues.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/fail.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

extern char **environ;

CAMLprim value graded_spawn_process_group(value program, value arguments,
                                          value input, value output, value error_output)
{
  CAMLparam5(program, arguments, input, output, error_output);
  mlsize_t count = Wosize_val(arguments);
  char **argv = malloc((count + 1) * sizeof(*argv));
  if (argv == NULL) caml_raise_out_of_memory();
  for (mlsize_t i = 0; i < count; i++) argv[i] = (char *) String_val(Field(arguments, i));
  argv[count] = NULL;
  /* Isolate all sources above the standard descriptors. This preserves the
     caller's descriptor mapping even when one source is 0, 1 or 2. */
  int source[3] = {-1, -1, -1};
  int original[3] = {Int_val(input), Int_val(output), Int_val(error_output)};
  for (int i = 0; i < 3; i++) {
    source[i] = fcntl(original[i], F_DUPFD_CLOEXEC, 3);
    if (source[i] < 0) {
      int err = errno;
      for (int j = 0; j < i; j++) close(source[j]);
      free(argv);
      caml_unix_error(err, "fcntl", Nothing);
    }
  }
  posix_spawn_file_actions_t actions;
  posix_spawnattr_t attributes;
  int err = posix_spawn_file_actions_init(&actions);
  if (err != 0) { for (int i = 0; i < 3; i++) close(source[i]); free(argv); caml_unix_error(err, "posix_spawn_file_actions_init", Nothing); }
  err = posix_spawnattr_init(&attributes);
  if (err != 0) {
    posix_spawn_file_actions_destroy(&actions);
    for (int i = 0; i < 3; i++) close(source[i]);
    free(argv);
    caml_unix_error(err, "posix_spawnattr_init", Nothing);
  }
  /* The child starts with every catchable signal at its default action and
     none blocked, whatever this process ignores, such as SIGPIPE, or the
     spawning thread blocks. */
  sigset_t defaults, unblocked;
  sigfillset(&defaults);
  sigdelset(&defaults, SIGKILL);
  sigdelset(&defaults, SIGSTOP);
  sigemptyset(&unblocked);
  if ((err = posix_spawn_file_actions_adddup2(&actions, source[0], 0)) == 0 &&
      (err = posix_spawn_file_actions_adddup2(&actions, source[1], 1)) == 0 &&
      (err = posix_spawn_file_actions_adddup2(&actions, source[2], 2)) == 0 &&
      (err = posix_spawnattr_setpgroup(&attributes, 0)) == 0 &&
      (err = posix_spawnattr_setsigdefault(&attributes, &defaults)) == 0 &&
      (err = posix_spawnattr_setsigmask(&attributes, &unblocked)) == 0 &&
      (err = posix_spawnattr_setflags(&attributes,
                                      POSIX_SPAWN_SETPGROUP | POSIX_SPAWN_SETSIGDEF | POSIX_SPAWN_SETSIGMASK)) == 0) {
    pid_t pid;
    err = posix_spawnp(&pid, String_val(program), &actions, &attributes, argv, environ);
    posix_spawnattr_destroy(&attributes);
    posix_spawn_file_actions_destroy(&actions);
    for (int i = 0; i < 3; i++) close(source[i]);
    free(argv);
    if (err != 0) caml_unix_error(err, "posix_spawnp", program);
    CAMLreturn(Val_int(pid));
  }
  posix_spawnattr_destroy(&attributes);
  posix_spawn_file_actions_destroy(&actions);
  for (int i = 0; i < 3; i++) close(source[i]);
  free(argv);
  caml_unix_error(err, "posix_spawn", program);
}

/* Whether the child has exited, leaving it unreaped: while it is unreaped,
   its process identifier, and so its group's, cannot be reused. */
CAMLprim value graded_process_exited(value child)
{
  siginfo_t info;
  info.si_pid = 0;
  int result;
  do result = waitid(P_PID, (id_t) Int_val(child), &info, WEXITED | WNOHANG | WNOWAIT);
  while (result < 0 && errno == EINTR);
  if (result < 0) caml_unix_error(errno, "waitid", Nothing);
  return Val_bool(info.si_pid != 0);
}

/* Processor time of a process group: the user and system time of each live
   member, together with that of the descendants the member has reaped. A
   member that can no longer be inspected, such as one that has just exited,
   adds nothing. */
#if defined(__APPLE__)
static int group_processor_time(pid_t group, double *seconds)
{
  mach_timebase_info_data_t timebase;
  if (mach_timebase_info(&timebase) != KERN_SUCCESS) return ENOSYS;
  int capacity = 64;
  pid_t *members = NULL;
  int count;
  for (;;) {
    pid_t *grown = realloc(members, capacity * sizeof(*members));
    if (grown == NULL) { free(members); return ENOMEM; }
    members = grown;
    count = proc_listpgrppids(group, members, capacity * (int) sizeof(*members));
    if (count < 0) { int err = errno; free(members); return err; }
    if (count < capacity) break;
    capacity *= 2;
  }
  /* These usage times count Mach absolute-time units, not nanoseconds. */
  double ticks = 0.;
  for (int i = 0; i < count; i++) {
    struct rusage_info_v2 usage;
    if (members[i] > 0 && proc_pid_rusage(members[i], RUSAGE_INFO_V2, (rusage_info_t *) &usage) == 0)
      ticks += (double) usage.ri_user_time + (double) usage.ri_system_time
             + (double) usage.ri_child_user_time + (double) usage.ri_child_system_time;
  }
  free(members);
  *seconds = ticks * timebase.numer / timebase.denom / 1e9;
  return 0;
}
#elif defined(__linux__)
static int group_processor_time(pid_t group, double *seconds)
{
  long ticks_per_second = sysconf(_SC_CLK_TCK);
  if (ticks_per_second <= 0) return ENOSYS;
  DIR *processes = opendir("/proc");
  if (processes == NULL) return errno;
  double ticks = 0.;
  struct dirent *entry;
  while ((entry = readdir(processes)) != NULL) {
    /* A process number is a few decimal digits; a longer name is not one,
       and the bound lets the path below be shown to fit its buffer. */
    size_t digits = strlen(entry->d_name);
    if (entry->d_name[0] < '1' || entry->d_name[0] > '9' || digits > 20
        || strspn(entry->d_name, "0123456789") != digits) continue;
    char path[64], line[1024];
    snprintf(path, sizeof path, "/proc/%.20s/stat", entry->d_name);
    FILE *stat = fopen(path, "re");
    if (stat == NULL) continue;
    size_t length = fread(line, 1, sizeof line - 1, stat);
    fclose(stat);
    line[length] = '\0';
    /* The command name is parenthesised and may itself contain spaces and
       parentheses, so the numeric fields begin after the last ')': state,
       parent, group, session, terminal, foreground group, flags, four fault
       counts, then user, system, reaped user and reaped system time. */
    char *fields = strrchr(line, ')');
    int member_group;
    unsigned long user, system;
    long reaped_user, reaped_system;
    if (fields != NULL
        && sscanf(fields + 1, " %*c %*d %d %*d %*d %*d %*u %*u %*u %*u %*u %lu %lu %ld %ld",
                  &member_group, &user, &system, &reaped_user, &reaped_system) == 5
        && member_group == group)
      ticks += (double) user + (double) system + (double) reaped_user + (double) reaped_system;
  }
  closedir(processes);
  *seconds = ticks / ticks_per_second;
  return 0;
}
#else
static int group_processor_time(pid_t group, double *seconds)
{
  (void) group; (void) seconds;
  return ENOSYS;
}
#endif

CAMLprim value graded_process_group_processor_time(value group)
{
  CAMLparam1(group);
  pid_t identifier = Int_val(group);
  double seconds = 0.;
  caml_enter_blocking_section();
  int err = group_processor_time(identifier, &seconds);
  caml_leave_blocking_section();
  if (err != 0) caml_unix_error(err, "process group processor time", Nothing);
  CAMLreturn(caml_copy_double(seconds));
}
