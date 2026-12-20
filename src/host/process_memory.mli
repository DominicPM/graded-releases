(** This process's memory as the operating system measures it, for
    {!Graded.Runtime_memory}'s footprint thresholds and derived budget. These
    are native stubs, kept out of the [graded] library that embedded OCaml
    links as bytecode. Each measurement is in bytes, or zero where the host
    does not report it; neither allocates, raises or blocks for long. *)

val physical_bytes : unit -> int
(** The physical memory this process may use: [hw.memsize] on macOS; on
    Linux, physical pages times the page size, or less when a control group
    containing the process limits its memory (cgroup v2 [memory.max] of its
    group or an ancestor, or cgroup v1 [memory.limit_in_bytes]). *)

val footprint_bytes : unit -> int
(** The process footprint: on macOS the physical footprint of
    [TASK_VM_INFO], resident and compressed memory the process owns, which is
    what the kernel's memory-pressure policy terminates processes by; on
    Linux the resident set of [/proc/self/statm]. *)

val peak_footprint_bytes : unit -> int
(** The largest the footprint has been in this process's life: on macOS the
    peak physical footprint of [TASK_VM_INFO]; on Linux the resident set's
    high-water mark, [VmHWM] of [/proc/self/status]. *)

val swap_used_bytes : unit -> int
(** The swap space the whole host is using, beyond physical memory: on
    macOS [vm.swapusage]; on Linux [SwapTotal] less [SwapFree] of
    [/proc/meminfo]. *)

val available_bytes : unit -> int
(** The memory the whole host has available for more work without paging,
    other processes' use and the reclaimable file cache taken into account:
    on macOS [kern.memorystatus_level], the kernel's percentage of installed
    memory available, applied to [hw.memsize]; on Linux [MemAvailable] of
    [/proc/meminfo], the host's rather than a control group's. Used swap
    is no such measure: swap files stay allocated after the pressure that
    filled them has passed. *)

val install : unit -> unit
(** {!Graded.Runtime_memory.install_host} with these measurements. *)
