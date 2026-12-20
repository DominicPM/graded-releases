(** The evidence a native provider proposes for a concrete problem, printed
    as Graded source.

    [graded_cli evidence THEORY.NAME REGISTRATION PROBLEM] loads the theory,
    which declares the closed constant [PROBLEM] and imports the reflection
    registration named [REGISTRATION], and runs the registration's search on
    the problem through the native provider registered for it. The
    certificate is printed on standard output in the theory's notation; the
    native time and the certificate's size go to standard error. With
    [--check] the kernel also computes the registration's checker on the
    certificate, and with [--kernel] it evaluates the search itself and
    compares the two certificates, each timed. The native search carries no
    authority: a certificate is evidence only once the kernel checks it.

    [graded_cli evidence --evaluate THEORY.NAME TERM] reads a closed term in
    the theory's notation and prints the value the native code of the
    function it applies computes at its arguments, as {!Native_search.evaluate}
    gives it; [--kernel] compares it with the kernel's evaluation of the
    term. The value is untrusted data until a theory states it and the
    kernel checks what is claimed of it. *)

val synopsis : string
val run : unit -> int
