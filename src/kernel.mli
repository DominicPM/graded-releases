(** The trusted kernel of graded higher-order logic, documented in
    [src/trusted/kernel.mli].  It is compiled separately, in the library
    [graded_trusted], so the compiler checks that the trusted base depends
    on nothing outside [src/trusted]; this module binds it, with every type
    equal to the kernel's own. *)

include module type of struct include Graded_trusted.Kernel end
