(** UTF-8 text helpers, documented in [src/core/text.mli].  They are compiled
    separately, in the library [graded_core]; this module binds them. *)

include module type of struct include Graded_core.Text end
