(** Small list utilities used by the kernel.  Where noted, a list stands for
    a finite set.  Each function takes the equality or order it uses, so
    kernel values are never compared polymorphically. *)

(** Whether every element of the first set is in the second, both lists
    sorted by [compare] without duplicates, by one walk along both.  The
    precondition is not checked, but an answer [true] holds whatever the
    input: it is given only once each element of the first list has been
    matched by an equal element of the second.  Physically equal lists and
    elements are matched without calling [compare]. *)
val subset : compare:('a -> 'a -> int) -> 'a list -> 'a list -> bool

(** Whether a list is sorted by [compare] without duplicates. *)
val strictly_sorted : compare:('a -> 'a -> int) -> 'a list -> bool

(** [replacement_for ~equal a l d] is the first [x] with [(x, a')] in [l] and
    [equal a' a], or [d] if there is none.  Substitutions are lists of
    [(replacement, variable)] pairs, so this looks up the replacement for a
    variable. *)
val replacement_for : equal:('a -> 'a -> bool) -> 'a -> ('b * 'a) list -> 'b -> 'b

(** Union of two sets represented as lists sorted by [compare] without
    duplicates; the result is again such a list.  The precondition is not
    checked: a duplicate within one input is kept.  The result is an input
    itself when that input contains the other, and otherwise shares its
    tail with an input wherever it can; a walk stops at a tail the inputs
    share physically. *)
val merge_uniq : compare:('a -> 'a -> int) -> 'a list -> 'a list -> 'a list
