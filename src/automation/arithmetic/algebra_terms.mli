(** The term recognition and tables the arithmetic methods share: reading
    an application of an operation, numbering a goal's atoms, and memo tables
    whose keys are compared and hashed over their whole structure. *)

open Kernel

(** {1 Applications} *)

val app1 : term -> term -> term option
(** [app1 f t] is [Some x] when [t] is [f x], with [f] alpha-equivalent. *)

val app2 : term -> term -> (term * term) option
(** [app2 f t] is [Some (x, y)] when [t] is [f x y]. *)

val app1o : term option -> term -> term option
(** {!app1} at an operation the carrier may lack. *)

val app2o : term option -> term -> (term * term) option
(** {!app2} at an operation the carrier may lack. *)

val is_suc : term -> bool
(** Whether a term is the successor of a natural number. *)

(** {1 Tables} *)

val alpha_hash : term -> int
(** A hash of a term's first nodes that alpha-equivalent terms share: a
    bound variable counts by the binder it refers to, not by its name. *)

module Terms : Hashtbl.S with type key = term
(** Terms as they are written: a memo's theorem states its own key, so a
    term alpha-equivalent to it is another key.  A key is hashed by its whole
    structure, in constant time. *)

module Alpha : Hashtbl.S with type key = term
(** Terms up to the names of their bound variables. *)

val hash_ints : int list -> int
(** A hash of a whole list of integers, however long: the keys met while
    two sums merge share long prefixes, which a hash of a bounded part
    cannot tell apart. *)

module Monomials : Hashtbl.S with type key = int list
(** Lists of atom indices, hashed over their whole length. *)

val memo : ('table -> 'key -> 'value option) -> ('table -> 'key -> 'value -> unit) -> 'table -> 'key -> (unit -> 'value) -> 'value
(** [memo find add table key build] is the value [table] holds at [key], or
    [build ()], added to it. *)

(** {1 Atoms} *)

type atoms
(** The atoms of a goal, numbered in the order they are met, so that
    alpha-equivalent occurrences are one atom. *)

val atoms : unit -> atoms
(** A table with no atoms. *)

val atom_index : atoms -> term -> int
(** The index of an atom, a new one for a term not met before. *)

val atom : atoms -> int -> term
(** The atom of an index. *)

(** {1 Laws} *)

val instantiate : engine:string -> term list * thm -> term list -> thm
(** A law with its variables free, instantiated at as many terms, in order.
    Raises [Invalid_argument] naming the [engine] at any other number. *)

val available : ('key -> 'law) -> 'key -> bool
(** Whether a law can be had: it is found or proved without a refusal. *)
