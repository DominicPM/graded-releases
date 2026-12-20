(** Declaration certificates: finite maps from declared names to the
    identities (stamps) that declared them.

    Every symbol, type, term, theorem and signature carries one.  A
    certificate never maps a name to two identities, so two independently
    declared things of the same name cannot meet in one certificate: the
    union reports them.

    Certificates are {!Hashed_set}s of entries over a hash of the name, so
    equal certificates built in one domain are usually physically equal.
    Union, inclusion and equality stop at physically equal subtrees, so
    their cost is bounded by the parts in which their arguments differ
    rather than by their size.  Correctness never depends on sharing:
    nodes from different domains, or from a table whose weak entries were
    collected, are compared by content. *)

(** A declared name, by the category it is declared in. *)
type key =
  | Type_name of string  (** A type constructor. *)
  | Constant_name of string  (** A term constant. *)
  | Axiom_name of string  (** One of the foundational schemas the initial signature declares; no other axiom can be declared. *)

type t
(** A certificate. *)

exception Conflict of key
(** Raised by {!union} when the two certificates map one name to different
    identities. *)

val empty : t
(** The certificate with no entries. *)

val digest : t -> int
(** A hash of the certificate's entries, in constant time; equal certificates
    have equal digests. *)

val singleton : key -> int -> t
(** The certificate mapping one name to one identity. *)

val union : t -> t -> t
(** The union of two certificates; raises {!Conflict} on a name the two map
    to different identities.  Returns one of its arguments, physically, when
    that argument already contains the other, the first where both contain
    each other. *)

val subset : t -> t -> bool
(** Whether every entry of the first certificate is an entry of the second. *)

val equal : t -> t -> bool
(** Whether two certificates have the same entries. *)

val difference : t -> t -> key list
(** The names the first certificate maps to an identity that the second
    does not map them to.  Its cost is bounded by the parts in which the two
    differ, so the declarations an extension added are found without
    enumerating the declarations it shares with its origin. *)

val describe : key -> string
(** A key as a diagnostic names it, such as ["type nat"]. *)

val axiom_dependencies : t -> string list
(** Axiom names in canonical order. Every axiom entry is made by
    {!singleton}, which records it, so these are found by looking each
    recorded axiom up in the certificate, at a cost bounded by the axioms
    made in the process rather than by the certificate's other entries.
    Charges no work. *)
