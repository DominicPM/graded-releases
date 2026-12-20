(** Explicit target requirements. Compiler validation is distinct from source
    certification; a version range does not assert that every release was tested. *)

type version = private { major : int; minor : int; patch : int; qualifier : string }
(** A compiler release: its numbers and the qualifier that follows them as
    the compiler reports it, such as [+flambda], [~alpha1] or [-nightly],
    or [""]. *)

val version : string -> version
(** Read [major.minor[.patch]] with an optional qualifier starting at the
    first [+], [~] or [-]. Raises [Invalid_argument] otherwise. *)

val prerelease : version -> bool
(** Whether a version is a pre-release: its qualifier starts with [~] or [-]. *)

val compare_version : version -> version -> int
(** Order by release numbers; a pre-release ([~] or [-] qualifier) comes
    before the release it precedes, and a build qualifier ([+]) does not
    change the order. *)

val version_string : version -> string

type t = private {
  id : string;
  backend : string;
  semantic_model : string option;
  edition : string option;
  minimum : version;
  tested : version list;
  capabilities : string list;
}

val make : id:string -> backend:string -> semantic_model:string option ->
  edition:string option -> minimum:string -> tested:string list -> capabilities:string list -> t
(** [semantic_model = None] permits planning and unverified native candidates.
    No native source can be certified against such a profile. *)

val require : t -> string list -> (unit, string list) result
val compiler : t -> version -> (bool, string) result
(** Reject a compiler below the minimum. Success reports whether that exact
    release, qualifier included, is in [tested], not merely whether it is
    compatible. *)

val ocaml : t
val rust : t
