(** Absolute target-language paths and their spelling in one generated unit.

    A backend or a target mapping names each external item once, by its
    absolute path ([std::boxed::Box], [Stdlib.Int64.add]). The unit's scope
    knows every name the generated code declares, so it spells each path as
    briefly as the target allows without capture: a prelude item bare, any
    other Rust item through a [use] declaration and its short name, and an
    OCaml standard-library item without its [Stdlib] prefix. A path is
    qualified in full only when a generated declaration takes the short name
    it would otherwise use. *)

type language = Rust | Ocaml

type namespace =
  | Type  (** Types and traits. *)
  | Value  (** Functions, constants and constructors. *)
  | Module

type path
(** An absolute path in one namespace. *)

val path : namespace -> string list -> path
(** The segments from the root: [["std"; "boxed"; "Box"]] for Rust, or
    [["Stdlib"; "Int64"; "add"]] for OCaml. A Rust path rooted at [crate]
    names a generated item, which is imported like any other. Invalid paths
    raise [Invalid_argument]. *)

val segments : path -> string list

type scope
(** The names one unit declares, and the [use] declarations its spelling
    has needed so far. *)

val scope : language -> declared:(namespace * string) list -> scope
(** A unit's scope, given every name its generated code declares at any
    level, in each namespace. Declaring a name anywhere makes it unavailable
    as a short spelling throughout the unit, so no placement can capture it. *)

val without : scope -> namespace * string -> scope
(** The same unit with one declared name treated as free, for a position the
    declaration does not scope over, such as the right-hand side of a
    non-recursive type abbreviation. Imports are shared with the original. *)

val render : scope -> path -> string
(** The briefest uncaptured spelling of the path in this unit, recording any
    [use] declaration it needs. *)

val imports : scope -> string list
(** The [use] declarations the unit's renderings need, one per line, sorted
    and deduplicated as rustfmt orders them; always empty for OCaml. *)
