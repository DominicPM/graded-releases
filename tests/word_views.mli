(** Fixture declarations of unsigned word views with explicit storage requests.

    A backend test states the storage it exercises instead of inheriting the
    library's mapping choices. Each width's ground certificate instantiates
    the library's family certificate [word_natural_representation], so the
    fixture theory must import [Arithmetic.Natural.Division] and open
    [Language.Extraction.BitVector], [Language.Extraction.Mappings.Word],
    [Data.Word.Type] and [Sets.Finite.Dimension]. *)

val certificate : int -> string
(** [certificate width] proves the ground certificate
    [word_<width>_natural_representation]: the words of that width in the
    natural model, from the family certificate at the numeral type. *)

val declaration : ?evaluation:bool -> width:int -> rust:string -> ocaml:string -> unit -> string
(** [declaration ~width ~rust ~ocaml ()] proves [certificate width] and declares
    the package [word_<width>] with the requests [target rust unsigned <rust>]
    and [target ocaml unsigned <ocaml>], each an ascending container ladder
    such as ["32"] or ["32 64"]. With [~evaluation:true] the package also
    names the finite addition law [add_evaluates_model], which unsigned
    addition needs; the fixture must then open
    [Language.Extraction.NaturalEvaluation]. *)

val containers_32_64 : ?evaluation:bool -> int list -> string
(** Declarations that store every width below 32 bits in a masked 32-bit
    container and the 32- and 64-bit widths exactly, for both backends. *)

val library_view : Graded.Theory_loader.entry -> Graded.Theory.t
(** The library theory [Language.Extraction.Mappings.UnsignedWord] among a
    loaded fixture's dependencies. *)

val instance : Graded.Theory.t -> int -> Graded.Native_mapping_registry.entry
(** [instance theory width] instantiates the one view family that [theory]
    declares, such as {!library_view}'s [word_view], at [word width], in that
    declaring theory as the planner does: the ground package a program at that
    width selects. *)
