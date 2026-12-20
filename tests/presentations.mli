(** The library's checked presentations of Booleans, optional values, pairs
    and naturals, for test fixtures, and their profile selection. *)

val imports : string
(** Imports of the theories declaring the presentations, to follow a fixture's
    theory header. *)

val boolean : string
val option : string
val tuple : string
val natural : string
(** The qualified names of the library presentations
    [Language.Extraction.Mappings.Boolean.boolean],
    [Language.Extraction.Mappings.Maybe.option],
    [Language.Extraction.Mappings.Product.tuple] and
    [Language.Extraction.Mappings.Natural.natural], each declared for both the
    Rust and the OCaml backend. *)

val select : Graded_codegen.Profile.target -> string list -> Graded_codegen.Profile.target
(** Add the named packages, qualified by their declaring theory, to the
    target's mapping selection. *)

val assemble : ?base:Graded_codegen.Mapping.t -> ?world:Graded.World.t -> backend:string -> Graded.Theory.t ->
  Graded_codegen.Profile.target -> string list -> Graded_codegen.Mapping.t * Graded_codegen.Profile.target
(** {!select} the packages and assemble the target's mapping configuration for
    [backend], returning the selection for [Plan.build] and the consumed
    target. Refusals raise [Failure]. *)

val mappings : ?base:Graded_codegen.Mapping.t -> ?world:Graded.World.t -> backend:string -> Graded.Theory.t ->
  string list -> Graded_codegen.Mapping.t
(** The selection {!assemble} gives for a target with no other settings, for
    the [rust] or [ocaml] backend. *)
