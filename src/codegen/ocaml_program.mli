(** The program-wide state of one OCaml lowering, built once per [lower]:
    the compilation units its runtime items are written to, and the paths
    of the external modules its mappings name, which no generated unit or
    module may shadow. *)

type t

val create : Native_lowering.t -> Native_lowering.runtime -> t
(** The files of the placed values the program runs, its codata and the
    datatype layouts it uses, refusing an invalid path or two files of the
    same compilation unit. *)

val context : t -> Native_lowering.t

val files : t -> string list
(** The program's files, in order. *)

val unit_file : t -> string -> string
(** The file of a compilation unit, by its module name. *)

val multiple : t -> bool
(** Whether the program spans several compilation units. *)

val qualified : t -> Layout.destination -> string
(** A destination's dotted path, from its unit when there are several. *)

val module_scope : t -> Layout.destination -> string list
(** The modules enclosing a destination, its unit's first when there are
    several. *)

val check_paths : t -> models:Natural_model.t list -> unit
(** Validates the external paths of every mapped operation, every
    representation's type and codecs, and the given natural models,
    refusing a path whose first module a generated unit or module shadows:
    for an operation, as seen from each declaration calling it. *)

val codata_path : t -> Codata_external.t -> string list -> string list
(** An external codata target's path, refusing an invalid or shadowed
    one. *)

(** {1 Placement} *)

type namespace = Values | Types | Constructors
(** The OCaml namespaces a placed name must be unique in. *)

val place : t -> namespace -> Layout.destination -> unit
(** Takes a destination's qualified name in a namespace, refusing a name
    that is not an identifier of the namespace, a module path that is not
    one of module identifiers, an invalid file, crate visibility, a name
    taken already, or one beyond the layout's limits. *)

val place_items : t -> shared_instances:(Graded.Kernel.term * Graded.Kernel.term) list -> Layout.destination Ocaml_ir.Terms.t
(** Places the program's values, datatypes and codata types and layers,
    refusing a value placed twice. The result is the destination of each
    placed value, and of each shared instance that of its generic
    definition. *)
