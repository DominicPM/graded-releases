(** The front end of the translation: preparing a Sail model, capturing the
    rewritten model, recording its sources, and saving and loading it.

    The saved model is keyed on the Sail executable, the plugins other than this
    one, the model's sources and options, and the front end of this plugin
    ({!Front_digest.value}, the digest of this module's sources and those of
    [Bitfield_getter] and [Constant_arithmetic]). The back end that translates a
    model, and the path of this plugin's file, are not part of the key, so
    that the back end can change without checking the model again. A change to
    anything above, including the list of rewrites, makes a saved model stale
    and it is refused. *)

open Libsail

(** Run the Sail rewrites that prepare a checked model for translation.
    Partially measured recursive groups retain their original measures and
    calls, rather than passing through Sail's incomplete helper lowering.
    They remain recursive and must be refused by the translation gate. *)
val prepare : Interactive.State.istate -> Interactive.State.istate

(** The hook run before the rewrites: it retains the source slices of each
    bitfield, which the rewrites erase. Numeric type abbreviations in slice
    bounds are expanded in the checked getter's environment. *)
val remember_layouts : Type_check.typed_ast -> 'a -> Type_check.env -> unit

(** The retained layout of a bitfield, as its fields with their source-ordered
    [(high, low)] slices, or the reason it has none. Valid after
    {!remember_layouts} or {!load}. *)
val layout : Ast.id -> (string * (int * int) list) list option

val layout_error : Ast.id -> string option

(** The file a definition was written in, when it was written in a model file
    (not a Sail library file, and not generated). *)
val model_file : string -> ('a, 'b) Ast.def -> string option

(** The file a definition was written in, or [None] for a virtual or generated
    one. *)
val written_file : ('a, 'b) Ast.def -> string option

(** A rewritten model: its definitions written in the model, each with the file
    it was written in, the type environment, Sail's side-effect information,
    and the bitfield layouts. The source manifest records the file handles
    used in saved source positions. *)
type model = {
  definitions : ((Type_check.tannot, Type_check.env) Ast.def * string) list;
  environment : Type_check.env;
  effects : Effects.side_effect_info;
  bitfields : (string * (string * (int * int) list) list) list;
  bitfield_errors : (string * string) list;
}

(** The model of a Sail state after the rewrites. *)
val model_of_state : Interactive.State.istate -> model

(** Make the layouts of the model's bitfields the ones {!layout} and
    {!layout_error} report, as when a model is loaded. *)
val restore_layouts : model -> unit

(** The absolute form of a path, relative to the working directory. *)
val absolute : string -> string

(** [resolved_path path] resolves symbolic links even when the final component
    of [path] does not exist. *)
val resolved_path : string -> string

(** Whether two paths name the same file. *)
val same_target : string -> string -> bool

(** The paths of all the plugins loaded, this one included. *)
val plugin_paths : unit -> string list

(** The inventory of a model's inputs: the digest of every file that Sail read
    or could read (absent files are [None]), the original file paths by Sail
    handle, the explicit [--splice] files, and whether the sources contain
    inline splice options. *)
type source_manifest = {
  files : (string * Digest.t option) list;
  handles : (Sail_file.handle * string) list;
  splices : string list;
  inline_splice : bool;
}

(** Collect the input manifest from a live Sail invocation. *)
val model_sources :
  string -> Type_check.env -> (Arg.key * Arg.spec * Arg.doc) list -> source_manifest

(** [save path model sources] writes the model with its manifest, refusing a
    destination that is one of its inputs. *)
val save : string -> model -> (unit -> source_manifest) -> unit

(** Read a saved model and the inventory of its inputs, refusing it, with a
    message and exit code 2, if it was made by a different Sail executable,
    different other plugins, a different front end or from changed sources. *)
val load : string -> model * source_manifest
