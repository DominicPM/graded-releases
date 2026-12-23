(** What checking theories prints on standard error, shared by [graded_cli]'s
    commands: colour where the terminal shows it, each theory's warnings, and
    every failure of a closure with what it kept from being checked. *)

val use_color : unit -> bool
(** Whether standard error is a terminal that shows colour: never with
    [NO_COLOR] set to anything but the empty string, or a [dumb] terminal,
    always with [CLICOLOR_FORCE=1]. *)

val style : bool -> string -> string -> string
(** [style color code text] is [text] in the SGR [code], such as ["32"] for
    green, when [color]; otherwise [text]. *)

type warned = {
  warnings : int;  (** Warnings and errors among the theories' diagnostics, not counting information. *)
  undocumented : int;  (** Declarations and theories without documentation, when it is required. *)
}

val collect : require_documentation:bool -> Graded.Theory_document.checked -> Graded.Diagnostic.t list * warned
(** What {!warnings} prints of one checked theory, in order, and how many
    of each kind it is. *)

val report : display:(string -> string) -> color:bool -> (Graded.Diagnostic.t list * warned) list -> warned
(** Print what {!collect} found of each theory, in the order given, and
    return the totals. *)

val warnings : display:(string -> string) -> color:bool -> require_documentation:bool ->
  (Graded.Theory_name.t * Graded.Theory_document.checked) list -> warned
(** Print the warnings of each checked theory, in the order given, and, when
    [require_documentation], each declaration and theory without
    documentation; return how many of each were printed. *)

val partition : (Graded.Theory_name.t * Graded.Theory_loader.status) list ->
  (Graded.Theory_name.t * Graded.Diagnostic.t) list * (Graded.Theory_name.t * Graded.Theory_name.t) list
(** The theories of a checked closure that failed, with their diagnostics,
    and those it kept from being checked, with the failed import that did. *)

val failures : display:(string -> string) -> color:bool -> (Graded.Theory_name.t * Graded.Theory_loader.status) list ->
  (Graded.Theory_name.t * Graded.Diagnostic.t) list * (Graded.Theory_name.t * Graded.Theory_name.t) list
(** Print every theory of a checked closure that failed, with its source
    frame, then each theory it kept from being checked and the failed import
    that did; return the failures and the theories not checked, each with
    that import. *)

val crashed : Graded.Diagnostic.t -> bool
(** Whether a failure is a defect of the checker rather than of the theory:
    an exception escaped the checking of a command. *)

val diagnostic_json : display:(string -> string) -> Graded.Diagnostic.t -> Graded_wire.Json.t
(** A diagnostic as the language server publishes it (see
    [docs/editor-protocol.md]): [range] in zero-based lines and UTF-16
    columns, [severity] from 1 (error) to 4 (hint), [code], [message] and
    [relatedInformation], with the [file] it lies in, as [display] names it,
    added. *)

val json_report : display:(string -> string) -> theories:Graded.Theory_name.t list -> exit_status:int -> checked:int ->
  diagnostics:Graded.Diagnostic.t list -> blocked:(Graded.Theory_name.t * Graded.Theory_name.t) list -> Graded_wire.Json.t
(** What [graded_cli check --format json] prints instead of its text: the
    [format] version, the [theories] asked for, the [exitStatus] of the
    command, how many theories were [checked], every diagnostic as
    {!diagnostic_json} gives it, and each theory [notChecked] with the
    import that failed. *)
