(** Documentation for the translated declarations.

    The Arm machine-readable release carries no prose, so a docstring comes
    only from a table of entries written from the Arm Architecture
    Reference Manual. A declaration without an entry is translated all the
    same, with no generated sentence in place of one: it carries the
    prover's pragma {!allow} instead. A member without an entry has
    neither: its declaration's documentation or pragma covers it, and a
    pragma on the member would allow nothing. *)

(** Read entries from a tab-separated file of Sail name and docstring text,
    one to a line; lines starting with [#] are comments. A record field is
    keyed [Record.Field]. A bounded-width instance may have its own entry
    [Function.bounded]; absent an entry it remains undocumented. *)
val load : string -> unit

(** The entry for a Sail name. *)
val find : string -> string option

(** A docstring block for a text, wrapped at 80 columns and indented by
    [indent] spaces. *)
val docstring : ?indent:int -> string -> string

(** The pragma that exempts a declaration or member from the prover's
    documentation lint: [#\[allow(missing_documentation)\]]. *)
val allow : string

(** Whether a Sail name has an entry. *)
val documented : string -> bool

(** What precedes a declaration that has no entry: the pragma {!allow} on
    its own line, indented by [indent] spaces. *)
val undocumented : ?indent:int -> unit -> string

(** The documentation of a member, such as a field, of a declaration:
    the docstring of its entry, or nothing without one, since the
    declaration's documentation or pragma covers it. *)
val member : ?indent:int -> string -> string

(** The documentation of a Sail name: the docstring of its entry, with
    [detail] after the entry's text when given, or {!undocumented}. *)
val block : ?indent:int -> ?detail:string -> string -> string
