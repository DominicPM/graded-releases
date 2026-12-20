(** Rewrites of lowered OCaml definitions that keep their meaning and
    evaluation order: native matches for saturated case helpers and option
    readers, constructors rebuilt from their own match, fields read where
    they are matched, and closures bound once outside the function that
    builds them. Each recognises the emitted body, never a library name. *)

type case_head = Handler of int | Field of int
(** What a case helper's branch applies to its fields: another parameter,
    or a field of one, by position. *)

type case_template = {arity : int; branches : (Ocaml_ir.constructor_form * int * case_head * int list) list}
(** A case helper's parameter count and, for each branch, its constructor
    and field count, and the handler or field it applies to the fields at
    the given positions. *)

val case_template : control:Graded.Search_control.t -> Ocaml_ir.definition -> case_template option
(** The template of a definition whose body is a case helper: it matches
    its last parameter, and each constructor selects its own handler,
    applied only to that constructor's fields. A pair's one case binds its
    fields, as a projection's does. *)

val unary_identity : control:Graded.Search_control.t -> Ocaml_ir.definition -> bool
(** Whether a definition is a native ABI identity, after parameter and
    result conversions and input normalisation; a source identity across a
    representation boundary is not one. *)

val reuse_matched_constructor : control:Graded.Search_control.t -> scrutinee:Ocaml_ir.expression ->
  form:Ocaml_ir.constructor_form -> fields:string list -> Ocaml_ir.expression -> Ocaml_ir.expression
(** A branch body with each rebuilding of the matched constructor from its
    bound fields, in their original order, replaced by the scrutinee, which
    a native match already owns. No field computation, external
    constructor call, record conversion or shadowed scrutinee is
    eliminated. *)

val strict_fields : control:Graded.Search_control.t -> parameters:string list -> Ocaml_ir.expression ->
  Ocaml_ir.expression
(** A body in which a record or pair with a field used once after a call of
    generated code, or in a closure, is read by projections where it is
    matched, so that the matched value does not keep its other fields live
    across the call. A variant of several fields stays matched. *)

val type_variables : Ocaml_ir.Names.t -> Ocaml_ir.ty -> Ocaml_ir.Names.t
(** The type variables of a type, added to those given. *)

val hoist_closures : control:Graded.Search_control.t -> parameters:string list -> Ocaml_ir.expression ->
  Ocaml_ir.expression
(** A body in which a closure that a local function builds from values bound
    outside it is bound once, just before the function, rather than built at
    each call. A closure is a value, so this runs nothing earlier; one that
    captures nothing is static and stays. *)

val inline_direct_helpers : control:Graded.Search_control.t -> multiple:bool -> linear_roots:bool ->
  ?reads:string list * string list * string list * string list ->
  ?division:string list * string list * string list -> ?arrays:Ocaml_array.representation ->
  Ocaml_ir.definition list -> Ocaml_ir.definition list * Ocaml_ir.Names.t
(** The definitions with saturated direct calls of case helpers and of
    option readers matched at once taken as native matches, every supplied
    computed operand still running in order before the selected branch.
    With [reads], the support module's read paths, reads matched at once
    test the slot instead of building an option; with [division], its
    division, quotient and remainder, a match of a division's pair that uses
    one component calls that component's operation. A record a branch
    rebuilds from the fields it matched is then shared, as the
    representation of the unit's [arrays] allows. With [linear_roots],
    setters also test for physical sharing in mixed exports. The second result names
    the option readers. *)
