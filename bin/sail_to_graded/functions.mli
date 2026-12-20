(** Graded definitions for Sail functions.

    A function becomes a [def], or a measured recursive [fun], whose parameters keep their Sail names, as
    the encoding diagrams and the pseudocode use them. A width variable of
    a bit-vector parameter or result becomes a type variable of the
    dimension class; an integer parameter that only gives such a width is
    dropped, since the width is read from the word's type. An integer
    parameter is a natural number when Sail's constraints prove it
    non-negative. A function that reads or changes the machine, or that
    may throw, fail or leave a value UNKNOWN, is a computation of the
    model's monad, [machine]; every other function is pure. Irrefutable
    constructor parameters are preserved as case analyses of named
    arguments; refutable constructor parameters remain unsupported. *)

open Libsail

(** Record how callers see a function before any body is translated: its
    Graded name, the parameters it keeps and whether it is a computation.
    A function that only tests a feature, such as [HaveTME], is recorded
    as that test instead. [recursive] admits changing signature widths as
    runtime bitvectors in a function with a checked recursion limit. *)
val declare : ?recursive:bool -> Type_check.Env.t -> Type_check.tannot Ast.fundef -> unit

(** Record a pure source body for conservative call-site inlining. *)
val declare_inline : Type_check.tannot Ast.fundef -> unit

(** Record how callers see a function that the model declares without a
    body, such as one whose definition lies outside the translated part, by
    its type and whether Sail's effect inference finds it pure. *)
val declare_external : Type_check.Env.t -> pure:bool -> Ast.id -> unit

(** A translated definition: its Graded text, with its docstring, and, for
    one with widths bounded at run time ({!Types.bound_widths}), their type
    variables and the width that holds them, and the theories whose
    declarations its text uses. *)
type decoder_part = {
  part_name : string;
  part_text : string;
  references : string list;
}

type definition = {
  graded_name : string;
  text : string;
  decoder_parts : decoder_part list;
  bounded : string option;
  imports : string list;
  equality : Ast.kid list;
}

(** Why a function is left out: the reason its translation is refused,
    and whether its body names widths known only at run time, so that the
    reason is that of its translation with them bounded. *)
type refusal = { reason : string; run_time_widths : bool }

(** The translation of a function definition, or the reason it cannot yet
    be expressed idiomatically. A function whose body names widths that
    its signature does not, known only at run time, as [bits('len)] for
    [let 'len = Min(len, N - shift)], first uses the bounded representation.
    Sail checks that every use fits a holding width. If that translation
    fails, supported operations can instead use bitvectors with value-level
    widths. The fallback changes only body-local widths.

    With [recursive=true], produce a [fun] for structural descent on a
    list or for a checked Sail integer recursion limit. The caller must
    exclude mutually recursive groups. [named_choice] gives a checked
    implementation-defined integer a named environment request. *)
val definition : ?recursive:bool -> ?named_choice:bool -> Type_check.Env.t ->
  Type_check.tannot Ast.fundef -> (definition, refusal) result

(** Translate a function for the selected runtime signature widths. Each
    selected width is supplied before the usual arguments. Holding instances
    reuse the ordinary definition when its body is invariant. *)
val instance : Terms.instance_kind -> Type_check.Env.t -> Type_check.tannot Ast.fundef ->
  Ast.kid list -> Terms.instance * definition option

(** The Graded text of a top-level constant [let x : t = e], with its
    docstring, or the reason it cannot be expressed. *)
val constant : environment:Type_check.Env.t -> Type_check.tannot Ast.pat ->
  Type_check.tannot Ast.exp -> (string, string) result

(** The theories whose declarations the text of each translated constant
    uses, by the constant's Sail name, as of its latest translation. *)
val constant_imports : (string, string list) Hashtbl.t

(** Emit one computation that runs explicit register initializers in the
    supplied declaration order. Report the registers whose initializers
    could not be translated. *)
val initialization :
  (Ast.id * Ast.typ * Type_check.tannot Ast.exp) list ->
  (string * string list, (Ast.id * string) list) result

(** A finite set explicitly given for a numeric quantifier variable, before
    any additional constraints are applied. *)
val finite_values : Ast.typquant -> Ast.kid -> Nat_big_num.num list option

(** Forget cached register widths from the previous model. *)
val reset_model : unit -> unit

(** Select exactly the rewritten Sail names eligible for independent
    decoder pieces and set their minimum number of alternatives. *)
val configure_decoder_parts : minimum:int -> string list -> unit
