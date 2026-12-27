(** What the definitional packages say when they refuse.

    A package that derives a law and finds that the derivation reached
    another term than the one it was to reach refuses with both terms, so
    that the reader, or whoever fixes the package, sees where the two part
    instead of a bare statement that they differ. *)

open Kernel

val show : ?syntax:Syntax_context.t -> term -> string
(** A term as a refusal quotes it, with the notation of [syntax] (by default
    none) and its free variables printed as written. *)

val mismatch : ?syntax:Syntax_context.t -> string -> expected:term -> reached:term -> 'a
(** [mismatch reason ~expected ~reached] raises {!Refusal.Refused} with
    [reason], then the term a derivation was to reach and the term it
    reached: ["reason: expected E, but reached R"]. *)
