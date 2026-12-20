(** The system as one module, for OCaml clients and interactive use.  The
    proof tools are included directly, and the modules listed below, the
    proof tools among them, are bound by name.  Declarations and parsing
    take explicit environments.  [make repl] opens this module in the OCaml
    toplevel with its printers installed. *)

include module type of Kernel

include module type of Syntax

include module type of Conversion

include module type of Logic

include module type of Matching

include module type of Dictionary_matching

include module type of Quantifier_conversion

include module type of Rewrite

include module type of Schemas

include module type of Tactics

include module type of Simp

module Kernel = Kernel

module Syntax = Syntax

module Conversion = Conversion

module Logic = Logic

module Matching = Matching

module Dictionary_matching = Dictionary_matching

module Quantifier_conversion = Quantifier_conversion

module Rewrite = Rewrite

module Schemas = Schemas

module Tactics = Tactics

module Simp = Simp

module Search = Search

module Iprover = Iprover

module Blast = Blast

module Rules = Rules

module Reasoner = Reasoner

module World = World

module Notation = Notation

module Subtype = Subtype

module Nat_representation = Nat_representation

module Unit_representation = Unit_representation

module Product_representation = Product_representation

module Tuple = Tuple

module Inductive = Inductive

module Datatype = Datatype

module Definition = Definition

module Datatype_spec = Datatype_spec

module Definition_spec = Definition_spec

module Ident = Ident

module Namespace = Namespace

module Relation_spec = Relation_spec

module Statement = Statement

module Command = Command

module Parser = Parser

module Printer = Printer

module Resolution = Resolution

module Clause = Clause

module Order = Order

module Search_control = Search_control

module Structure = Structure

module Type_class = Type_class

module Specification = Specification

module Quotient = Quotient

module Well_founded_definition = Well_founded_definition

module Syntax_context = Syntax_context

module Environment = Environment

module Bootstrap = Bootstrap

module Foundation = Foundation

module Theory = Theory

module Locale = Locale

module Theory_loader = Theory_loader

module Theory_document = Theory_document

module Proof_state = Proof_state

module Proof_check = Proof_check

module Proof_method = Proof_method

module Source = Source

module Diagnostic = Diagnostic

(** {1 Interactive display}

    Printers for the OCaml toplevel, installed by [make repl]. They print in
    the display context, which starts as the kernel's initial syntax and
    can be set to a theory's so that its constants and notation are shown
    as written there. *)

val display : Syntax_context.t -> unit
(** Print subsequent values in this syntax context. *)

val display_theory : Theory.t -> unit
(** Print subsequent values in the syntax context of this theory. *)

val pp_type : Format.formatter -> Kernel.simple_type -> unit
(** Print a type in the display context, as {!Printer.pp_type} does. *)

val pp_term : Format.formatter -> Kernel.term -> unit
(** Print a term in the display context, as {!Printer.pp_term} does. *)

val pp_thm : Format.formatter -> Kernel.thm -> unit
(** Print a theorem in the display context, as {!Printer.pp_thm} does. *)
