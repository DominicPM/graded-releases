(** Pure ML proof tools. Declarations and parsing take explicit environments. *)

include Kernel
include Syntax
include Conversion
include Logic
include Matching
include Dictionary_matching
include Quantifier_conversion
include Rewrite
include Schemas
include Tactics
include Simp

(** {2 The modules}

    The included modules are also bound, so that a name can be qualified
    where that reads better or where two modules share it. *)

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

(** {1 Interactive display} *)

let current = Atomic.make Logical_syntax.initial

let display context = Atomic.set current context

let display_theory theory = display (Theory.syntax theory)

let options () = Printer.options (Atomic.get current)

let pp_type fmt ty = Printer.pp_type (options ()) fmt ty

let pp_term fmt tm = Printer.pp_term (options ()) fmt tm

let pp_thm fmt th = Printer.pp_thm (options ()) fmt th
