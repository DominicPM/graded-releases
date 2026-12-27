[@@@warning "+4"]

open Kernel

type inferred_type = { ty : simple_type; flexible : simple_type list }

type occurrence_kind = Variable of {implicit : bool; resembles : string option; inferred : inferred_type option}
  | Constant of string | Type_constructor of string
  | Type_alias of string * simple_type list option
  | Type_variable of string option
  | Notation of string | Fact of string
  | Application of string * written
  | Lambda of written
  | Notated of Mixfix.t * written
  | Qualified of string * qualified
  | Parentheses of (delimited:(removed:Source.range list -> bool) -> budget:int -> Parentheses.redundant list * int)

and qualified = Constant_name of written | Fact_name of (unit -> string option)

and written = {
  elaborated : term option Lazy.t;
  displayed : (term * (string * string) list) option Lazy.t;
      (** That term with a variable in place of each abbreviation the source
          wrote in it, and the spelling of each such variable, [?x] or
          [...]: what to display so as to keep the abbreviations, whose
          values the term as elaborated holds. *)
  place : Source.range;
  rewritten : string -> term list;
  syntax : Syntax_context.t;
  namespace : Namespace.t;
}

type occurrence = { range : Source.range; kind : occurrence_kind }

type member = { entity : Documentation.entity; range : Source.range; documentation : Documentation.block option; pragmas : Pragma.t list }

type obtained_group = { range : Source.range; annotation : Source.range option; separator : Source.range option }
type obtained_fact = { range : Source.range; separator : Source.range option }
type obtained_case = { groups : obtained_group list; facts : obtained_fact list }

(** The class header is elaborated before its local definitions. *)
type instance_operation = { operation : Ident.t; ty : simple_type; superclass : bool }
type instance_header = {
  instance_name : Ident.t;
  instance_class : Ident.t;
  instance_head : simple_type;
  instance_context : term list;
  instance_operations : instance_operation list;
}
