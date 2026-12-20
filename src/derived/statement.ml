(** Theorem statements with explicit local and implicit universal parameters;
    see the interface. *)

[@@@warning "+4"]
open Kernel

type t = { fixed : term list; parameters : term list; body : term }

let make ?(fixed = []) body =
  if not (type_equal (type_of body) prop_type) then Refusal.refuse "statement: expected a proposition";
  if not (List.for_all is_variable fixed)
     || List.length (List.sort_uniq term_compare fixed) <> List.length fixed then
    Refusal.refuse "statement: fixed parameters must be distinct variables";
  let rec collect pending seen acc =
    match pending with
    | [] -> List.rev acc
    | (Variable _ as v, bound) :: rest ->
        if Syntax.term_member v bound || Syntax.term_member v seen then collect rest seen acc
        else collect rest (v :: seen) (v :: acc)
    | (Constant _, _) :: rest -> collect rest seen acc
    | (Application (f, x, _), bound) :: rest -> collect ((f, bound) :: (x, bound) :: rest) seen acc
    | (Abstraction (v, b, _), bound) :: rest -> collect ((b, var_term v :: bound) :: rest) seen acc
  in
  { fixed; parameters = collect [(body, [])] fixed []; body }

let conclusion statement = Syntax.make_iterated_forall (statement.parameters, statement.body)

(** Several conclusions share one local parameter and assumption context. *)
type local = {
  parameters : Kernel.term list;
  implicit_parameters : Kernel.term list;
  premises : (string * Kernel.term) list;
  conclusions : (string * Kernel.term) list;
  open_types : Kernel.simple_type list;
      (** The type variables inference left open: nothing written fixes them,
          and they are named apart from the context's. *)
}
