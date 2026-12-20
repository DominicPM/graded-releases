[@@@warning "+4"]

open Kernel

type t = (module Term_view.S with type ty = simple_type and type term = term)

let make ~note ~signature ~numerals ~evaluate : t =
  (module struct
    type ty = simple_type
    type nonrec term = term
    let type_constructor name arguments = make_type signature (name, arguments)
    let function_type domain range = Syntax.make_function_type (domain, range)
    let constant name ty = make_constant_at_type signature (name, ty)
    let apply f x = make_application (f, x)
    let numeral ty decimal = match Evaluation.numeral_term numerals ty decimal with
      | Some term -> term
      | None -> Term_view.refuse ("no numeral of the type denotes " ^ decimal)
    let evaluate = evaluate
    let head term = match Syntax.strip_applications term with
      | Constant (symbol, _), arguments -> Some (symbol.name, arguments)
      | (Variable _ | Application _ | Abstraction _), _ -> None
    let decimal = Evaluation.numeral_decimal numerals
    let note = note
  end)
