open Kernel

let show ?(syntax = Syntax_context.empty) term =
  Printer.string_of_term { (Printer.options syntax) with fixed = free_variables term } term

let mismatch ?syntax reason ~expected ~reached =
  Refusal.refuse (Printf.sprintf "%s: expected %s, but reached %s" reason (show ?syntax expected) (show ?syntax reached))
