[@@@warning "+4"]

open Kernel
open Conversion

let beta_eta = then_conversion beta_normalise_conversion Matching.eta_conversion

let by_conversion normalize expected theorem =
  if alpha_equal expected (conclusion theorem) then theorem
  else equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize theorem)

let by_normal expected theorem = by_conversion beta_eta expected theorem
