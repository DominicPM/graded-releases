[@@@warning "+4"]

(** Aliases contain kernel terms, never text to reparse in a caller's scope. *)
module Names = Shared_map.Make (String)
type t = Kernel.term Names.t
let empty = Names.empty
let find = Names.find_opt
let mem = Names.mem
let bindings = Names.bindings
(* Terms are compared up to alpha-equivalence, never structurally: their
    symbols carry certificates whose shape depends on history. *)
let agree refuse name left right = if Kernel.alpha_equal left right then left else refuse name
let add signature name value aliases =
  if not (Kernel.Signature.admits_term signature value) then
    Refusal.refuse "term abbreviation belongs to a different signature";
  let name = Ident.to_string name in
  let refuse name = Refusal.refuse ("conflicting term abbreviation " ^ name) in
  Names.update name (function None -> Some value | Some old -> Some (agree refuse name old value)) aliases
let merge tables =
  let refuse = Context_merge.refuse "term abbreviation" in
  List.fold_left (Names.union (fun name left right -> Some (agree refuse name left right))) Names.empty tables
let difference left right = if left == right then Names.empty else Names.filter (fun name _ -> not (Names.mem name right)) left
