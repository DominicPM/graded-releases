(** The work hook's inline support module for OCaml exports.

    An export whose OCaml option [step_inline] names the scope-counter
    contract calls [Work_hook.step] wherever it would call its configured
    hook. That support function counts a step without a call when the
    hook's module, such as [Solver_control], says the current scope is the
    calling domain's and its batch is not full, and otherwise calls the
    hook, which then counts the step exactly as the inline count would. *)

val module_name : string
(** ["Work_hook"], the support module's name. *)

val contract : string
(** ["scope-counter"], the contract's name in a profile. *)

val implementation : hook:string -> string
(** The support module, given the hook's path as the unit spells it, such as
    ["Solver_control.step"]. Its module also provides [current],
    [domain_state], [batch] and the [entry] and [counter] fields that
    [Solver_control] documents. *)

val assumption : string -> string
(** The manifest assumption the support module adds, given the hook's path. *)
