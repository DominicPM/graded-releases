(** Presentation order for native generic parameters. *)
val names : ?control:Graded.Search_control.t -> Graded.Kernel.simple_type -> string list
(** Distinct source variable names in first-occurrence order, traversing type
    arguments from left to right. These names grant no representation authority. *)
