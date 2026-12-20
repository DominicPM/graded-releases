(** The handler of [register separation_entailment]: it checks the terms of
    a separation logic by role and places each law by the shape of its
    statement over them, as {!Sep_vocabulary} describes the roles and
    shapes. *)

include Registration_handler.S
