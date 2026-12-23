[@@@warning "+4"]

(** The refusal to publish; see the interface. *)

exception Failed of string

let fail message = raise (Failed message)

let () = Printexc.register_printer (function Failed message -> Some message | _ -> None)
