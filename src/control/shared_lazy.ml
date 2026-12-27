[@@@warning "+4"]

(** Values computed on first use, safe to force from several domains; see the
    interface. *)

type 'a state = Pending of (unit -> 'a) | Ready of 'a

type 'a t = 'a state Atomic.t

let make compute = Atomic.make (Pending compute)

let force value =
  match Atomic.get value with
  | Ready ready -> ready
  | Pending compute as pending ->
      let computed = compute () in
      (* Another domain may have stored its result first; that one stands. *)
      if Atomic.compare_and_set value pending (Ready computed) then computed
      else match Atomic.get value with
        | Ready ready -> ready
        | Pending _ -> computed
