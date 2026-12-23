[@@@warning "+4"]

(** Monotonic deadlines over [Mtime_clock]; see the interface. *)

type t = At of Mtime.t | Never

let never = Never

let after seconds =
  if Float.is_nan seconds then invalid_arg "Deadline.after: not a number";
  let now = Mtime_clock.now () in
  if seconds <= 0. then At now
  else match Mtime.Span.of_float_ns (seconds *. 1e9) with
    | None -> Never
    | Some span -> (match Mtime.add_span now span with Some instant -> At instant | None -> Never)

let expired = function
  | Never -> false
  | At instant -> not (Mtime.is_earlier (Mtime_clock.now ()) ~than:instant)

let remaining = function
  | Never -> infinity
  | At instant ->
      let now = Mtime_clock.now () in
      if Mtime.is_later now ~than:instant then 0.
      else Mtime.Span.to_float_ns (Mtime.span now instant) /. 1e9

let earlier left right = match left, right with
  | Never, deadline | deadline, Never -> deadline
  | At a, At b -> if Mtime.is_earlier a ~than:b then left else right

type timer = Mtime_clock.counter

let start = Mtime_clock.counter

let elapsed timer = Mtime.Span.to_float_ns (Mtime_clock.count timer) /. 1e9
