(** Small list utilities used by the kernel.  Lists stand for finite sets
    where noted.  Every comparison is passed in: kernel values must not be
    compared polymorphically. *)

[@@@warning "+4"]

let rec subset ~compare l1 l2 =
  l1 == l2 ||
  match (l1, l2) with
  | [], _ -> true
  | _ :: _, [] -> false
  | h1 :: t1, h2 :: t2 ->
      let c = if h1 == h2 then 0 else compare h1 h2 in
      if c = 0 then subset ~compare t1 t2 else c > 0 && subset ~compare l1 t2

let rec strictly_sorted ~compare = function
  | first :: (second :: _ as rest) -> compare first second < 0 && strictly_sorted ~compare rest
  | [] | [ _ ] -> true

let rec replacement_for ~equal a l d =
  match l with [] -> d | (x, y) :: t -> if equal y a then x else replacement_for ~equal a t d

let merge_uniq ~compare l1 l2 =
  let rec merge l1 l2 =
    if l1 == l2 then l1
    else
      match (l1, l2) with
      | [], l | l, [] -> l
      | h1 :: t1, h2 :: t2 ->
          let c = if h1 == h2 then 0 else compare h1 h2 in
          if c = 0 then
            let rest = merge t1 t2 in
            if rest == t1 then l1 else if rest == t2 then l2 else h1 :: rest
          else if c < 0 then
            let rest = merge t1 l2 in
            if rest == t1 then l1 else h1 :: rest
          else
            let rest = merge l1 t2 in
            if rest == t2 then l2 else h2 :: rest in
  if subset ~compare l2 l1 then l1 else if subset ~compare l1 l2 then l2 else merge l1 l2
