open Kernel

module type Equality = sig
  val equal : term -> term -> bool
end

module type S = sig
  type 'a t
  val create : ?recent:int -> ?retained:int -> unit -> 'a t
  val find_opt : 'a t -> term -> 'a option
  val replace : 'a t -> term -> 'a -> unit
  val retain : 'a t -> term -> 'a -> unit

  module Recent : sig
    type 'a t
    val create : int -> 'a t
    val find_opt : 'a t -> term -> 'a option
    val replace : 'a t -> term -> 'a -> unit
  end
end

module Make (Key : Equality) = struct
  module Table = Hashtbl.Make (struct
    type t = term
    let equal left right = left == right || Key.equal left right
    let hash = term_hash
  end)

  module Recent = struct
    (* The entries of the latest [count] keys written, and those keys in the
       order written, the oldest at [next] once the ring is full. *)
    type 'a t = {
      count : int;
      table : 'a Table.t;
      mutable ring : term option array option;
      mutable next : int;
    }

    let create count =
      if count < 1 then invalid_arg "a memo keeps at least one recent entry";
      { count; table = Table.create 16; ring = None; next = 0 }

    let find_opt recent t = Table.find_opt recent.table t

    let replace recent t value =
      if Table.mem recent.table t then Table.replace recent.table t value
      else begin
        let ring = match recent.ring with
          | Some ring -> ring
          | None -> let ring = Array.make recent.count None in recent.ring <- Some ring; ring in
        Option.iter (Table.remove recent.table) ring.(recent.next);
        ring.(recent.next) <- Some t;
        recent.next <- (recent.next + 1) mod recent.count;
        Table.replace recent.table t value
      end
  end

  (* The entries the caller retains, at most [capacity] of them: once there
     are as many, a further entry is not retained, and those retained stay. *)
  module Retained = struct
    type 'a t = { capacity : int; table : 'a Table.t }

    let create capacity = { capacity; table = Table.create 16 }

    let find_opt retained t = Table.find_opt retained.table t

    let retain retained t value =
      if Table.mem retained.table t || Table.length retained.table < retained.capacity then
        Table.replace retained.table t value
  end

  (* Entries held while their keys are reachable, found by identity only. *)
  module Live = Ephemeron.K1.Make (struct
    type t = term
    let equal = ( == )
    let hash = node_hash
  end)

  type 'a t = { recent : 'a Recent.t; retained : 'a Retained.t option; live : 'a Live.t }

  let create ?(recent = 1 lsl 16) ?(retained = 0) () =
    if retained < 0 then invalid_arg "a memo cannot retain a negative number of entries";
    { recent = Recent.create recent;
      retained = (if retained = 0 then None else Some (Retained.create retained));
      live = Live.create 64 }

  let find_opt memo t =
    match Recent.find_opt memo.recent t with
    | Some _ as found -> found
    | None ->
        let retained = match memo.retained with
          | Some retained -> Retained.find_opt retained t
          | None -> None in
        match retained with
        | Some value as found -> Recent.replace memo.recent t value; found
        | None -> (
            match Live.find_opt memo.live t with
            | Some value as found -> Recent.replace memo.recent t value; found
            | None -> None)

  let replace memo t value =
    Recent.replace memo.recent t value;
    Live.replace memo.live t value

  let retain memo t value =
    Recent.replace memo.recent t value;
    Option.iter (fun retained -> Retained.retain retained t value) memo.retained;
    Live.replace memo.live t value
end
