open Kernel

module type Equality = sig
  val equal : term -> term -> bool
end

module type S = sig
  type 'a t
  val create : ?recent:int -> unit -> 'a t
  val find_opt : 'a t -> term -> 'a option
  val replace : 'a t -> term -> 'a -> unit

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

  (* Entries held while their keys are reachable, found by identity only. *)
  module Live = Ephemeron.K1.Make (struct
    type t = term
    let equal = ( == )
    let hash = node_hash
  end)

  type 'a t = { recent : 'a Recent.t; live : 'a Live.t }

  let create ?(recent = 1 lsl 16) () = { recent = Recent.create recent; live = Live.create 64 }

  let find_opt memo t =
    match Recent.find_opt memo.recent t with
    | Some _ as found -> found
    | None -> (
        match Live.find_opt memo.live t with
        | Some value as found -> Recent.replace memo.recent t value; found
        | None -> None)

  let replace memo t value =
    Recent.replace memo.recent t value;
    Live.replace memo.live t value
end
