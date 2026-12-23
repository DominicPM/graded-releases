[@@@warning "+4"]

type representation = Persistent | Linear

let module_name = function Persistent -> "Persistent_array" | Linear -> "Linear_array"
let path representation item = [module_name representation; item]

(* The text below is laid out as ocamlformat's default profile lays it out,
   so that the module is its fixed point whichever parts an export uses. *)

(* The items of a signature or structure, each indented two columns and
   without a final newline, separated as ocamlformat separates them:
   consecutive items of one line each and of the same kind by a newline,
   all others by an empty line. An empty item is absent. *)
let items parts =
  let single text = not (String.contains text '\n') in
  let kind text = Graded.Internal_error.head (String.split_on_char ' ' (String.trim text)) in
  let rec join = function
    | first :: (second :: _ as rest) ->
        first ^ (if single first && single second && kind first = kind second then "\n" else "\n\n") ^ join rest
    | [last] -> last
    | [] -> "" in
  join (List.filter (( <> ) "") parts)

let common = [{|  type 'a t
  (** An array of entries of type ['a], indexed from zero. *)|}; {|  val of_list : 'a list -> 'a t
  (** The array of a list's entries, in order. *)|}; {|  val to_list : 'a t -> 'a list
  (** The entries of an array, in index order. *)|}; {|  val length : 'a t -> int
  (** The number of entries. *)|}; {|  val get : 'a t -> int -> 'a option
  (** The entry at an index, absent at or beyond the end. *)|}; {|  val set : 'a t -> int -> 'a -> 'a t
  (** The array with the entry at an index replaced, unchanged at or beyond the
      end. *)|}; {|  val push : 'a t -> 'a -> 'a t
  (** The array with an entry appended. *)|}; {|  val make : int -> 'a -> 'a t
  (** A number of copies of an entry. *)|}; {|  val fold : ('b -> 'a -> 'b) -> 'b -> 'a t -> 'b
  (** The entries combined from the left, in index order, starting from an
      initial value. *)|}]

(* A read whose absence is tested at once tests the index instead. *)
let reads_signature = [{|  val within : 'a t -> int -> bool
  (** Whether an index is below the length. *)|}; {|  val entry : 'a t -> int -> 'a
  (** The entry at an index that [within] admits, which the generated read has
      just tested; a linear array does not test it again. *)|}]

(* A read whose entry is taken at once, or a value at hand otherwise,
   takes both in one call. *)
let defaults_signature = [{|  val entry_or : 'a t -> int -> 'a -> 'a
  (** The entry at an index, or the given value at or beyond the end. *)|}]

(* The operations on arrays a root's call owns, each of which the generated
   code provides only where it uses it. *)
let owned_items = ["owned_of_list"; "owned_make"; "owned_set"; "owned_push"; "owning";
                   "scoped_make"; "scoped_of_list"; "scoped_fold"]

let owned_signature owned = List.filter_map (fun (item, text) ->
    if List.mem item owned then Some text else None) [
    "owned_of_list", {|  val owned_of_list : 'a list -> 'a t
  (** [of_list], owned by the running call. *)|};
    "owned_make", {|  val owned_make : int -> 'a -> 'a t
  (** [make], owned by the running call. *)|};
    "owned_set", {|  val owned_set : 'a t -> int -> 'a -> 'a t
  (** [set], taking the running call's own copy of an array that the call does
      not own. *)|};
    "owned_push", {|  val owned_push : 'a t -> 'a -> 'a t
  (** [push], taking the running call's own copy of an array that the call does
      not own. *)|};
    "scoped_make", {|  val scoped_make : bool -> int -> 'a -> 'a t
  (** [make], owned only on a linear path. *)|};
    "scoped_of_list", {|  val scoped_of_list : bool -> 'a list -> 'a t
  (** [of_list], owned only on a linear path. *)|};
    "scoped_fold", {|  val scoped_fold : bool -> ('b -> 'a -> 'b) -> 'b -> 'a t -> 'b
  (** [fold], omitting the snapshot only on a linear path. *)|};
    "owning", {|  val owning : (unit -> 'b) -> 'b
  (** The value of a root's body, computed as one call of the root, which owns
      the arrays built and taken for it until it returns. *)|}]

(* A linear array can also be copied, for a root's entry to update its own
   copy of an array its caller keeps. *)
let signature ?(owned = []) ~reads ~defaults representation =
  "sig\n" ^ items (common @ (if reads then reads_signature else []) @ (if defaults then defaults_signature else [])
                   @ owned_signature owned
                   @ (match representation with
                     | Persistent -> []
                     | Linear -> [{|  val copy : 'a t -> 'a t
  (** A new array of the same entries. *)|}])) ^ "\nend"

let documentation = function
  | Persistent -> {|(** Persistent arrays. Every version of an array remains a valid value, and the
    version most recently used holds the shared entries, so reading, replacing
    and appending at the latest version take constant time; using an older
    version first reverts the shared entries to it. A version is not used from
    two domains at once. *)
|}
  | Linear -> {|(** Arrays updated in place. The export uses every array it updates once, so no
    holder of an array sees an update made through another: reading, replacing
    and appending take constant time. An array is not used from two domains at
    once. *)
|}

(* A call of the step hook, as the first line or lines of a body indented
   by the given number of columns: on one line where it fits within the
   margin, and otherwise with the call, and then its argument, on lines of
   their own. *)
let poll step indent = match step with
  | None -> ""
  | Some step ->
      let open Pretty in
      let call = group (text step ^^ nest 2 (space ^^ text "()")) in
      let binding = group (text "let () =" ^^ nest 2 (space ^^ call) ^^ space ^^ text "in") in
      String.split_on_char '\n' (render ~width:(80 - indent) binding)
      |> List.map (fun line -> String.make indent ' ' ^ line ^ "\n") |> String.concat ""

(* The slots of either representation, and their accesses. A linear array
   is such a record; the current version of a persistent array holds one.
   While [immediate] holds, every slot holds an immediate, and the slots
   are read and written as [int]s: see the comment that heads
   [Linear_array]. *)
let slot_record name = "  type 'a " ^ name ^ {| = {
    mutable slots : 'a array;
    mutable length : int;
    mutable immediate : bool;
  }|}

let slot_accesses = [{|  let[@inline] is_immediate entry = Obj.is_int (Obj.repr entry)|}; {|  (* The slots as [int]s, used only while every slot holds one. *)
  let[@inline] words (slots : 'a array) : int array = Obj.magic slots|}; {|  let[@inline] read entries index : 'a =
    if entries.immediate then
      Obj.magic (Array.unsafe_get (words entries.slots) index)
    else Array.unsafe_get entries.slots index|}; {|  (* Once the slots are not immediate, a store tests the flag and stores
     through the generic path, without storing the flag again. *)
  let[@inline] write entries index entry =
    if entries.immediate && is_immediate entry then
      Array.unsafe_set (words entries.slots) index (Obj.magic entry : int)
    else begin
      if entries.immediate then entries.immediate <- false;
      Array.unsafe_set entries.slots index entry
    end|}]

let persistent ?step ?(owned = []) ~reads ~defaults () =
  let poll = poll step in
  let owning = owned <> [] in
  let uses item = List.mem item owned in
  let link = match step with None -> "" | Some _ -> " as link" in
  let resumed body = match step with
    | None -> body
    | Some _ ->
        "        if !version != link then reroot version\n        else\n" ^
        (String.split_on_char '\n' body |> List.map (function "" -> "" | line -> "  " ^ line)
         |> String.concat "\n") in
  let differences = {|    | Set (index, entry, next)|} ^ link ^ {| ->
        let entries = reroot next in
|} ^ resumed {|        let previous = read entries index in
        let current = !next in
        let reversed = Set (index, previous, version) in
        write entries index entry;
        version := current;
        next := reversed;
        entries
|} ^ {|    | Pushed (entry, next)|} ^ link ^ {| ->
        let entries = reroot next in
|} ^ resumed {|        let current = !next in
        let reversed = Popped version in
        append entries entry;
        version := current;
        next := reversed;
        entries
|} ^ {|    | Popped next|} ^ link ^ {| ->
        let entries = reroot next in
|} ^ resumed {|        let entry = read entries (entries.length - 1) in
        let current = !next in
        let reversed = Pushed (entry, version) in
        pop entries;
        version := current;
        next := reversed;
        entries|} in
  let reached = {|    match !version with
    | Current entries -> entries
|} ^ (if owning then {|    | Owned (entries, _) -> entries
|} else "") in
  documentation Persistent ^ "module " ^ module_name Persistent ^ " : " ^ signature ~owned ~reads ~defaults Persistent
  ^ " = struct\n" ^ items ([{|  (* The current version holds the entries; every other version is a
     difference from a version nearer the current one. Rerooting at a
     version applies the differences on its way and reverses each one, so
     the version left behind becomes a difference from the new current one.
     Allocate the replacement links before changing the entries: failed
     allocation must leave every version valid. After an entries mutation,
     installing the prepared links neither allocates nor polls. Rerooting
     ends with the [Current] node in the version it reached, so making
     another version current moves that node instead of building one.|} ^ (match step with
  | None -> ""
  | Some _ -> {|
     A hook in a recursive walk may reroot an ancestor: restart through the
     polled entry if its captured link changed before the walk returned.|}) ^ {|

     The current version's entries are the first [length] of its [slots],
     as in [Linear_array], whose comment explains [immediate]. Every version
     of an array shares one such record. Only appending replaces its slots,
     by more, so they never shrink: rerooting through an append
     restores a length they have held before and never grows them, and only
     [push] allocates slots, before it changes anything. The slots beyond
     the length are never read, and hold no value but the immediate 0,
     except in a flat float array.|} ^ (if not owning then "" else {|

     An owned version holds entries of its own, which no other version
     shares, and no difference leads to it. It belongs to the call of a root
     that built it, or that copied it from another version, and while that
     call is live only one holder in the program uses it, so updating or
     appending changes its entries and returns it. A call stops being live
     when its root returns or raises, so that its caller keeps only arrays
     that every later update preserves, and while a root entered within it
     runs, so that an array reaching that root through external code is
     never changed behind the code that holds it. Any other update of an
     owned version makes its entries those of a new current version, from
     which it becomes a difference.|}) ^ " *)\n" ^ slot_record "entries";
  {|  type 'a t = 'a version ref

  and 'a version =
    | Current of 'a entries
|} ^ (if owning then {|    | Owned of 'a entries * call
|} else "") ^ {|    | Set of int * 'a * 'a t
    | Pushed of 'a * 'a t
    | Popped of 'a t|} ^ (if owning then {|

  (* A root's call, which is live from its entry until its exit except while
     a root entered within it runs. *)
  and call = { mutable live : bool }|} else "")]
  @ slot_accesses @ [{|  (* Growing the slots geometrically keeps appending amortised constant
     time: twice as many up to 512 and half as many again beyond, as
     [Dynarray] grows. The new slots hold the immediate 0, which keeps
     nothing alive and leaves the slots immediate, except that a float
     fills a flat float array, which holds no pointer. *)
  let append entries entry =
    let length = entries.length in
    if length = Array.length entries.slots then begin
      let float_entry = Obj.tag (Obj.repr entry) = Obj.double_tag in
      let filler = if float_entry then entry else Obj.magic 0 in
      let size =
        if length <= 512 then max 8 (2 * length) else length + (length / 2)
      in
      let slots = Array.make size filler in
      Array.blit entries.slots 0 slots 0 length;
      entries.slots <- slots
    end;
    write entries length entry;
    entries.length <- length + 1|}; {|  (* Removing the last entry clears its slot, so that the slot keeps
     nothing alive; a flat float array holds no pointer and is left as it
     is. *)
  let pop entries =
    let last = entries.length - 1 in
    entries.length <- last;
    if Obj.tag (Obj.repr entries.slots) <> Obj.double_array_tag then
      write entries last (Obj.magic 0)|};
  {|  let rec reroot version =
|} ^ (match step with
  | None -> reached ^ differences
  | Some _ -> reached ^ {|    | _ ->
|} ^ poll 8 ^ {|        reroot_after_poll version

  (* Each difference descended is one charged step of the walk; the current
     version is reached without one. Only the first node was already
     observed. Descending any difference still uses [reroot], so restoration
     never bypasses a long walk's hooks. *)
  and reroot_after_poll version =
|} ^ reached ^ differences);
  (if not owning then {|  (* The entries of the current version without a call; any other version
     is rerooted. *)
  let[@inline] current version =
    match !version with Current entries -> entries | _ -> reroot version|} else {|  (* The entries of the current or an owned version without a call; any
     other version is rerooted. *)
  let[@inline] current version =
    match !version with
    | Current entries | Owned (entries, _) -> entries
    | _ -> reroot version|})]
  @ (match step with
    | None -> [{|  let of_list values =
    let slots = Array.of_list values in
    let immediate = List.for_all is_immediate values in
    ref (Current { slots; length = Array.length slots; immediate })|}; {|  let to_list version =
    let entries = current version in
    List.init entries.length (fun index -> read entries index)|}]
    | Some _ -> [{|  let of_list values =
    match values with
    | [] -> ref (Current { slots = [||]; length = 0; immediate = true })
    | first :: _ ->
        let length = List.length values in
        let slots = Array.make length first in
        let immediate = ref true in
        List.iteri
          (fun index value ->
|} ^ poll 12 ^ {|            if not (is_immediate value) then immediate := false;
            slots.(index) <- value)
          values;
        ref (Current { slots; length; immediate = !immediate })|}; {|  let to_list version =
    let size = (current version).length in
    List.init size (fun index ->
|} ^ poll 8 ^ {|        read (reroot_after_poll version) index)|}])
  @ [{|  let length version = (current version).length|}; {|  let get version index =
    let entries = current version in
    if 0 <= index && index < entries.length then Some (read entries index)
    else None|}]
  @ (if reads then [{|  let within version index =
    let entries = current version in
    0 <= index && index < entries.length|}; {|  (* Only under [within], which the generated read tests just before at the
     same version. *)
  let entry version index = read (current version) index|}] else [])
  @ (if defaults then [{|  let entry_or version index default =
    let entries = current version in
    if 0 <= index && index < entries.length then read entries index else default|}] else [])
  @ (if not owning then [{|  let set version index entry =
    let entries = current version in
    if index < 0 || index >= entries.length then version
    else
      let updated = ref !version in
      let previous = Set (index, read entries index, updated) in
      write entries index entry;
      version := previous;
      updated|}; {|  let push version entry =
    let entries = current version in
    let updated = ref !version in
    let previous = Popped updated in
    append entries entry;
    version := previous;
    updated|}] else [{|  (* The node of a version holding the entries, for the version that
     replaces it: an owned one's entries become current. *)
  let holding version entries =
    match !version with Owned _ -> Current entries | node -> node|}; {|  let set version index entry =
    match !version with
    | Owned (entries, call) when call.live ->
        if 0 <= index && index < entries.length then write entries index entry;
        version
    | _ ->
        let entries = current version in
        if index < 0 || index >= entries.length then version
        else
          let updated = ref (holding version entries) in
          let previous = Set (index, read entries index, updated) in
          write entries index entry;
          version := previous;
          updated|}; {|  let push version entry =
    match !version with
    | Owned (entries, call) when call.live ->
        append entries entry;
        version
    | _ ->
        let entries = current version in
        let updated = ref (holding version entries) in
        let previous = Popped updated in
        append entries entry;
        version := previous;
        updated|}])
  @ (match step with
    | None -> [{|  let make size entry =
    if size < 0 then invalid_arg "Persistent_array.make";
    let slots = Array.make size entry in
    ref (Current { slots; length = size; immediate = is_immediate entry })|}; {|  (* The combining function may use another version of the same array, which
     reroots the shared entries, so it folds a copy of them. *)
  let fold combine initial version =
    let entries = current version in
    Array.fold_left combine initial (Array.sub entries.slots 0 entries.length)|}]
    | Some _ -> [{|  let make size entry =
    if size < 0 then invalid_arg "Persistent_array.make";
    let slots = Array.make size entry in
    for _ = 1 to size do
|} ^ poll 6 ^ {|      ()
    done;
    ref (Current { slots; length = size; immediate = is_immediate entry })|}; {|  (* The combining function may use another version of the same array, which
     reroots the shared entries, so it folds a copy of them. *)
  let fold combine initial version =
    let entries = current version in
    let snapshot =
      Array.init entries.length (fun index ->
|} ^ poll 10 ^ {|          read (reroot_after_poll version) index)
    in
    Array.fold_left
      (fun accumulator value ->
|} ^ poll 8 ^ {|        combine accumulator value)
      initial snapshot|}])
  @ (if not owning then [] else [{|  (* The call each domain is running, if any. *)
  let running : call option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)|}]
  @ (if uses "owned_of_list" || uses "owned_make" || uses "scoped_make" || uses "scoped_of_list" then [{|  (* A version just built, owned by the running call if there is one. *)
  let own version =
    match (!version, Domain.DLS.get running) with
    | Current entries, Some call ->
        version := Owned (entries, call);
        version
    | _ -> version|}] else [])
  @ (if uses "owned_of_list" then [{|  let owned_of_list values = own (of_list values)|}] else [])
  @ (if uses "owned_make" then [{|  let owned_make size entry = own (make size entry)|}] else [])
  @ (if uses "scoped_make" then [{|  let scoped_make linear size entry =
    let version = make size entry in
    if linear then own version else version|}] else [])
  @ (if uses "scoped_of_list" then [{|  let scoped_of_list linear values =
    let version = of_list values in
    if linear then own version else version|}] else [])
  @ (if uses "scoped_fold" then [{|  let scoped_fold linear combine initial version =
    if not linear then fold combine initial version
    else
      (* A borrowed version can be rerooted by the work hook. *)
      let length = (current version).length in
      let accumulator = ref initial in
      for index = 0 to length - 1 do
|} ^ poll 8 ^ {|        accumulator := combine !accumulator (read (current version) index)
      done;
      !accumulator|}] else [])
  @ (if uses "owned_set" || uses "owned_push" then [{|  (* A call's own copy of a version's entries, and the version holding it. *)
  let claim version call =
|} ^ (match step with
    | None -> {|    let source = current version in
    let slots = Array.sub source.slots 0 source.length in
    let entries = { source with slots } in
|}
    | Some _ -> {|    let size = (current version).length in
    let immediate = ref true in
    let slots =
      Array.init size (fun index ->
|} ^ poll 10 ^ {|          let entry = read (reroot_after_poll version) index in
          if not (is_immediate entry) then immediate := false;
          entry)
    in
    let entries = { slots; length = size; immediate = !immediate } in
|}) ^ {|    (entries, ref (Owned (entries, call)))|}] else [])
  @ (if uses "owned_set" then [{|  let owned_set version index entry =
    match !version with
    | Owned (entries, call) when call.live ->
        if 0 <= index && index < entries.length then write entries index entry;
        version
    | _ -> (
        match Domain.DLS.get running with
        | Some call when 0 <= index && index < length version ->
            let entries, claimed = claim version call in
            write entries index entry;
            claimed
        | Some _ | None -> set version index entry)|}] else [])
  @ (if uses "owned_push" then [{|  let owned_push version entry =
    match !version with
    | Owned (entries, call) when call.live ->
        append entries entry;
        version
    | _ -> (
        match Domain.DLS.get running with
        | Some call ->
            let entries, claimed = claim version call in
            append entries entry;
            claimed
        | None -> push version entry)|}] else [])
  @ (if uses "owning" then [{|  (* A root entered within a running call suspends it until it returns. *)
  let owning run =
    let outer = Domain.DLS.get running and call = { live = true } in
    Option.iter (fun outer -> outer.live <- false) outer;
    Domain.DLS.set running (Some call);
    let finish () =
      call.live <- false;
      Option.iter (fun outer -> outer.live <- true) outer;
      Domain.DLS.set running outer
    in
    match run () with
    | result ->
        finish ();
        result
    | exception error ->
        let trace = Printexc.get_raw_backtrace () in
        finish ();
        Printexc.raise_with_backtrace error trace|}] else []))) ^ "\nend"

(* The program hands every array it updates on once, so the entries are
   the array: an update changes them and returns the same array. *)
let linear ?step ~reads ~defaults () =
  let poll = poll step in
  documentation Linear ^ "module " ^ module_name Linear ^ " : " ^ signature ~reads ~defaults Linear
  ^ " = struct\n" ^ items ([{|  (* The first [length] slots of [slots] are the entries; the slots beyond
     them hold earlier or appended values and are never read. Only [push]
     changes [length] or [slots], and only upwards, so an index that was
     below the length stays below the length and inside [slots]. Every
     access below except [entry] tests its index against the length.

     While [immediate] holds, every slot holds an immediate: a value the
     runtime represents as an [int], such as a constant constructor, a
     Boolean or a natural held unboxed. The slots are then read and written
     as [int]s: they are not a flat float array, so no access tests for
     one, and storing an immediate over an immediate needs no write
     barrier. OCaml 5's barrier remembers a major-heap slot that comes to
     point into the minor heap, and marks the value a slot held before, so
     that concurrent marking still reaches every value live when it began;
     an immediate is not a pointer, so there is nothing to remember or to
     mark, and a marking domain reads either word as a non-pointer. The
     store is the one OCaml compiles for any [int array] assignment, which
     is all the memory model asks of an array no two domains use at once.
     The first other value stored clears [immediate] for good, before it is
     stored, and every access then takes the generic path. *)
|} ^ slot_record "t"] @ slot_accesses
  @ (match step with
    | None -> [{|  let of_list values =
    let slots = Array.of_list values in
    let immediate = List.for_all is_immediate values in
    { slots; length = Array.length slots; immediate }|}; {|  let to_list entries =
    List.init entries.length (fun index -> read entries index)|}]
    | Some _ -> [{|  let of_list values =
    match values with
    | [] -> { slots = [||]; length = 0; immediate = true }
    | first :: _ ->
        let length = List.length values in
        let slots = Array.make length first in
        let immediate = ref true in
        List.iteri
          (fun index value ->
|} ^ poll 12 ^ {|            if not (is_immediate value) then immediate := false;
            slots.(index) <- value)
          values;
        { slots; length; immediate = !immediate }|}; {|  let to_list entries =
    List.init entries.length (fun index ->
|} ^ poll 8 ^ {|        read entries index)|}])
  @ [{|  let length entries = entries.length|}; {|  let get entries index =
    if 0 <= index && index < entries.length then Some (read entries index)
    else None|}]
  @ (if reads then [{|  let within entries index = 0 <= index && index < entries.length|}; {|  (* Only under [within], which the generated read tests just before. *)
  let entry entries index = read entries index|}] else [])
  @ (if defaults then [{|  let entry_or entries index default =
    if 0 <= index && index < entries.length then read entries index else default|}] else [])
  @ [{|  let set entries index entry =
    if 0 <= index && index < entries.length then write entries index entry;
    entries|}; {|  (* Doubling the slots keeps appending amortised constant time; the new
     slots are filled with the appended value, so no slot is uninitialised,
     and they stay immediate exactly when that value is one. *)
  let push entries entry =
    if entries.length = Array.length entries.slots then begin
      let slots = Array.make (max 8 (2 * entries.length)) entry in
      Array.blit entries.slots 0 slots 0 entries.length;
      if not (is_immediate entry) then entries.immediate <- false;
      entries.slots <- slots
    end;
    write entries entries.length entry;
    entries.length <- entries.length + 1;
    entries|}]
  @ (match step with
    | None -> [{|  let make size entry =
    if size < 0 then invalid_arg "Linear_array.make";
    let slots = Array.make size entry in
    { slots; length = size; immediate = is_immediate entry }|}; {|  let fold combine initial entries =
    let accumulator = ref initial in
    for index = 0 to entries.length - 1 do
      accumulator := combine !accumulator (read entries index)
    done;
    !accumulator|}; {|  let copy entries =
    { entries with slots = Array.sub entries.slots 0 entries.length }|}]
    | Some _ -> [{|  let make size entry =
    if size < 0 then invalid_arg "Linear_array.make";
    let slots = Array.make size entry in
    for _ = 1 to size do
|} ^ poll 6 ^ {|      ()
    done;
    { slots; length = size; immediate = is_immediate entry }|}; {|  let fold combine initial entries =
    let accumulator = ref initial in
    for index = 0 to entries.length - 1 do
|} ^ poll 6 ^ {|      accumulator := combine !accumulator (read entries index)
    done;
    !accumulator|}; {|  let copy entries =
    let slots =
      Array.init entries.length (fun index ->
|} ^ poll 10 ^ {|          read entries index)
    in
    { entries with slots }|}])) ^ "\nend"

let implementation ?step ?(reads = false) ?(defaults = false) ?owned = function
  | Persistent -> persistent ?step ?owned ~reads ~defaults ()
  | Linear -> linear ?step ~reads ~defaults ()

(* The reads are the generated code's own, so the interface omits them. *)
let interface representation =
  documentation representation ^ "module " ^ module_name representation ^ " : "
  ^ signature ~reads:false ~defaults:false representation
