(** The process's domains, divided among what spawns them; see the
    interface. *)

let total = 128
let reserved = 8

(* Fifteen shares are spent below, the connections counting the clients
   they serve. *)
let share = (total - reserved) / 15

let cores =
  let processor = max 1 (Domain.recommended_domain_count ()) in
  match Sys.getenv_opt "GRADED_CORES" with
  | None -> processor
  | Some text ->
      (match int_of_string_opt (String.trim text) with
       | Some n when n >= 1 -> min n processor
       | _ -> invalid_arg "GRADED_CORES must be a positive integer")

let call_workers = 2 * share
let calls_per_connection = call_workers / 2
let queued_calls = 4 * call_workers
let prompt_workers = share
let clients = 2 * share
let connections = 3 * share
let operations = 2 * share
let abandoned = share
let jobs = 2 * share
let theory_workers = 4 * share

let () =
  assert (call_workers + prompt_workers + connections + operations + abandoned + jobs + theory_workers <= total - reserved)

(* The runtime starts every new domain at the minor heap OCAMLRUNPARAM
   gives, or its default of 256k words, whatever an earlier [Gc.set] chose
   for the domain that spawns it. *)
let minor_heap = Atomic.make None

let set_minor_heap words = Atomic.set minor_heap (Some words)

module For_test = struct
  type startup = Before_heap | Before_seed | Before_commit
  let ignore_startup (_ : startup) = ()
  let hook = Domain.DLS.new_key (fun () -> ignore_startup)
  let with_startup callback action =
    let previous = Domain.DLS.get hook in
    match (Domain.DLS.set hook callback; action ()) with
    | value -> Domain.DLS.set hook previous; value
    | exception error ->
        Domain.DLS.set hook previous;
        let backtrace = Printexc.get_raw_backtrace () in
        Printexc.raise_with_backtrace error backtrace
end

exception Startup_aborted

let spawn work =
  (* All handshake state exists before spawning. A child cannot run caller
     work until the creator has observed successful bounded runtime setup. *)
  let hook = Domain.DLS.get For_test.hook in
  let startup_callback = ref hook and heap = Atomic.get minor_heap in
  let ready = Atomic.make 0 and decision = Atomic.make 0 and failure = ref Startup_aborted in
  let setup () =
    (!startup_callback) For_test.Before_heap;
    (match heap with None -> () | Some words -> Gc.set {(Gc.get ()) with minor_heap_size = words});
    (!startup_callback) For_test.Before_seed;
    (* Seed unsampled counters before the first caller allocation or poll. *)
    ignore (Runtime_memory.usage ()) in
  let run () =
    match setup () with
    | () ->
        (* A permanent worker must not retain an invocation's test hook. *)
        startup_callback := For_test.ignore_startup;
        Atomic.set ready 1;
        while Atomic.get decision = 0 do Domain.cpu_relax () done;
        if Atomic.get decision = 2 then raise Startup_aborted;
        work ()
    | exception error ->
        startup_callback := For_test.ignore_startup;
        failure := error;
        Atomic.set ready 2;
        raise error in
  let domain = Domain.spawn run in
  match
    while Atomic.get ready = 0 do Domain.cpu_relax () done;
    if Atomic.get ready = 2 then raise !failure;
    hook For_test.Before_commit;
    (* No allocation or callback between commit and returning the raw handle. *)
    Atomic.set decision 1;
    domain
  with
  | domain -> domain
  | exception error ->
      Atomic.set decision 2;
      (try ignore (Domain.join domain) with _ -> ());
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

(* An idle worker keeps its nursery: in OCaml 5 resizing a domain's minor
   heap stops every domain for a minor collection, so workers that move
   between short tasks would otherwise keep the whole process waiting. *)
let idle wait =
  Domain_cache.clear ();
  wait ()
