(** A synthetic library shaped like the real one, for measuring how checking
    scales with the size of a library rather than with its proofs.

    [synthetic.exe [THEORIES [IMPORTS [DECLARATIONS [JOBS [SEED [SAMPLES]]]]]]]
    generates [THEORIES] theories in memory. Theory [i] belongs to subject
    [i / 100] and imports about [IMPORTS] earlier theories (default 20, the
    library's mean of 20.6): a quarter uniformly from its own subject and the rest
    from the few earlier subjects its own builds on, always including the
    first, so that a few foundational theories are imported by nearly
    everything, as [Function.Basic] and [Sets.Set.Basic] are. A [JOBS] of
    zero prints the graph's shape and checks nothing. Each theory makes [DECLARATIONS] definitions over
    constants of its direct imports, a simplification lemma for each, and
    some notation; the first theory of each subject declares a locale, which
    later theories of the subject extend with facts and interpret. With
    [SYNTHETIC_GRAPH=dense] in the environment, theories import instead
    from every earlier theory, as in the first series of measurements, so
    that ancestry grows to about half the library. With
    [SYNTHETIC_GRAPH=umbrella], each subject has an umbrella theory that
    imports every theory of the subject publicly, as each directory of the
    library has, and a theory imports the umbrellas of the earlier subjects
    it draws on in place of their theories, so that it sees every fact of
    those subjects; its definitions then draw only on its own subject.

    The run checks the closure cold, writing images to a private temporary
    store, and then loads it again with a fresh loader that installs every
    import from its image. Each load keeps of each theory, once checked, what
    [graded_cli check] keeps: what its importers read
    ({!Theory_loader.Documents}). The bench runs with the collector settings,
    host memory measurements and budget that [graded_cli check] runs with,
    so that a load relieves its footprint as a check does. For each load it
    reports wall time, the live heap after a full collection, the process
    footprint as the load ended, the largest seen as its theories were
    checked, the largest since the process started (often an earlier
    load's peak) and the compactions that relieved it, and per-theory
    seconds split into commands and the rest of a theory's check (joining
    its imports and resolving its documentation), grouped by ancestry
    size. A positive [SAMPLES] also
    measures the live heap after a full collection that many times during
    each load, evenly spaced by theories checked, and reports the largest:
    what a load holds while it runs, which the live heap after it leaves
    out. Each load also reports the instructions it retired, where the
    host can count them (macOS 13 and later). With [SYNTHETIC_PACK=1] in
    the environment, the images the cold load wrote are packed between the
    loads ({!Theory_image.pack}), so that the second load reads its imports
    from the pack, after a load that installs each from its image and
    measures whether it reads alike over its export view, as
    [graded_cli pack] does. [SYNTHETIC_WRITE=DIRECTORY] instead writes
    the library as a theory root beneath [DIRECTORY], with
    [Synthetic.Top] importing every theory nothing else imports, and checks
    nothing, so that [graded_cli check] can be measured on it. How those seconds and the live
    heap grow with [THEORIES] is what a library of ten or a hundred times
    the present size will cost; timings are observations, not test gates. *)
open Graded

let argument index default =
  if Array.length Sys.argv > index && Sys.argv.(index) <> "" then int_of_string Sys.argv.(index) else default

let subject_size = 100

(* The subjects each subject builds on: the first, foundational subject, and
   up to two others, leaning towards early ones as the cube of a uniform
   variate leans towards zero. Subjects build on a few others rather than on
   everything before them, so that ancestry stays a small fraction of the
   library, as it does in the real one (median 1.3%, 90th percentile 4.5%). *)
let parents ~subjects random =
  Array.init subjects (fun subject ->
      if subject = 0 then [||]
      else
        let chosen = Hashtbl.create 4 in
        Hashtbl.replace chosen 0 ();
        for _ = 1 to 2 do
          if subject > 1 then
            let u = Random.State.float random 1. in
            Hashtbl.replace chosen (1 + int_of_float (u *. u *. u *. float_of_int (subject - 1))) ()
        done;
        Hashtbl.fold (fun parent () list -> parent :: list) chosen [] |> List.sort compare |> Array.of_list)

(* The import graph: [imports.(i)] are the earlier theories theory [i]
   imports, a quarter uniformly from its own subject and the rest from the
   subjects its own builds on, leaning towards each one's foundational early
   theories. *)
let graph ~theories ~imports ~seed =
  let random = Random.State.make [|seed|] in
  let parents = parents ~subjects:((theories + subject_size - 1) / subject_size) random in
  Array.init theories (fun index ->
      let subject = index / subject_size in
      let subject_start = subject * subject_size in
      let chosen = Hashtbl.create imports in
      let local = index - subject_start in
      let pool = Array.length parents.(subject) * subject_size in
      let wanted_local = min local (imports / 4) in
      let wanted_earlier = min pool (imports - wanted_local) in
      let attempts = ref 0 in
      while Hashtbl.length chosen < wanted_local && !attempts < 50 * imports do
        incr attempts;
        Hashtbl.replace chosen (subject_start + Random.State.int random local) ()
      done;
      let before = Hashtbl.length chosen in
      attempts := 0;
      while Hashtbl.length chosen < before + wanted_earlier && !attempts < 50 * imports do
        incr attempts;
        let parent = parents.(subject).(Random.State.int random (Array.length parents.(subject))) in
        let u = Random.State.float random 1. in
        Hashtbl.replace chosen (parent * subject_size + int_of_float (u *. u *. u *. float_of_int subject_size)) ()
      done;
      Hashtbl.fold (fun theory () list -> theory :: list) chosen [] |> List.sort compare |> Array.of_list)

(* The dense graph of the first series: three fifths of the imports
   uniformly from the theory's own subject and the rest from every earlier
   theory, leaning towards the first. *)
let dense_graph ~theories ~imports ~seed =
  let random = Random.State.make [|seed|] in
  Array.init theories (fun index ->
      let subject_start = index / subject_size * subject_size in
      let chosen = Hashtbl.create imports in
      let local = index - subject_start and earlier = subject_start in
      let wanted_local = min local (imports * 3 / 5) in
      let wanted_earlier = min earlier (imports - wanted_local) in
      let attempts = ref 0 in
      while Hashtbl.length chosen < wanted_local && !attempts < 50 * imports do
        incr attempts;
        Hashtbl.replace chosen (subject_start + Random.State.int random local) ()
      done;
      let before = Hashtbl.length chosen in
      attempts := 0;
      while Hashtbl.length chosen < before + wanted_earlier && !attempts < 50 * imports do
        incr attempts;
        let u = Random.State.float random 1. in
        Hashtbl.replace chosen (int_of_float (u *. u *. u *. float_of_int earlier)) ()
      done;
      Hashtbl.fold (fun theory () list -> theory :: list) chosen [] |> List.sort compare |> Array.of_list)

let name index = Printf.sprintf "Synthetic.T%d" index

let constant index declaration = Printf.sprintf "t%d_c%d" index declaration

let locale_owner index = index / subject_size * subject_size

let umbrella_name subject = Printf.sprintf "Synthetic.U%d" subject

(* With umbrellas, the theories a theory imports from its own subject, and
   the earlier subjects whose umbrellas it imports in place of the others. *)
let split_imports ~umbrellas ~imports index =
  let direct = imports.(index) in
  if not umbrellas then direct, [] else
  let subject = index / subject_size in
  let local = Array.of_list (List.filter (fun theory -> theory / subject_size = subject) (Array.to_list direct)) in
  let subjects = Array.to_list direct |> List.filter_map (fun theory ->
      if theory / subject_size = subject then None else Some (theory / subject_size)) |> List.sort_uniq compare in
  local, subjects

(* The theories a theory's text imports, by name. *)
let imported_names ~umbrellas ~imports index =
  let direct, subjects = split_imports ~umbrellas ~imports index in
  Array.to_list (Array.map name direct) @ List.map umbrella_name subjects

(* An umbrella imports every theory of its subject publicly. *)
let umbrella_text ~theories subject =
  let members = List.init (min subject_size (theories - subject * subject_size)) (fun offset -> subject * subject_size + offset) in
  String.concat "\n"
    ([Printf.sprintf "/// Every theory of synthetic subject %d." subject; "theory " ^ umbrella_name subject ^ " where"; ""]
     @ List.map (fun index -> "import " ^ name index ^ " public") members @ [""])

let text ~declarations ~umbrellas ~imports index =
  let direct, subjects = split_imports ~umbrellas ~imports index in
  let random = Random.State.make [|index|] in
  let pick () =
    if Array.length direct = 0 then "⊤"
    else constant direct.(Random.State.int random (Array.length direct)) (Random.State.int random declarations) in
  let definitions = List.concat_map (fun declaration ->
      let body = Printf.sprintf "%s ∧ %s" (pick ()) (pick ()) and own = constant index declaration in
      [Printf.sprintf "/// Definition %d of theory %d." declaration index;
       Printf.sprintf "def %s : prop where %s = %s" own own body;
       Printf.sprintf "/// The defining equation of [`%s`]." own;
       Printf.sprintf "lemma %s_unfold: shows %s = (%s) by (simp add: %s.def)" own own body own]) (List.init declarations Fun.id) in
  let notation = if index mod 5 = 0 then
      [Printf.sprintf "/// A word for [`%s`]." (constant index 0);
       Printf.sprintf "notation t%d_word : \"t%d_word\" at 1001 = %s" index index (constant index 0)] else [] in
  let owner = locale_owner index in
  let locale = if index = owner then
      ["/// A locale for this subject.";
       "locale Base = fixes p : prop assumes h : p where";
       "  /// Its assumption.";
       "  lemma first: shows p by exact h";
       "end"]
    else if Array.mem owner direct then
      [Printf.sprintf "context %s.Base where" (name owner);
       Printf.sprintf "  /// A fact of the subject's locale.";
       Printf.sprintf "  lemma later%d: shows p ∧ p by (split; exact h)" index;
       "end"]
      @ (if index mod 10 = 0 then
           [Printf.sprintf "/// An instance of the subject's locale.";
            Printf.sprintf "interpretation Instance%d: %s.Base (⊤) by truth" index (name owner)] else [])
    else [] in
  String.concat "\n"
    ([Printf.sprintf "/// Synthetic theory %d." index; "theory " ^ name index ^ " where"; ""]
     @ Array.to_list (Array.map (fun theory -> "open import " ^ name theory) direct)
     @ List.map (fun subject -> "import " ^ umbrella_name subject) subjects
     @ [""] @ definitions @ notation @ locale @ [""])

(* The theories each theory reaches through its first import of each
   theory or umbrella: an umbrella stands for every theory of its subject. *)
let reached ~umbrellas imports =
  if not umbrellas then imports else
  let theories = Array.length imports in
  Array.init theories (fun index ->
      let direct, subjects = split_imports ~umbrellas ~imports index in
      Array.append direct (Array.of_list (List.concat_map (fun subject ->
          List.init (min subject_size (theories - subject * subject_size)) (fun offset -> subject * subject_size + offset))
          subjects)))

(* Ancestry sizes, by dynamic programming over the topological order. *)
let ancestry imports =
  let theories = Array.length imports in
  let words = (theories + 62) / 63 in
  let sets = Array.make_matrix theories words 0 in
  Array.iteri (fun index direct ->
      Array.iter (fun theory ->
          let target = sets.(index) and source = sets.(theory) in
          for word = 0 to words - 1 do target.(word) <- target.(word) lor source.(word) done;
          target.(theory / 63) <- target.(theory / 63) lor (1 lsl (theory mod 63))) direct) imports;
  let rec popcount value = if value = 0 then 0 else 1 + popcount (value land (value - 1)) in
  Array.map (fun set -> Array.fold_left (fun sum word -> sum + popcount word) 0 set) sets

let depths imports =
  let depth = Array.make (Array.length imports) 0 in
  Array.iteri (fun index direct -> depth.(index) <- 1 + Array.fold_left (fun best theory -> max best depth.(theory)) 0 direct) imports;
  depth

let quantile sorted fraction = sorted.(min (Array.length sorted - 1) (int_of_float (fraction *. float_of_int (Array.length sorted))))

let mib words = float_of_int words *. 8. /. 1048576.

let live () = Gc.full_major (); mib (Gc.quick_stat ()).live_words

let megabytes bytes = float_of_int bytes /. 1048576.

(* The instructions this process has retired, where the host counts them. *)
external core_usage : unit -> float array = "graded_bench_core_usage"

let instructions () = match core_usage () with
  | [| _; _; instructions; _ |] -> Some instructions
  | _ -> None

(* One load of the closure, reporting where each theory's check spent its
   time, grouped by ancestry size. *)
let load ~label ~jobs ~read ~sizes ~samples loader root =
  let lock = Mutex.create () in
  let every = if samples > 0 then max 1 (Array.length sizes / samples) else 0 in
  let finished = ref 0 and peak_live = ref 0 and peak_heap = ref 0 in
  (* The process's peak footprint is its largest since it started, which
     for a later load is often an earlier load's: this load's own is the
     largest footprint seen as each of its theories is checked. *)
  let peak_footprint = ref 0 in
  let observe_footprint () =
    peak_footprint := max !peak_footprint (Graded_host.Process_memory.footprint_bytes ()) in
  let starts = Hashtbl.create 1024 and commands = Hashtbl.create 1024 and totals = Hashtbl.create 1024
  and open_ = Hashtbl.create 1024 in
  let close name now =
    Option.iter (fun started ->
        Hashtbl.replace commands name (now -. started +. Option.value ~default:0. (Hashtbl.find_opt commands name));
        Hashtbl.remove open_ name) (Hashtbl.find_opt open_ name) in
  let on_activity : Theory_loader.activity -> unit = fun activity ->
    let now = Unix.gettimeofday () in
    Mutex.protect lock (fun () -> match activity with
      | Checking theory -> Hashtbl.replace starts (Theory_name.to_string theory) now
      | Checked _ ->
          incr finished;
          observe_footprint ();
          if every > 0 && !finished mod every = 0 then begin
            Gc.full_major ();
            let stat = Gc.quick_stat () in
            peak_live := max !peak_live stat.live_words;
            peak_heap := max !peak_heap stat.heap_words
          end
      | Commands (theory, _, _) ->
          let name = Theory_name.to_string theory in
          close name now; Hashtbl.replace open_ name now
      | Finished theory ->
          let name = Theory_name.to_string theory in
          close name now;
          Option.iter (fun started -> Hashtbl.replace totals name (now -. started)) (Hashtbl.find_opt starts name)
      | Discovering _ | Closure _ | Queued _ | Check_failed _ | Surveying _ | Waiting _ | Acquired _ | Awaiting _
      | Warned _ -> ()) in
  Gc.full_major ();
  let compactions = (Gc.quick_stat ()).compactions in
  observe_footprint ();
  let start = Unix.gettimeofday () and retired = instructions () in
  let loader = match Theory_loader.check ~jobs ~on_activity ~release:Documents loader ~read root with
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
    | Ok (loader, closure) ->
        List.iter (function
            | _, Theory_loader.Passed -> ()
            | name, Failed diagnostic -> failwith (Theory_name.to_string name ^ ": " ^ Diagnostic.to_string diagnostic)
            | name, Blocked _ -> failwith (Theory_name.to_string name ^ " was blocked")) closure;
        loader in
  let wall = Unix.gettimeofday () -. start in
  let retired = match retired, instructions () with
    | Some before, Some after -> Printf.sprintf ", %.1fG instructions" ((after -. before) /. 1e9)
    | _ -> "" in
  let footprint = Graded_host.Process_memory.footprint_bytes () in
  Mutex.protect lock observe_footprint;
  let heap = live () in
  let checked = Hashtbl.length totals in
  Printf.printf "%s: wall %.2f s%s, %d theories checked, live heap %.0f MiB (%.3f MiB per theory)\n" label wall retired checked heap
    (heap /. float_of_int (max 1 (Array.length sizes)));
  Printf.printf "  footprint %.0f MiB as it ended, at most %.0f MiB during the load and %.0f MiB so far; %d compactions\n"
    (megabytes footprint) (megabytes !peak_footprint) (megabytes (Graded_host.Process_memory.peak_footprint_bytes ()))
    ((Gc.quick_stat ()).compactions - compactions);
  if every > 0 then
    Printf.printf "  during the load: live heap at most %.0f MiB, heap at most %.0f MiB (sampled every %d theories)\n"
      (mib !peak_live) (mib !peak_heap) every;
  (* Buckets of ancestry size, in powers of two. *)
  let buckets = Hashtbl.create 16 in
  Hashtbl.iter (fun name total ->
      match int_of_string_opt (String.sub name 11 (String.length name - 11)) with
      | Some index when String.starts_with ~prefix:"Synthetic.T" name ->
          let size = sizes.(index) in
          let bucket = if size = 0 then 0 else int_of_float (Float.log2 (float_of_int size)) in
          let command = Option.value ~default:0. (Hashtbl.find_opt commands name) in
          let count, sum_total, sum_rest = Option.value ~default:(0, 0., 0.) (Hashtbl.find_opt buckets bucket) in
          Hashtbl.replace buckets bucket (count + 1, sum_total +. total, sum_rest +. (total -. command))
      | _ -> ()) totals;
  Printf.printf "  ancestry      theories   mean s/theory   of which outside commands\n";
  Hashtbl.fold (fun bucket value list -> (bucket, value) :: list) buckets []
  |> List.sort compare
  |> List.iter (fun (bucket, (count, total, rest)) ->
      Printf.printf "  %5d–%-6d %9d %15.4f %15.4f\n" (if bucket = 0 then 0 else 1 lsl bucket) ((1 lsl (bucket + 1)) - 1) count
        (total /. float_of_int count) (rest /. float_of_int count));
  flush stdout;
  loader

let () =
  (* The collector's settings, the host's memory measurements and the
     budget [graded_cli check] runs with, so that the footprint is a check's. *)
  Runtime_options.tune_runtime ~workload:Checking ();
  Runtime_memory.protect_host ();
  let theories = argument 1 1000 and imports = argument 2 20 and declarations = argument 3 4
  and jobs = argument 4 4 and seed = argument 5 1 and samples = argument 6 0 in
  if theories <= 0 || imports < 0 || declarations <= 0 || jobs < 0 || samples < 0 then invalid_arg "positive sizes required";
  let graph, umbrellas = match Sys.getenv_opt "SYNTHETIC_GRAPH" with
    | None | Some "" -> graph ~theories ~imports ~seed, false
    | Some "dense" -> dense_graph ~theories ~imports ~seed, false
    | Some "umbrella" -> graph ~theories ~imports ~seed, true
    | Some other -> invalid_arg ("SYNTHETIC_GRAPH: unknown graph " ^ other) in
  let subjects = (theories + subject_size - 1) / subject_size in
  let reaching = reached ~umbrellas graph in
  let sizes = ancestry reaching and depth = depths reaching in
  let sorted = Array.copy sizes in
  Array.sort compare sorted;
  let written = Array.init theories (imported_names ~umbrellas ~imports:graph) in
  let edges = Array.fold_left (fun sum direct -> sum + List.length direct) 0 written in
  Printf.printf "synthetic library: %d theories, %d declarations each, %.1f direct imports per theory, depth %d\n"
    theories declarations (float_of_int edges /. float_of_int theories) (Array.fold_left max 0 depth);
  Printf.printf "  ancestry: median %d, p90 %d, max %d\n%!" (quantile sorted 0.5) (quantile sorted 0.9) sorted.(theories - 1);
  if jobs = 0 then exit 0;
  let sources = Hashtbl.create theories in
  let add theory text = Hashtbl.replace sources theory (Source.make ~uri:("memory:///" ^ theory ^ ".grd") ~version:0 text) in
  Array.iteri (fun index _ -> add (name index) (text ~declarations ~umbrellas ~imports:graph index)) graph;
  let umbrella_names = if umbrellas then List.init subjects umbrella_name else [] in
  if umbrellas then List.iteri (fun subject umbrella -> add umbrella (umbrella_text ~theories subject)) umbrella_names;
  (* What no theory or umbrella imports, which the root imports; an
     umbrella imports every theory. *)
  let imported = Hashtbl.create theories in
  Array.iter (List.iter (fun theory -> Hashtbl.replace imported theory ())) written;
  if umbrellas then List.iter (fun index -> Hashtbl.replace imported (name index) ()) (List.init theories Fun.id);
  let sinks = List.filter (fun theory -> not (Hashtbl.mem imported theory)) (List.init theories name @ umbrella_names) in
  add "Synthetic.Top" (String.concat "\n" (("/// Every synthetic theory.\ntheory Synthetic.Top where\n") :: List.map (fun theory -> "import " ^ theory) sinks));
  (* [SYNTHETIC_WRITE=DIRECTORY] writes the library as a theory root, each
     theory at the path its name gives, Synthetic.T7 in Synthetic/T7.grd,
     for [graded_cli check] to check Synthetic.Top, and checks nothing here. *)
  (match Sys.getenv_opt "SYNTHETIC_WRITE" with
   | None | Some "" -> ()
   | Some directory ->
       let rec make path = if not (Sys.file_exists path) then (make (Filename.dirname path); Unix.mkdir path 0o755) in
       Hashtbl.iter (fun theory source ->
           let path = List.fold_left Filename.concat directory (String.split_on_char '.' theory) ^ ".grd" in
           make (Filename.dirname path);
           Out_channel.with_open_bin path (fun channel -> Out_channel.output_string channel (Source.text source))) sources;
       Printf.printf "wrote %d theories beneath %s; check Synthetic.Top\n" (Hashtbl.length sources) directory;
       exit 0);
  let read theory = match Hashtbl.find_opt sources (Theory_name.to_string theory) with
    | Some source -> Ok source | None -> Error ("no synthetic theory " ^ Theory_name.to_string theory) in
  let root = Theory_name.of_string "Synthetic.Top" in
  let base = Foundation.create (Bootstrap.create ()) in
  let directory = Filename.temp_dir "graded-synthetic" "" in
  let store = Theory_image.create ~secret:(String.make 32 's') ~directory () in
  ignore (load ~label:"cold, writing images" ~jobs ~read ~sizes ~samples
            (Theory_loader.create ~verifier:(Theory_image.verifier store) base) root);
  Theory_image.drain store;
  let packing = match Sys.getenv_opt "SYNTHETIC_PACK" with
    | None | Some "" | Some "0" -> false
    | Some "1" -> true
    | Some other -> invalid_arg ("SYNTHETIC_PACK: expected 1, not " ^ other) in
  if packing then begin
    ignore (load ~label:"pack, measuring each image" ~jobs ~read ~sizes ~samples
              (Theory_loader.create ~verifier:(Theory_image.verifier ~exactness:true store) base) root);
    let started = Unix.gettimeofday () in
    let texts = Buffer.create (1024 * 1024) in
    Hashtbl.fold (fun theory _ names -> theory :: names) sources [] |> List.sort compare
    |> List.iter (fun theory -> Buffer.add_string texts theory; Buffer.add_string texts (Source.text (Hashtbl.find sources theory)));
    let packed = Theory_image.pack store ~library:"synthetic" ~library_digest:(Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents texts)))
        ~member:(String.starts_with ~prefix:"Synthetic.") in
    match packed.pack_file with
    | Some file ->
        Printf.printf "packed %d images of %d theories into %s in %.2f s, %d unmeasured\n%!" packed.pack_members
          (List.length packed.packed_theories) (Filename.basename file) (Unix.gettimeofday () -. started)
          (List.length packed.unmeasured)
    | None -> failwith ("no current image of " ^ String.concat ", " packed.unpacked)
  end;
  ignore (load ~label:(if packing then "fresh loader, imports from the pack" else "fresh loader, imports from images") ~jobs ~read ~sizes ~samples
            (Theory_loader.create ~verifier:(Theory_image.verifier store) ~vouched:(Theory_image.vouches store) base) root);
  Theory_image.close store;
  ignore (Sys.command (Printf.sprintf "rm -rf %s" (Filename.quote directory)))
