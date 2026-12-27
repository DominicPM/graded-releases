(** Native evidence for a concrete problem, printed for a reader to review
    and, once the kernel checks it, to cite. *)
open Graded

let synopsis = "graded_cli evidence [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--steps N] [--work N] [--check] [--kernel] THEORY.NAME REGISTRATION PROBLEM\n\
               \       graded_cli evidence [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--steps N] [--work N] [--kernel] --evaluate THEORY.NAME TERM"

(* The nodes of a term as a tree, which is what printing it costs. *)
let rec size = function
  | Kernel.Application (f, x, _) -> size f + size x
  | Abstraction (_, body, _) -> 1 + size body
  | Variable _ | Constant _ -> 1

let timed f =
  let started = Unix.gettimeofday () in
  let value = f () in
  value, Unix.gettimeofday () -. started

let run () =
  let check = ref false and kernel = ref false and evaluate = ref false and steps = ref 1_000_000_000
  and work = ref Native_search.default_allowance in
  let extra = [
    "--evaluate", Arg.Set evaluate, " Run the native code of the function a closed term applies, written in the theory's notation, in place of a registration's search";
    "--check", Arg.Set check, " Compute the registration's checker on the certificate in the kernel, and time it";
    "--kernel", Arg.Set kernel, " Evaluate the search or term in the kernel too, time it, and compare the results";
    "--steps", Arg.Int (fun n -> if n < 1 then raise (Runtime_options.Usage "--steps must be positive"); steps := n),
    "N The search steps the kernel's computations may take (default 1000000000)";
    "--work", Arg.Int (fun n -> if n < 1 then raise (Runtime_options.Usage "--work must be positive"); work := n),
    Printf.sprintf "N The native search's allowance of steps, as certify (work n) grants it (default %d)"
      Native_search.default_allowance] in
  let options, arguments = Runtime_options.parse ~usage:synopsis ~extra () in
  let theory_name, request = match arguments, !evaluate with
    | ["evidence"; theory; registration; problem], false -> theory, `Search (registration, problem)
    | ["evidence"; theory; term], true ->
        if !check then raise (Runtime_options.Usage "--check decides a registration's checker, which --evaluate has none of");
        theory, `Evaluate term
    | _, false -> raise (Runtime_options.Usage "evidence takes a theory name, a registration and a problem constant")
    | _, true -> raise (Runtime_options.Usage "evidence --evaluate takes a theory name and a term") in
  let theory_name = try Theory_name.of_string theory_name with Graded.Refusal.Refused _ ->
    raise (Runtime_options.Usage ("invalid theory name " ^ theory_name)) in
  let setup = Runtime_options.setup options in
  let {Runtime_options.base; read; backend; _} = setup in
  let root, read, admit = Runtime_options.roots ?admit:setup.admit read [theory_name] in
  let loaded = Theory_loader.load ~jobs:options.jobs ~backend:(backend ())
      (Theory_loader.create ?verifier:(Runtime_options.verifier setup) ?recorded:(Runtime_options.recorded setup) ?admit base) ~read root in
  Runtime_options.report_artefacts setup;
  match loaded with
  | Error diagnostic -> Format.eprintf "%a@." (Diagnostic.pp ?uri:None) diagnostic; 1
  | Ok (loader, entry) ->
      let named = match List.assoc_opt theory_name (Theory_loader.entries loader) with Some named -> named | None -> entry in
      (* A theory's opened imports end with its source. They are opened
         again, with the theory itself, so that the certificate is printed in
         the notation the theory's source reads. *)
      let opened = match Theory_loader.checked named with
        | None -> [theory_name]
        | Some checked -> theory_name :: List.map (fun (import : Theory_syntax.import) -> import.path) checked.document.imports in
      let theory = Theory.with_scope named.theory (List.fold_left (fun scope name ->
          Namespace.import ~opened:true ~public:false (Ident.of_string (Theory_name.to_string name)) scope)
          (Theory.scope named.theory) opened) in
      let control = Search_control.start {Search_control.default with max_steps = !steps} in
      let show = Printer.Round_trip.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory) in
      let algebra = Theory.algebra theory ~control ~show in
      let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
      let goal = Tactics.mk_goal ~bound:World.choice Syntax.truth_term in
      (* Loading registers the providers only where a theory runs a
         reflective method; the command registers them itself. *)
      Native_providers.install ();
      (* The kernel may reach a literal through superclass coercions, which
         native and kernel results are compared without. *)
      let grounded t = Syntax.right_side (Kernel.conclusion
          (Rewrite.ground_dictionaries_conversion environment.algebra.dictionaries t)) in
      (* The part of the native time spent reading the arguments through
         the kernel, how they were read, and what the native code reported. *)
      let report (reading : Native_search.reading) =
        Printf.eprintf "of which reading: %.3f s, %d terms evaluated by the kernel\n%!" reading.seconds reading.evaluated;
        List.iter (fun note -> prerr_endline ("reading: " ^ note)) reading.notes;
        List.iter (fun report -> prerr_endline ("native: " ^ report)) reading.reports in
      let kernel_agrees what result term native =
        let evaluator = Computation.evaluator environment goal [] in
        match timed (fun () -> Syntax.right_side (Kernel.conclusion (Computation.evaluate evaluator term))) with
        | exception Search_control.Resource_limit {message; _} ->
            Printf.eprintf "kernel %s: no %s within --steps: %s\n%!" what result message;
            false
        | computed, seconds ->
            let same = Kernel.alpha_equal (grounded computed) (grounded native) in
            Printf.eprintf "kernel %s: %.3f s, %s\n%!" what seconds
              (if same then "the same " ^ result else "a different " ^ result ^ ":\n" ^ show computed);
            same in
      match request with
      | `Evaluate text ->
          let term = try Theory.parse_term theory text with Graded.Refusal.Refused {reason = message; _} ->
            raise (Runtime_options.Usage ("the term does not read in " ^ Theory_name.to_string theory_name ^ ": " ^ message)) in
          (match timed (fun () -> Native_search.evaluate ~allowance:!work environment goal term) with
           | exception Search_control.Resource_limit {message; _} -> prerr_endline ("no native value: " ^ message); 1
           | Unregistered, _ -> prerr_endline "no native provider is registered for the function the term applies"; 1
           | (Unavailable reason | Exhausted reason | Refused reason | Stale reason), _ -> prerr_endline ("no native value: " ^ reason); 1
           | Proposed (value, reading), native_seconds ->
               print_endline (show value);
               Printf.eprintf "native evaluation: %.3f s; value: %d term nodes\n%!" native_seconds (size value);
               report reading;
               if not !kernel || kernel_agrees "evaluation" "value" term value then 0 else 1)
      | `Search (registration, problem) ->
          let entry = match Reflection_registry.find (Theory.reflections theory) (Ident.of_string registration) with
            | Some entry -> entry
            | None -> raise (Runtime_options.Usage ("no registration " ^ registration ^ " is visible in " ^ Theory_name.to_string theory_name)) in
          let search, _ = Reflective_search.search entry in
          let problem = try Kernel.make_constant (Theory.signature theory) (problem, []) with Graded.Refusal.Refused {reason = message; _} ->
            raise (Runtime_options.Usage ("no closed constant " ^ problem ^ ": " ^ message)) in
          match timed (fun () -> Native_search.propose ~allowance:!work ~accept:Fun.id environment goal ~search problem) with
          | exception Search_control.Resource_limit {message; _} -> prerr_endline ("no native certificate: " ^ message); 1
          | Unregistered, _ -> prerr_endline ("no native provider is registered for the search of " ^ registration); 1
          | (Unavailable reason | Exhausted reason | Refused reason | Stale reason), _ -> prerr_endline ("no native certificate: " ^ reason); 1
          | Proposed (certificate, reading), native_seconds ->
              print_endline (show certificate);
              Printf.eprintf "native search: %.3f s; certificate: %d term nodes\n%!" native_seconds (size certificate);
              report reading;
              let checked = not !check || begin
                let procedure = Reflection_registry.procedure entry in
                let target = {goal with w = Kernel.make_application (Reflective.interpretation procedure, problem)} in
                let candidate = {Reflective.problem; certificate; reification = Conversion.reflexive target.w} in
                match timed (fun () -> Reflective.reconstruct environment procedure candidate target) with
                | _, seconds -> Printf.eprintf "kernel check: %.3f s, accepted\n%!" seconds; true
                | exception Graded.Refusal.Refused {reason = message; _} -> Printf.eprintf "kernel check: refused: %s\n%!" message; false
                | exception Search_control.Resource_limit {message; _} ->
                    Printf.eprintf "kernel check: no verdict within --steps: %s\n%!" message; false
              end in
              let agreed = not !kernel || kernel_agrees "search" "certificate" (Kernel.make_application (search, problem)) certificate in
              if checked && agreed then 0 else 1
