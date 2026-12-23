[@@@warning "+4"]

open Kernel

module type Export = sig
  module Term_codec (T : Term_view.S) : sig
    val equations : (string * string) list
    val roots : T.term Term_view.root list
  end
end

(* A host that builds nothing, over which an export's codecs are made only
   to read its roots' names and digests. *)
module Listing = struct
  type ty = unit
  type term = unit
  let type_constructor _ _ = ()
  let function_type _ _ = ()
  let constant _ _ = ()
  let apply _ _ = ()
  let numeral _ _ = ()
  let evaluate () = ()
  let head () = None
  let decimal () = None
  let note _ = ()
end

(* The argument terms, each evaluated once: a search applies a function of
   its problem, such as a cost, to the same arguments many times over. *)
module Evaluated = Hashtbl.Make (struct
  type t = term
  let hash = term_hash
  let equal = term_equal
end)

(* The search steps a native proposal is charged up front, growing with the
   size of its argument terms: their physically distinct nodes other than
   applications, so that a value the kernel's evaluation wrote with shared
   nodes is charged for what it holds, not for its size as a tree. The walk
   itself charges the work budget a step per node. *)
let size arguments =
  let count = ref 0 in
  Term_nodes.visit (function
      | Application _ -> ()
      | Abstraction _ | Variable _ | Constant _ -> incr count) arguments;
  !count

let register ~export (module E : Export) =
  let module Listed = E.Term_codec (Listing) in
  List.iter (fun (listed : unit Term_view.root) ->
      let provider ~allowance (environment : Computation.environment) (goal : Tactics.goal) arguments =
        let frame = Tactics.mk_goal ~bound:goal.bound Syntax.truth_term in
        (* The kernel's reading of the arguments is bounded by the same
           allowance as the native steps, not by the computation default:
           a caller granting (work n) grants the reading as much. *)
        let evaluator = Computation.evaluator ~limit:allowance environment frame [] in
        let numerals = match Computation.numerals evaluator with
          | Some numerals -> numerals
          | None -> Refusal.refuse "the theory has no numerals to read and write the search's numbers" in
        let evaluated = Evaluated.create 64 in
        let count = ref 0 and seconds = ref 0. and notes = ref [] and reports = ref [] in
        (* A term already a value of a type without numerals, a constructor
           applied to its fields, is read as it stands; its fields are read
           in turn. A numeric carrier's constructors, as the natural [Suc]
           is, are left to the kernel, which writes their value as a
           numeral. *)
        let constructed term = match Syntax.strip_applications term with
          | Constant (symbol, _), _ when environment.constructor symbol ->
              Option.is_none (Evaluation.numeral_term numerals (type_of term) "0")
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false in
        let evaluate term =
          match Evaluated.find_opt evaluated term with
          | Some value -> value
          | None ->
              let started = Unix.gettimeofday () in
              let value =
                if constructed term || Evaluation.numeral_literal numerals term then term
                else begin
                  incr count;
                  Syntax.right_side (conclusion (Computation.evaluate_head ~allow_unchanged:true evaluator term))
                end in
              (* A literal reached through superclass coercions, as a
                 class-generic [0] is, is read at the instance it comes to. *)
              let value =
                if Evaluation.numeral_literal numerals value then
                  Syntax.right_side (conclusion (Rewrite.ground_dictionaries_conversion environment.algebra.dictionaries value))
                else value in
              Evaluated.replace evaluated term value;
              seconds := !seconds +. (Unix.gettimeofday () -. started);
              value in
        let note text = notes := text :: !notes in
        let module Host = (val Term_host.make ~note ~signature:environment.algebra.signature ~numerals ~evaluate) in
        let module Codec = E.Term_codec (Host) in
        match List.find_opt (fun (root : term Term_view.root) -> root.name = listed.name) Codec.roots with
        | None -> Refusal.refuse ("the export lists no root " ^ listed.name)
        | Some root ->
            (* The native steps are counted apart from the goal's search
               steps, which price kernel inferences, as the steps of other
               bounded numeric searches are; the evaluations the search asks
               of the kernel are charged there. *)
            let charge = size arguments in
            let proposed = Search_control.bounded_proposal ~allowance ~charge environment.algebra.control
                (fun () -> Solver_control.with_charge ~note:(fun report -> reports := report :: !reports)
                    ~charge:Work_budget.charge (fun () ->
                        (* A codec's refusal of an argument or of the result
                           is the provider's refusal. *)
                        try root.run arguments with Term_view.Refused reason -> Refusal.refuse reason)) in
            match proposed with
            | Some certificate ->
                certificate, {Native_search.evaluated = !count; seconds = !seconds; notes = List.rev !notes;
                              reports = List.rev !reports}
            | None -> raise (Native_search.Allowance_spent
                         (Printf.sprintf "the native search spent its allowance of %d steps; raise (work n)" allowance)) in
      Native_search.register ~export ~search:listed.name ~digest:listed.digest ~equations:Listed.equations provider)
    Listed.roots

(* Proofs on several domains may ask for the providers at once, so the
   registration is guarded by a lock rather than forced from a [lazy], which
   raises [Lazy.Undefined] in a domain that forces it while another is. *)
let installed = Atomic.make false
let installing = Mutex.create ()

let install () =
  if not (Atomic.get installed) then
    Mutex.protect installing (fun () ->
        if not (Atomic.get installed) then begin
          register ~export:"optimisation" (module Graded_solvers.Optimisation);
          register ~export:"smt_engine" (module Graded_solvers.Smt_engine);
          register ~export:"interval_positivity" (module Graded_solvers.Interval_positivity);
          register ~export:"rsst_reducibility" (module Graded_solvers.Rsst_reducibility);
          Atomic.set installed true
        end)

let stale environment ~exports =
  install ();
  List.find_map (fun export -> Native_search.export_staleness environment ~export) exports
