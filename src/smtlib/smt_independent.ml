(** The independent check of an unsat answer; see smt_independent.mli. *)
module Generated = Graded_solvers.Smt_engine
module Checker = Graded_solvers.Smt_checker
module Elaboration = Generated.Logic.SMT.SMTLIB.Elaboration.Basic

type verdict = Accepted | Refused | Failed of string | Stale of string

type judgement = {verdict : verdict; transfer_seconds : float; check_seconds : float}

(* Terms as plain trees, which the codecs of one export write and those of
   another read. Every term a codec writes is a value already, a constructor
   applied to its fields or a numeral, so evaluation leaves it as it is; the
   types are not needed to read one. An application keeps its arguments last
   first while it is built. *)
module Tree = struct
  type ty = unit
  type term = Applied of string * term list | Numeral of string
  let type_constructor _ _ = ()
  let function_type _ _ = ()
  let constant name () = Applied (name, [])
  let apply f argument = match f with
    | Applied (name, arguments) -> Applied (name, argument :: arguments)
    | Numeral _ -> Term_view.refuse "a numeral is applied to an argument"
  let numeral () decimal = Numeral decimal
  let evaluate term = term
  let head = function
    | Applied (name, arguments) -> Some (name, List.rev arguments)
    | Numeral _ -> None
  let decimal = function
    | Numeral decimal -> Some decimal
    | Applied _ -> None
  let note _ = ()
end

module Written = Generated.Term_codec (Tree)
module Read = Checker.Term_codec (Tree)

let problem (script : Elaboration.problem) (query : Elaboration.check_query) :
  Generated.Logic.SMT.Certificate.Check.problem =
  let seen = Hashtbl.create 64 in
  let first node =
    let key = Graded_rational.natural_decimal node in
    not (Hashtbl.mem seen key) && (Hashtbl.replace seen key (); true) in
  let formulas = query.query_assertions @ List.map fst query.query_assumptions in
  {terms = script.terms; assertions = List.filter first formulas; facts = query.query_facts;
   datatypes = script.datatypes}

(* The two exports state the same problems and certificates only where they
   were generated for the same equations, so their tables must agree on every
   constant the checker's records. *)
let disagreement = lazy (
  let engine = Hashtbl.create 8192 in
  List.iter (fun (name, digest) -> Hashtbl.replace engine name digest) Written.equations;
  let other = List.filter (fun (name, digest) ->
      match Hashtbl.find_opt engine name with
      | Some recorded -> recorded <> digest
      | None -> false) Read.equations in
  match other with
  | [] -> None
  | (name, _) :: _ ->
      Some (Printf.sprintf "the smt_engine and smt_checker exports were generated for different equations of %d constants, \
                             %s among them; regenerate the older with `make regenerate-exports EXPORT=smt_checker` or \
                             `make regenerate-exports EXPORT=smt_engine`, and rebuild" (List.length other) name))

let judge problem certificate =
  let started = Sys.time () in
  let since time = Sys.time () -. time in
  match
    let problem = (Read.problem ()).read ((Written.problem ()).write problem) in
    let certificate =
      (Read.certificate (Read.node ())).read ((Written.certificate (Written.node ())).write certificate) in
    problem, certificate
  with
  | exception Term_view.Refused reason -> {verdict = Failed reason; transfer_seconds = since started; check_seconds = 0.}
  | problem, certificate ->
      let transfer_seconds = since started and checked = Sys.time () in
      let verdict = match Checker.check problem certificate with
        | true -> Accepted
        | false -> Refused
        | exception Term_view.Refused reason -> Failed reason in
      {verdict; transfer_seconds; check_seconds = since checked}

let check problem certificate = match Lazy.force disagreement with
  | Some reason -> {verdict = Stale reason; transfer_seconds = 0.; check_seconds = 0.}
  | None -> judge problem certificate

let verdict_text = function
  | Stale _ -> "stale"
  | Accepted -> "accepted"
  | Refused -> "refused"
  | Failed _ -> "failed"
