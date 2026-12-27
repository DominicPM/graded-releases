[@@@warning "+4"]

(** Native providers for certified search. *)
open Kernel

type reading = {evaluated : int; seconds : float; notes : string list; reports : string list}

exception Allowance_spent of string

let default_allowance = 1_000_000_000

type provider = allowance:int -> Computation.environment -> Tactics.goal -> term list -> term * reading

(* A provider as registered: the export it came from, the digest of the
   equations it was generated for, and the export's table of the digest of
   each constant's own equations, for every search of the export. *)
type registered = {export : string; generated : string; equations : (string * string) list; provider : provider}

(* The providers of each search constant, most recently registered first.
   Registration happens when a proof first asks for a native provider
   ({!Native_providers.install}), and lookups from every proof domain, so
   the table is guarded. *)
let table : (string, registered list) Hashtbl.t = Hashtbl.create 16
let lock = Mutex.create ()

(* What an export was generated for: each constant it reaches with the
   digest of its equations then. [settled] keeps, for a constant compared
   with the library, the declaration it was compared as and whether its
   equations had changed; [last] the signature last compared, with the
   answer. *)
type exported = {
  recorded : (string, string) Hashtbl.t;
  settled : (string, constant symbol * bool) Hashtbl.t;
  mutable last : (signature, string list) Ephemeron.K1.t option;
}

let exported equations =
  let recorded = Hashtbl.create (List.length equations) in
  List.iter (fun (name, digest) -> Hashtbl.replace recorded name digest) equations;
  {recorded; settled = Hashtbl.create 64; last = None}

(* The table of each export: that beside the generated module, for an
   export called directly, or the one its registered providers carry. *)
let exports : (string, (string * string) list * exported) Hashtbl.t =
  let tables = Hashtbl.create 16 in
  List.iter (fun (export, equations) -> Hashtbl.replace tables export (equations, exported equations))
    Graded_solvers.Export_equations.tables;
  tables

let record ~export equations =
  Mutex.protect lock (fun () ->
      match Hashtbl.find_opt exports export with
      | Some (known, _) when known == equations -> ()
      | Some _ | None -> Hashtbl.replace exports export (equations, exported equations))

let register ~export ~search ~digest ~equations provider =
  record ~export equations;
  Mutex.protect lock (fun () ->
      let others = Option.value ~default:[] (Hashtbl.find_opt table search) in
      Hashtbl.replace table search
        ({export; generated = digest; equations; provider}
         :: List.filter (fun (other : registered) -> other.generated <> digest) others))

let unregister search = Mutex.protect lock (fun () -> Hashtbl.remove table search)

let providers search = Mutex.protect lock (fun () -> Option.value ~default:[] (Hashtbl.find_opt table search))

(* Each field is written with its length, so that no two different
   sequences of fields have the same encoding. A term is written whole, as
   a tree: the providers' digests were computed so when they were
   generated. *)
let field buffer text =
  Buffer.add_string buffer (string_of_int (String.length text)); Buffer.add_char buffer ':';
  Buffer.add_string buffer text

(* Write a term, calling [mention] with each constant it names in order. *)
let write_term buffer ~mention term =
  let rec simple_type = function
    | Type_variable name -> Buffer.add_char buffer 'v'; field buffer name
    | Type_application (constructor, arguments, _) ->
        Buffer.add_char buffer 't'; field buffer constructor.name;
        field buffer (string_of_int (List.length arguments)); List.iter simple_type arguments in
  let rec write = function
    | Variable {var_name; var_ty; _} -> Buffer.add_char buffer 'x'; field buffer var_name; simple_type var_ty
    | Constant (symbol, ty) -> mention symbol.name; Buffer.add_char buffer 'c'; field buffer symbol.name; simple_type ty
    | Application (left, right, _) -> Buffer.add_char buffer 'a'; write left; write right
    | Abstraction (binder, body, _) -> Buffer.add_char buffer 'l'; write (var_term binder); write body in
  write term

(* An equation as the digest writes it, its hypotheses and then its
   conclusion, with the constants it names in order of mention. A theorem
   is immutable, so it is written once however many digests read it: the
   encodings are kept for as long as their theorems live. Domains share the
   table under its lock; a race only writes a theorem twice. *)
module Encodings = Ephemeron.K1.Make (struct
  type t = thm
  let equal = ( == )
  let hash theorem = term_hash (conclusion theorem)
end)

let encodings = Encodings.create 256
let encodings_lock = Mutex.create ()

let encoding theorem =
  match Mutex.protect encodings_lock (fun () -> Encodings.find_opt encodings theorem) with
  | Some encoded -> encoded
  | None ->
      let buffer = Buffer.create 256 and mentioned = ref [] in
      let mention name = mentioned := name :: !mentioned in
      List.iter (fun hypothesis -> Buffer.add_char buffer 'h'; write_term buffer ~mention hypothesis) (hypotheses theorem);
      write_term buffer ~mention (conclusion theorem);
      let encoded = Buffer.contents buffer, List.rev !mentioned in
      Mutex.protect encodings_lock (fun () -> Encodings.replace encodings theorem encoded);
      encoded

(* The search term as the digest writes it, and each constant it reaches,
   in order of first mention, with its own equations as the digest writes
   them. The closure is a function of the theorems it reads, not of the
   request that wants it, so it charges no budget: a request pays alike
   whether its equations were written before or not. *)
let written_suffixes suffixes ~mention definitions name =
  let buffer = Buffer.create 256 in
  List.iter (fun suffix ->
      List.iter (fun theorem ->
          Buffer.add_char buffer 'e'; field buffer (name ^ suffix);
          let encoded, mentioned = encoding theorem in
          Buffer.add_string buffer encoded;
          List.iter mention mentioned) (definitions (name ^ suffix)))
    suffixes;
  Buffer.contents buffer

let written_equations = written_suffixes Computation.equation_suffixes

let closure definitions search =
  Work_budget.uncharged @@ fun () ->
  let visited = Hashtbl.create 64 and pending = Queue.create () in
  let mention name = if not (Hashtbl.mem visited name) then (Hashtbl.add visited name (); Queue.add name pending) in
  let term = Buffer.create 256 in
  Buffer.add_char term 's'; write_term term ~mention search;
  let constants = ref [] in
  while not (Queue.is_empty pending) do
    let name = Queue.pop pending in
    constants := (name, written_equations ~mention definitions name) :: !constants
  done;
  Buffer.contents term, List.rev !constants

let hex text = Digest.BLAKE256.(to_hex (string text))

let digest definitions search =
  let term, constants = closure definitions search in
  hex (String.concat "" (term :: List.map snd constants))

(* The entry of a constant that has code equations, for the equations of its
   declaration alone: a theory between the declaration and the code equations
   has only those. No qualified name contains a space. *)
let without_code name = name ^ " (without code equations)"
let is_constant name = not (String.contains name ' ')

let code_suffixes, declared_suffixes =
  List.partition (fun suffix -> suffix = ".code" || suffix = ".instance_code") Computation.equation_suffixes

(* A constant without equations, as a primitive, contributes nothing to
   the digest and has none of its own. *)
let equation_digests definitions search =
  List.concat_map (fun (name, written) ->
      if written = "" then [] else
        (name, hex written) ::
        (if written_suffixes code_suffixes ~mention:ignore definitions name = "" then []
         else [without_code name, hex (written_suffixes declared_suffixes ~mention:ignore definitions name)]))
    (snd (closure definitions search))

type 'a outcome =
  | Proposed of 'a * reading | Unregistered | Unavailable of string | Exhausted of string | Refused of string
  | Stale of string

(* The providers registered for a search, the one generated for the
   equations the environment gives it first and the others after it, most
   recently registered first, with the digest of those equations. *)
type candidates = { name : string; current : string; providers : registered list }

let candidates (environment : Computation.environment) search =
  let name = match fst (Syntax.strip_applications search) with
    | Constant (symbol, _) -> Some symbol.name
    | Variable _ | Application _ | Abstraction _ -> None in
  match name with
  | None -> None
  | Some name ->
      match providers name with
      | [] -> None
      | registered ->
          let current = digest environment.definitions search in
          let matching, others = List.partition (fun (provider : registered) -> provider.generated = current) registered in
          Some {name; current; providers = matching @ others}

let short digest = String.sub digest 0 (min 12 (String.length digest))

(* The namespace of a constant's qualified name, which is the theory that
   declares it. *)
let owner name = match Ident.of_string_opt name with
  | Some ident ->
      (match List.rev (Ident.components ident) with
       | _ :: (_ :: _ as namespace) -> String.concat "." (List.rev namespace)
       | [_] | [] -> name)
  | None -> name

(* Why a provider generated for other equations is stale: the constants
   the search now reaches whose equations differ from those in the export's
   table, or that its table lacks, and the theories declaring them. *)
let staleness environment search (provider : registered) =
  let current = equation_digests environment.Computation.definitions search in
  let changed =
    List.filter_map (fun (name, digest) ->
        if not (is_constant name) || List.assoc_opt name provider.equations = Some digest then None else Some name) current
    |> List.sort_uniq compare in
  let theories = List.sort_uniq compare (List.map owner changed) in
  let changed = match changed with
    | [] -> "the search term, or which constants it reaches, changed"
    | names -> Printf.sprintf "the equations of %s changed, in %s" (String.concat ", " names)
                 (String.concat ", " theories) in
  Printf.sprintf "the %s export was generated for other equations of %s: %s; regenerate the %s export with `make regenerate-exports EXPORT=%s` and rebuild the prover"
    provider.export (match fst (Syntax.strip_applications search) with
        | Constant (symbol, _) -> symbol.name
        | Variable _ | Application _ | Abstraction _ -> "the search")
    changed provider.export provider.export

let tolerated = Atomic.make false
let tolerate_stale_exports () = Atomic.set tolerated true

(* Whether a constant's equations changed since an export recorded them, and
   whether the answer holds for every theory with this declaration of it. A
   constant's code equations may be registered after its declaration, so a
   theory without them is compared on the declaration's alone, and says
   nothing of the others; nor does one without any of its equations. *)
let compare_equations definitions recorded name digest =
  let written suffixes = written_suffixes suffixes ~mention:ignore definitions name in
  let code = written code_suffixes and declared = written declared_suffixes in
  if code = "" && declared = "" then None
  else match Hashtbl.find_opt recorded (without_code name) with
    | Some _ when code <> "" -> Some (hex (written Computation.equation_suffixes) <> digest, true)
    | Some alone -> let changed = hex declared <> alone in Some (changed, changed)
    | None ->
        (* The digest may be of code equations that this theory lacks. *)
        let changed = hex declared <> digest && (code = "" || hex (written Computation.equation_suffixes) <> digest) in
        Some (changed, not changed || code <> "")

(* The constants of an export's table whose equations the environment's
   theory gives otherwise. A declaration's equations never change, so each is
   compared once; a search costs one lookup for each constant of the table,
   and nothing where the signature is the one last asked about. *)
let changed_constants (environment : Algebra_laws.environment) exported =
  let signature = environment.signature in
  let last = Mutex.protect lock (fun () -> exported.last) in
  match Option.bind last (fun last -> Ephemeron.K1.query last signature) with
  | Some changed -> changed
  | None ->
      let settled, pending = Mutex.protect lock (fun () ->
          Hashtbl.fold (fun name digest (settled, pending) ->
              match if is_constant name then constant_symbol_opt signature name else None with
              | None -> settled, pending
              | Some symbol ->
                  match Hashtbl.find_opt exported.settled name with
                  | Some (compared, changed) when symbol_equal compared symbol ->
                      (if changed then name :: settled else settled), pending
                  | Some _ | None -> settled, (name, digest, symbol) :: pending)
            exported.recorded ([], [])) in
      let compared = if pending = [] then [] else Work_budget.uncharged (fun () ->
          (* The ancestry's facts are each constant's own equations, whether
             or not an import makes them visible. *)
          let definitions = (Algebra_laws.with_ancestry environment).facts in
          List.filter_map (fun (name, digest, symbol) ->
              Option.map (fun (changed, settles) -> name, symbol, changed, settles)
                (compare_equations definitions exported.recorded name digest)) pending) in
      let changed = List.sort String.compare
          (settled @ List.filter_map (fun (name, _, changed, _) -> if changed then Some name else None) compared) in
      Mutex.protect lock (fun () ->
          List.iter (fun (name, symbol, changed, settles) ->
              if settles then Hashtbl.replace exported.settled name (symbol, changed)) compared;
          exported.last <- Some (Ephemeron.K1.make signature changed));
      changed

let export_staleness environment ~export =
  if Atomic.get tolerated then None else
  match Mutex.protect lock (fun () -> Hashtbl.find_opt exports export) with
  | None -> None
  | Some (_, exported) ->
      match changed_constants environment exported with
      | [] -> None
      | names ->
          let shown = List.filteri (fun at _ -> at < 5) names in
          let more = List.length names - List.length shown in
          Some (Printf.sprintf "the %s export was generated for other equations: the equations of %s%s changed, in %s; \
                                 regenerate the %s export with `make regenerate-exports EXPORT=%s` and rebuild the prover"
                  export (String.concat ", " shown)
                  (if more > 0 then Printf.sprintf " and %d more" more else "")
                  (String.concat ", " (List.sort_uniq compare (List.map owner names))) export export)

let stale environment ~search = match candidates environment search with
  | Some {current; providers = provider :: _; _} when provider.generated <> current ->
      Some (staleness environment search provider)
  | Some _ | None -> None

let run ~allowance ~accept environment goal ~search arguments =
  match candidates environment search with
  | None -> Unregistered
  | Some {name; current; providers} ->
      (* What the provider generated for these equations proposed and the
         caller refused: the search's own value, which no other route to it
         could improve. *)
      let refused = ref None in
      let rec attempt reasons = function
        | [] ->
            let reason = String.concat "; " (List.rev reasons) in
            (match !refused, providers with
             | Some answer, _ ->
                 Proof_trace.event Proof_trace.Engine "native search refused" (fun () -> answer);
                 Refused answer
             | None, first :: _ when first.generated <> current ->
                 (* Every provider was generated for other equations: the
                    build is out of date, which no search can repair. *)
                 let stale = String.concat "; " (List.map (staleness environment search) providers) in
                 Proof_trace.event Proof_trace.Engine "native search stale" (fun () -> stale);
                 Stale (stale ^ " (" ^ reason ^ ")")
             | None, _ ->
                 Proof_trace.event Proof_trace.Engine "native search unavailable" (fun () -> reason);
                 Unavailable reason)
        | {generated; provider; _} :: rest ->
            let described = if generated = current then "the native provider of " ^ name
              else Printf.sprintf "the native provider of %s, generated for other equations (digest %s, not %s),"
                  name (short generated) (short current) in
            match Proof_trace.span Proof_trace.Engine "native search" ~detail:(fun () -> described)
                    (fun () -> provider ~allowance environment goal arguments) with
            | value, reading ->
                List.iter (fun note -> Proof_trace.event Proof_trace.Engine "native reading" (fun () -> note)) reading.notes;
                Proof_trace.event Proof_trace.Engine "native reading" (fun () ->
                    Printf.sprintf "%d argument terms evaluated by the kernel in %.3f s" reading.evaluated reading.seconds);
                List.iter (fun report -> Proof_trace.event Proof_trace.Engine "native report" (fun () -> report)) reading.reports;
                (match accept value with
                 | accepted ->
                     (* What was accepted, such as the scale a search that
                        tries several found its certificate at. *)
                     Proof_trace.event Proof_trace.Engine "native certificate accepted" (fun () ->
                         Proof_trace.summary (Trace_printing.term value));
                     Proposed (accepted, reading)
                 | exception Refusal.Refused {reason = message; _} ->
                     Proof_trace.event Proof_trace.Engine "native certificate refused" (fun () -> message);
                     if generated = current && Option.is_none !refused then
                       refused := Some (Printf.sprintf "%s computed %s, which is refused: %s"
                                          name (Proof_trace.summary (Trace_printing.term value)) message);
                     attempt ((described ^ " proposed a certificate the checker refuses: " ^ message) :: reasons) rest)
            | exception Refusal.Refused {reason; _} -> attempt ((described ^ " refused: " ^ reason) :: reasons) rest
            (* A provider is generated native code outside the kernel's
               trust, so a runtime fault of its own is a refusal; control
               exceptions and Graded's own faults pass. *)
            | exception (Invalid_argument _ | Not_found | Division_by_zero as fault) ->
                attempt ((described ^ " failed: " ^ Printexc.to_string fault) :: reasons) rest
            | exception Allowance_spent reason ->
                let reason = described ^ " ran out: " ^ reason in
                Proof_trace.event Proof_trace.Engine "native search exhausted" (fun () -> reason);
                Exhausted reason in
      attempt [] providers

(* The constant with the dictionaries it is applied to first is the
   function a provider implements, as a class-generic constant is exported
   at an instance; the arguments after them are its inputs. *)
let split (environment : Computation.environment) term =
  let head, arguments = Syntax.strip_applications term in
  let rec split function_ = function
    | argument :: rest when environment.algebra.is_class (type_of argument) ->
        split (make_application (function_, argument)) rest
    | inputs -> function_, inputs in
  split head arguments

let propose ~allowance ~accept environment goal ~search problem =
  Mechanism_usage.(note_engine Native_search);
  let search, inputs = split environment search in
  run ~allowance ~accept environment goal ~search (inputs @ [problem])

let evaluate ~allowance environment goal term =
  Mechanism_usage.(note_engine Native_search);
  let search, inputs = split environment term in
  run ~allowance ~accept:Fun.id environment goal ~search inputs
