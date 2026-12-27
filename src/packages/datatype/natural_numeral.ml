[@@@warning "+4"]

open Kernel
open Syntax

type t = { zero : term; one : term; numeral : term; digits : Numeral.digits; laws : thm list }

let operation name = Algebra_laws.operations ^ name

(* The prelude constant [name] at [ℕ], with the dictionaries of its classes
   there, or why it has none. *)
let at_naturals syntax name =
  let signature = syntax.Syntax_context.signature in
  if not (declares_constant signature name) then Error ("the prelude declares no " ^ name)
  else
    let generic = make_constant signature (name, []) in
    let constant = make_constant signature
        (name, List.map (fun variable -> (nat_type, to_type_variable variable)) (type_variables (type_of generic))) in
    let resolve type_class =
      match Dictionary.resolve syntax ~scope:[] (make_type signature (Ident.to_string type_class, [ nat_type ])) with
      | Ok dictionary -> Ok (type_class, dictionary)
      | Error _ -> Error ("there is no instance of " ^ Ident.to_string type_class ^ " at ℕ") in
    let rec all found = function
      | [] -> Ok (List.rev found)
      | type_class :: rest -> Result.bind (resolve type_class) (fun dictionary -> all (dictionary :: found) rest) in
    Result.map (fun dictionaries -> make_applications (constant, List.map snd dictionaries), dictionaries)
      (all [] (Dictionary.arguments syntax name))

(* The unfoldings of the instance a closed dictionary names. *)
let unfoldings syntax dictionary =
  let name = match strip_applications dictionary with
    | (Constant _ as head), [] -> Some (fst (destruct_constant head))
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
  match List.find_opt (fun (_, (instance : Class_registry.instance)) -> Some (Ident.to_string instance.name) = name)
          (Class_registry.known_instances syntax.Syntax_context.classes) with
  | Some (_, instance) -> instance.unfoldings
  | None -> []

(* The code equations of a constant, if it has any. *)
let code_equations (snapshot : Environment.snapshot) name =
  match constant_symbol_opt snapshot.syntax.signature name with
  | None -> []
  | Some symbol -> match Code_registry.find snapshot.code symbol with
    | Some entry -> Logic.conjuncts entry.equations
    | None -> []

(* The constants a theorem's right sides mention. *)
let mentioned law =
  let rec constants found tm = match tm with
    | Constant _ -> fst (destruct_constant tm) :: found
    | Application (f, x, _) -> constants (constants found f) x
    | Abstraction (_, body, _) -> constants found body
    | Variable _ -> found in
  constants [] (right_side (snd (strip_forall (conclusion law))))

let numeral_at numerals k =
  if k < 0 then invalid_arg "natural numeral: a negative number"
  else if k = 0 then numerals.zero
  else if k = 1 then numerals.one
  else make_application (numerals.numeral, Numeral.term numerals.digits (Big_natural.of_int k))

let resolve (snapshot : Environment.snapshot) =
  let syntax = snapshot.syntax in
  match Numeral.digits syntax.signature with
  | None -> Error "the prelude declares no binary digits"
  | Some digits ->
      let ( let* ) = Result.bind in
      let* zero, zero_dictionaries = at_naturals syntax (operation "zero_value") in
      let* one, one_dictionaries = at_naturals syntax (operation "one_value") in
      let* numeral, numeral_dictionaries = at_naturals syntax (operation "numeral") in
      (* The numeral's equations and the instances' unfoldings, then the
         code equations of each further constant they reach that takes no
         dictionary: a method's meaning at ℕ is its instance's. *)
      let dictionaries = List.map snd (zero_dictionaries @ one_dictionaries @ numeral_dictionaries) in
      let start = code_equations snapshot (operation "numeral") @ List.concat_map (unfoldings syntax) dictionaries in
      let primitive = [ fst (destruct_constant (fst (destruct_application (make_successor zero_term)))) ] in
      let rec close laws seen = function
        | [] -> laws
        | name :: rest when List.mem name seen -> close laws seen rest
        | name :: rest ->
            let reached = if Dictionary.arguments syntax name <> [] then [] else code_equations snapshot name in
            close (laws @ reached) (name :: seen) (List.concat_map mentioned reached @ rest) in
      let laws = close start (primitive @ [ operation "numeral" ]) (List.concat_map mentioned start) in
      let numerals = { zero; one; numeral; digits; laws } in
      (* The numerals below four take every digit and both sides of the
         addition the others are computed by. *)
      let successors = Constructor_distinctness.successor_form ~laws:(Constructor_distinctness.computing laws) in
      match List.iter (fun k -> ignore (successors (numeral_at numerals k))) [ 0; 1; 2; 3 ] with
      | () -> Ok numerals
      | exception Refusal.Refused {reason; _} -> Error ("the natural numerals do not compute to successors: " ^ reason)

let numeral = numeral_at

let laws numerals = numerals.laws
