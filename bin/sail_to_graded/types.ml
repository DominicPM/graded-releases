open Libsail
open Ast
open Ast_util

exception Unsupported of string

let unsupported text = raise (Unsupported text)

(* Width variables of bit vectors become the type variables of the dimension
   class, in order of first appearance within one declaration. *)
let greek = [| "α"; "β"; "γ"; "δ"; "ε"; "ζ"; "η"; "θ" |]

let width_variables : (string, string) Hashtbl.t = Hashtbl.create 8
let type_variables : (string, string) Hashtbl.t = Hashtbl.create 8
let equality_parameters = ref Ast_compare.KidSet.empty
let indexed_unions = Hashtbl.create 16
let constructor_carriers : (string, typ) Hashtbl.t = Hashtbl.create 16
let record_indices : (string, kid list * nexp list) Hashtbl.t = Hashtbl.create 16

let is_indexed_union id = Hashtbl.mem indexed_unions (string_of_id id)
let constructor_carrier id = Hashtbl.find_opt constructor_carriers (string_of_id id)

let record_widths id args =
  match Hashtbl.find_opt record_indices (string_of_id id) with
  | None -> None
  | Some (parameters, widths) ->
      if List.length parameters <> List.length args then unsupported ("arity of " ^ string_of_id id);
      let bindings = List.fold_left2 (fun map kid (A_aux (arg, _)) ->
        match arg with
        | A_nexp value -> Ast_compare.KBindings.add kid value map
        | _ -> unsupported ("an index of " ^ string_of_id id))
        Ast_compare.KBindings.empty parameters args in
      Some (List.map (fun width -> nexp_simp (subst_kids_nexp bindings width)) widths)

let fresh_variable name =
  let used table letter = Hashtbl.fold (fun _ value found -> found || value = letter) table false in
  match Array.find_opt (fun letter -> not (used width_variables letter || used type_variables letter)) greek with
  | Some letter -> letter
  | None -> unsupported ("too many type variables at " ^ name)

let bind_type_parameters quantifier =
  quant_kopts quantifier |> List.filter is_typ_kopt |> List.map (fun kopt ->
    let name = string_of_kid (kopt_kid kopt) in
    match Hashtbl.find_opt type_variables name with
    | Some letter -> letter
    | None ->
        let letter = fresh_variable name in
        Hashtbl.add type_variables name letter;
        letter)

let parameters quantifier =
  let kinds, constraints = quant_split quantifier in
  if constraints <> [] || not (List.for_all is_typ_kopt kinds) then
    unsupported "type declarations with numeric or Boolean parameters or constraints";
  match bind_type_parameters quantifier with
  | [] -> ""
  | names -> " " ^ String.concat " " names

let width_variable kid =
  let name = string_of_kid kid in
  match Hashtbl.find_opt width_variables name with
  | Some letter -> letter
  | None ->
      let letter = fresh_variable name in
      Hashtbl.replace width_variables name letter;
      letter

let width_variables_written () =
  Hashtbl.fold (fun name text found -> if Array.mem text greek then name :: found else found) width_variables []
  |> List.sort compare

let names_width kid = Hashtbl.mem width_variables (string_of_kid kid)

let bind_width kid text = Hashtbl.replace width_variables (string_of_kid kid) text

(* The change of variables of the current declaration: each width variable
   that a width of its signature was solved for, with its value in the
   variable that stands for that width. *)
let changes : (string, nexp) Hashtbl.t = Hashtbl.create 4

let change_width kid value = Hashtbl.replace changes (string_of_kid kid) value

(* The widths of the current declaration's body that Sail proves equal to
   a width of its signature wherever they occur, each with that width, as
   ['esize * div('M, 'esize)] is ['M] once DecodeBitMasks asserts it. *)
let equal_widths : (nexp * nexp) list ref = ref []

let equate_widths pairs = equal_widths := pairs

let equal_width n =
  match List.find_opt (fun (m, _) -> nexp_identical (nexp_simp m) (nexp_simp n)) !equal_widths with
  | Some (_, w) -> w
  | None -> n

(* A width as a sum of multiples of variables and a constant, when it is
   one: the coefficients of the variables, in order of first appearance,
   and the constant. *)
type linear = { terms : (kid * Big_int.num) list; constant : Big_int.num }

let rec linear (Nexp_aux (aux, _)) =
  let scale k l = { terms = List.map (fun (kid, c) -> (kid, Big_int.mul k c)) l.terms; constant = Big_int.mul k l.constant } in
  let add a b =
    let merged =
      List.fold_left (fun terms (kid, c) ->
        if List.exists (fun (k, _) -> Ast_compare.Kid.compare k kid = 0) terms then
          List.map (fun (k, d) -> if Ast_compare.Kid.compare k kid = 0 then (k, Big_int.add c d) else (k, d)) terms
        else terms @ [(kid, c)]) a.terms b.terms in
    { terms = List.filter (fun (_, c) -> not (Big_int.equal c Big_int.zero)) merged; constant = Big_int.add a.constant b.constant } in
  match aux with
  | Nexp_constant c -> Some { terms = []; constant = c }
  | Nexp_var kid -> Some { terms = [(kid, Big_int.of_int 1)]; constant = Big_int.zero }
  | Nexp_sum (a, b) -> Option.bind (linear a) (fun a -> Option.map (add a) (linear b))
  | Nexp_minus (a, b) -> Option.bind (linear a) (fun a -> Option.map (fun b -> add a (scale (Big_int.of_int (-1)) b)) (linear b))
  | Nexp_neg a -> Option.map (scale (Big_int.of_int (-1))) (linear a)
  | Nexp_times (a, b) ->
      (match (linear a, linear b) with
       | Some { terms = []; constant }, Some l | Some l, Some { terms = []; constant } -> Some (scale constant l)
       | _ -> None)
  | _ -> None

(* The width of a linear form: its positive multiples and its constant,
   added, less its negative multiples and constant: ['M + 'lsb - 1],
   [64 - 'n]. *)
let of_linear l =
  let multiple (kid, c) = if Big_int.equal (Big_int.abs c) (Big_int.of_int 1) then nvar kid else ntimes (nconstant (Big_int.abs c)) (nvar kid) in
  let positive = List.map multiple (List.filter (fun (_, c) -> Big_int.greater c Big_int.zero) l.terms)
  and negative = List.map multiple (List.filter (fun (_, c) -> Big_int.less c Big_int.zero) l.terms) in
  let positive, negative =
    if Big_int.greater l.constant Big_int.zero then (positive @ [nconstant l.constant], negative)
    else if Big_int.less l.constant Big_int.zero then (positive, negative @ [nconstant (Big_int.abs l.constant)])
    else (positive, negative) in
  let sum = function first :: rest -> Some (List.fold_left nsum first rest) | [] -> None in
  match (sum positive, negative) with
  | None, [] -> nint 0
  | Some n, _ -> List.fold_left nminus n negative
  | None, first :: rest -> List.fold_left nminus (Nexp_aux (Nexp_neg first, Parse_ast.Unknown)) rest

(* A width in its normal form: a linear width as {!of_linear} writes it,
   and a quotient of one by a constant that divides each of its
   coefficients and its constant, the quotient's linear form. *)
let rec normal (Nexp_aux (aux, l) as n) =
  match linear n with
  | Some form -> of_linear form
  | None ->
      (match aux with
       | Nexp_app (id, [numerator; Nexp_aux (Nexp_constant k, _)]) when string_of_id id = "div" && Big_int.greater k Big_int.zero ->
           let divides c = Big_int.equal (Big_int.modulus c k) Big_int.zero in
           (match linear numerator with
            | Some form when divides form.constant && List.for_all (fun (_, c) -> divides c) form.terms ->
                of_linear { terms = List.map (fun (kid, c) -> (kid, Big_int.div c k)) form.terms; constant = Big_int.div form.constant k }
            | _ -> Nexp_aux (Nexp_app (id, [normal numerator; nconstant k]), l))
       | Nexp_sum (a, b) -> Nexp_aux (Nexp_sum (normal a, normal b), l)
       | Nexp_minus (a, b) -> Nexp_aux (Nexp_minus (normal a, normal b), l)
       | Nexp_times (a, b) -> Nexp_aux (Nexp_times (normal a, normal b), l)
       | Nexp_app (id, arguments) -> Nexp_aux (Nexp_app (id, List.map normal arguments), l)
       | _ -> n)

let rec expressible (Nexp_aux (aux, _)) =
  match aux with
  | Nexp_constant _ | Nexp_var _ -> true
  | Nexp_sum (a, b) | Nexp_times (a, b) -> expressible a && expressible b
  | _ -> false

let simplified n =
  let simple = nexp_simp n in
  if expressible simple then simple else normal n

let changed n =
  let n = equal_width n in
  let solved = List.filter (fun kid -> Hashtbl.mem changes (string_of_kid kid)) (Ast_compare.KidSet.elements (tyvars_of_nexp n)) in
  simplified (List.fold_left (fun n kid -> nexp_subst kid (arg_nexp (Hashtbl.find changes (string_of_kid kid))) n) n solved)

(* The widths of the current declaration that are bounded at run time:
   the type variables of widths known only when it runs, as ['len] of [let
   'len = Min(len, N - shift)], each with the Graded width of the word that
   holds each word whose width names it, with its digits from its own
   width up clear. *)
let bounded : (string, string) Hashtbl.t = Hashtbl.create 4

let bound_widths holding = List.iter (fun (kid, text) -> Hashtbl.replace bounded (string_of_kid kid) text) holding

let bounded_kid kid = Hashtbl.mem bounded (string_of_kid kid)

let dynamic = ref Ast_compare.KidSet.empty

let set_dynamic_widths kids = dynamic := Ast_compare.KidSet.of_list kids

let reset_widths () = Hashtbl.reset width_variables; Hashtbl.reset type_variables;
  equality_parameters := Ast_compare.KidSet.empty;
  Hashtbl.reset changes; equal_widths := []; Hashtbl.reset bounded;
  dynamic := Ast_compare.KidSet.empty

(* Word abbreviations, such as a register with no fields. *)
let transparent : (string, typ) Hashtbl.t = Hashtbl.create 1024

(* Indexed synonyms are expanded at their checked uses. Their Sail
   parameters need not correspond to any Graded type parameters. *)
let indexed_aliases : (string, typquant * typ) Hashtbl.t = Hashtbl.create 16

(* Written alias bodies, before Sail expands their numeric refinements. *)
let aliases : (string, typquant * typ) Hashtbl.t = Hashtbl.create 128

let instantiate_alias name (quantifier, body) arguments =
  let parameters = quant_kopts quantifier in
  if List.length parameters <> List.length arguments then unsupported ("arity of " ^ name);
  let bindings = List.fold_left2 (fun bindings parameter argument ->
        Ast_compare.KBindings.add (kopt_kid parameter) argument bindings)
      Ast_compare.KBindings.empty parameters arguments in
  Type_check.subst_unifiers bindings body

let alias_application name arguments =
  match Hashtbl.find_opt indexed_aliases name, Hashtbl.find_opt aliases name with
  | Some ((quantifier, _) as alias), _ | None, Some ((quantifier, _) as alias)
      when List.length (quant_kopts quantifier) = List.length arguments ->
      Some (instantiate_alias name alias arguments)
  | _ -> None

let alias_body (Typ_aux (shape, _)) =
  match shape with
  | Typ_id id -> alias_application (string_of_id id) []
  | Typ_app (id, arguments) -> alias_application (string_of_id id) arguments
  | _ -> None

let rec stored_as_natural (Typ_aux (shape, _) as typ) =
  let named id =
    let name = string_of_id id in
    let role = "sail type " ^ name in
    if name = "nat" then true
    else if Library.has role then Library.name role = "ℕ"
    else Option.fold ~none:false ~some:stored_as_natural (alias_body typ) in
  match shape with
  | Typ_id id | Typ_app (id, _) -> named id
  | Typ_exist (_, _, body) -> stored_as_natural body
  | _ -> false

(* The theories that own the types written so far. *)
let used : (string, unit) Hashtbl.t = Hashtbl.create 16

let used_here : (string, unit) Hashtbl.t = Hashtbl.create 16

let require theory = Hashtbl.replace used theory (); Hashtbl.replace used_here theory ()

let restart_imports () = Hashtbl.reset used_here

let imports_here () = List.sort compare (Hashtbl.fold (fun theory () all -> theory :: all) used_here [])

(* A declaration of the library, by its role in the binding table: its
   Graded name, with its owners imported. *)
let library role = List.iter require (Library.owners role); Library.name role

let imports () = List.sort compare (Hashtbl.fold (fun theory () all -> theory :: all) used [])

let reset_imports () = Hashtbl.reset used

(* The imports gathered so far, to restore when a declaration whose
   translation recorded more is left out. *)
let save_imports () =
  let saved = Hashtbl.copy used in
  fun () -> Hashtbl.reset used; Hashtbl.iter (Hashtbl.replace used) saved

(* A numeral width names a type of that size through the numerals of the
   dimension class, whose instances rest on the addition of naturals. *)
let width_numerals () =
  ignore (library "width numeral")

(* The model's numeric abbreviations, such as [type MAX_VL : Int = 2048],
   which a width may name. *)
let numeric : (string, nexp) Hashtbl.t = Hashtbl.create 64

let rec expand (Nexp_aux (aux, l) as n) =
  match aux with
  | Nexp_id id -> (match Hashtbl.find_opt numeric (string_of_id id) with Some value -> expand value | None -> n)
  | Nexp_sum (a, b) -> Nexp_aux (Nexp_sum (expand a, expand b), l)
  | Nexp_minus (a, b) -> Nexp_aux (Nexp_minus (expand a, expand b), l)
  | Nexp_times (a, b) -> Nexp_aux (Nexp_times (expand a, expand b), l)
  | Nexp_exp a -> Nexp_aux (Nexp_exp (expand a), l)
  | Nexp_neg a -> Nexp_aux (Nexp_neg (expand a), l)
  | _ -> n

(* A width variable that a branch fixes to a numeral, such as an
   existential width within the branch for one of its values, stands for
   that numeral, so that a width computed from it is the numeral of the
   result rather than a type of the same size. *)
let fixed n =
  let fix kid n =
    match Option.bind (Hashtbl.find_opt width_variables (string_of_kid kid)) int_of_string_opt with
    | Some value -> nexp_subst kid (arg_nexp (nint value)) n
    | None -> n in
  nexp_simp (Ast_compare.KidSet.fold fix (tyvars_of_nexp n) n)

(* A width in the dimension class, its variables given by [variable]: a
   numeral, which names a type of that size, a variable, or the sum or
   product of widths, which names the sum or product of their types, whose
   size is the sum or product of theirs ([word (2 × α)] for Sail's
   [bits(2 * 'esize)]). The operands of a sum or product are
   parenthesised unless they are numerals or variables. *)
let rec width ?(track_imports = true) ~variable n =
  let role = if track_imports then library else Library.name in
  match get_nexp_constant n with
  | Some value when Big_int.less_equal value Big_int.zero ->
      unsupported (Big_int.to_string value ^ ", a width that no type of the dimension class has")
  | Some value ->
      if track_imports then width_numerals ();
      Big_int.to_string value
  | None ->
      let operand n = let text = width ~track_imports ~variable n in if String.contains text ' ' then "(" ^ text ^ ")" else text in
      (match n with
       | Nexp_aux (Nexp_var kid, _) -> variable kid
       | Nexp_aux (Nexp_sum (a, b), _) -> operand a ^ " " ^ role "width sum" ^ " " ^ operand b
       | Nexp_aux (Nexp_times (a, b), _) ->
           (* A numeral comes first, so that one product has one spelling: dimension
              products are compared as written. *)
           let a, b = if get_nexp_constant a = None && get_nexp_constant b <> None then (b, a) else (a, b) in
           operand a ^ " " ^ role "width product" ^ " " ^ operand b
       | _ -> unsupported (string_of_nexp n))

let formal_width ~variable n = width ~variable (simplified (expand n))

let has_runtime_widths () = Hashtbl.length bounded > 0

let is_bounded n =
  has_runtime_widths () && Ast_compare.KidSet.exists bounded_kid (tyvars_of_nexp (changed (expand n)))

let has_dynamic_widths () = not (Ast_compare.KidSet.is_empty !dynamic)

let is_dynamic n =
  has_dynamic_widths () &&
  not (Ast_compare.KidSet.disjoint !dynamic (tyvars_of_nexp (changed (expand n))))

(* A width bounded at run time is that of the word holding it. *)
let carrier ~track_imports n =
  match List.find_opt bounded_kid (Ast_compare.KidSet.elements (tyvars_of_nexp (changed (expand n)))) with
  | Some kid -> Hashtbl.find bounded (string_of_kid kid)
  | None -> width ~track_imports ~variable:width_variable (fixed (changed (expand n)))

let width_text = carrier ~track_imports:true

let same_carrier a b =
  let carrier = carrier ~track_imports:false in
  carrier a = carrier b

(* The number that a width is in the branch being translated, when the
   branch fixes each width variable that it names to a numeral. *)
let branch_constant n =
  get_nexp_constant (fixed (changed (expand n)))

(* A width of the current declaration, parenthesised as the argument of a
   type when it is a sum or product. *)
let nexp n =
  let text = width_text n in
  if String.contains text ' ' then "(" ^ text ^ ")" else text

(* The word type of a numeral width. *)
let word_type width = width_numerals (); library "word" ^ " " ^ width

(* A single digit: Sail's [bit] and one-bit vectors, which a field of a
   record or of a register layout holds as a truth value. *)
let is_bit (Typ_aux (aux, _)) =
  match aux with
  | Typ_id id -> string_of_id id = "bit"
  | Typ_app (id, [A_aux (A_nexp width, _)]) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
      (match get_nexp_constant (nexp_simp width) with Some n -> Big_int.equal n (Big_int.of_int 1) | None -> false)
  | _ -> false

(* The single-digit fields of records, by [Record.Field], and the accessors
   of single-digit fields of register layouts, by Graded name: each is a
   truth value. *)
let boolean_fields : (string, unit) Hashtbl.t = Hashtbl.create 1024

let record_fields : (string, typ) Hashtbl.t = Hashtbl.create 1024

let boolean_accessors : (string, unit) Hashtbl.t = Hashtbl.create 4096

let boolean_field ~record field = Hashtbl.mem boolean_fields (record ^ "." ^ field)

let record_field_type ~record field = Hashtbl.find_opt record_fields (record ^ "." ^ field)

let boolean_accessor name = Hashtbl.mem boolean_accessors name

let parenthesise atomic text = if atomic && String.contains text ' ' then "(" ^ text ^ ")" else text

(* A type of Sail's own library that the Graded library provides, or a
   type of the model. *)
let refused_types : (string, string) Hashtbl.t = Hashtbl.create 128

let reset_refused_types () = Hashtbl.reset refused_types

let refusal_reason name = Hashtbl.find_opt refused_types name

let refuse_type name reason = Hashtbl.replace refused_types name reason

let require_type name =
  if not (Library.has ("sail type " ^ name)) then
    match Hashtbl.find_opt refused_types name with
    | Some reason -> unsupported ("type " ^ name ^ ", whose declaration was not translated: " ^ reason)
    | None -> ()

let check_type_name = ref (fun (_ : string) -> ())

let with_model_type_references action =
  let previous = !check_type_name in
  let references = Hashtbl.create 16 in
  check_type_name := (fun name ->
      previous name;
      Hashtbl.replace references name ());
  Fun.protect ~finally:(fun () -> check_type_name := previous) (fun () ->
      let result = action () in
      let names = Hashtbl.fold (fun name () found -> name :: found) references [] in
      result, List.sort String.compare names)

let memory_request_v2 = ref false

(* The two dependent counts are fields in the Graded record. Validate the
   source schema before erasing their type indices. A model-owned record
   of the same name continues through the ordinary declaration path. *)
let configure_memory_request_v2 ~model_owned env =
  memory_request_v2 := not model_owned &&
    match Type_check.Env.get_record (mk_id "Mem_request") env with
    | quantifier, fields ->
        let variables, constraints = quant_split quantifier in
        List.map (fun k -> string_of_kid (kopt_kid k), unaux_kind (kopt_kind k)) variables
          = ["'n", K_int; "'nt", K_int; "'addr_size", K_int; "'addr_space", K_type; "'mem_acc", K_type]
        && List.sort String.compare
             (List.map string_of_n_constraint (List.concat_map constraint_conj constraints))
           = ["'addr_size > 0"; "'n >= 0"; "'nt >= 0"]
        && List.map (fun (typ, field) -> string_of_id field, string_of_typ typ) fields
           = ["access_kind", "'mem_acc"; "address", "bitvector('addr_size)";
              "address_space", "'addr_space"; "size", "int('n)"; "num_tag", "int('nt)"]
    | exception Type_error.Type_error _ | exception Not_found -> false

let is_memory_request_v2 name = !memory_request_v2 && name = "Mem_request"

let memory_request_v2_field = function
  | "access_kind" -> "request_access_kind"
  | "address" -> "request_base_address"
  | "address_space" -> "request_address_space"
  | "size" -> "request_byte_count"
  | "num_tag" -> "request_tag_count"
  | name -> unsupported ("unknown version 2 memory request field " ^ name)

let bound_type name =
  if Library.has ("sail type " ^ name) then library ("sail type " ^ name)
  else (require_type name; !check_type_name name; Naming.type_name name)

let state_core = ref None

let use_state_core () = Option.iter require !state_core

let register_references = ref false

let with_register_references f =
  let previous = !register_references in
  register_references := true;
  Fun.protect ~finally:(fun () -> register_references := previous) f

let rec typ ?(atomic = false) (Typ_aux (aux, _) as whole) =
  match aux with
  | Typ_id id ->
      (match string_of_id id with
       | "bool" -> library "boolean"
       | "bit" -> parenthesise atomic (word_type "1")
       | "unit" -> "unit"
       | "int" -> library "integer"
       | "nat" -> "ℕ"
       | "real" -> library "real"
       | "string" when Library.has "string" -> library "string"
       | "string" -> unsupported "string, which needs the string type in the binding table"
       | name when Hashtbl.mem indexed_aliases name ->
           typ ~atomic (instantiate_alias name (Hashtbl.find indexed_aliases name) [])
       | name ->
           (match Hashtbl.find_opt transparent name with
            | Some (Typ_aux (Typ_exist _, _)) ->
                unsupported ("the hidden width of " ^ name ^ " has not been exposed by Sail's type checker")
            | Some target -> typ ~atomic target
            | None -> bound_type name))
  | Typ_app (id, args) ->
      (match (string_of_id id, args) with
       | "register", [A_aux (A_typ payload, _)] ->
           if not !register_references then
             unsupported "a register reference outside the functions of the machine";
           use_state_core ();
           parenthesise atomic (library "lens" ^ " State.state " ^ typ ~atomic:true payload)
       | ("bitvector" | "bits"), [A_aux (A_nexp width, _)] ->
           if is_dynamic width then library "runtime bitvector"
           else parenthesise atomic (library "word" ^ " " ^ nexp width)
       | ("atom" | "range" | "implicit"), _ -> library "integer"
       | "atom_bool", _ -> library "boolean"
       | name, [A_aux (A_nexp _, _); A_aux (A_nexp _, _); A_aux (A_nexp width, _);
                A_aux (A_typ space, _); A_aux (A_typ kind, _)] when is_memory_request_v2 name ->
           parenthesise atomic (String.concat " "
             [library "memory request v2"; nexp width; typ ~atomic:true space; typ ~atomic:true kind])
       (* A memory request of Sail's concurrency interface, over the
          widths of its virtual and physical addresses, its translation
          summary and the architecture's own access kinds: the library's
          memory access, whose number of bytes is a field, not part of its
          type, and for a write the value of that many bytes beside it. *)
       | (("Mem_read_request" | "Mem_write_request") as request),
         [A_aux (A_nexp size, _); A_aux (A_nexp virtual_width, _); A_aux (A_typ physical, _); A_aux (A_typ translation, _); A_aux (A_typ kinds, _)] ->
           let physical_width =
             match physical with
             | Typ_aux (Typ_app (bits, [A_aux (A_nexp width, _)]), _) when List.mem (string_of_id bits) ["bitvector"; "bits"] ->
                 nexp width
             | _ -> unsupported (string_of_typ whole) in
           let access =
             String.concat " "
               [library "memory access"; nexp virtual_width; physical_width; typ ~atomic:true translation; typ ~atomic:true kinds] in
           (* A write carries the value it writes beside its access, as a
              pair that is parenthesised wherever it is written, so that
              it stays one component of a product. *)
           if request = "Mem_read_request" then parenthesise atomic access
           else
             let value = app_typ (mk_id "option") [mk_typ_arg (A_typ (bitvector_typ (nexp_simp (ntimes (nint 8) size))))] in
             parenthesise true (access ^ " × " ^ typ value)
       | ("vector" | "list"), [_; A_aux (A_typ element, _)] | "list", [A_aux (A_typ element, _)] ->
           parenthesise atomic (library "list" ^ " " ^ typ ~atomic:true element)
       | name, args when Hashtbl.mem indexed_aliases name ->
           typ ~atomic (instantiate_alias name (Hashtbl.find indexed_aliases name) args)
       | name, args when Hashtbl.mem record_indices name ->
           let widths = Option.get (record_widths id args) in
           if List.exists is_bounded widths then unsupported ("a runtime width in the type " ^ string_of_typ whole);
           parenthesise atomic (String.concat " " (bound_type name :: List.map nexp widths))
       | name, args ->
           let arguments = List.map (fun (A_aux (arg, _)) ->
             match arg with
             | A_typ t -> typ ~atomic:true t
             | A_nexp n when is_indexed_union id && is_bounded n ->
                 unsupported ("a runtime width in the type " ^ string_of_typ whole)
             | A_nexp n -> nexp n
             | A_bool _ -> unsupported (string_of_typ whole)) args in
           parenthesise atomic (String.concat " " (bound_type name :: arguments)))
  | Typ_tuple parts ->
      let part (Typ_aux (aux, _) as t) = match aux with Typ_tuple _ -> "(" ^ typ t ^ ")" | _ -> typ t in
      parenthesise atomic (String.concat " × " (List.map part parts))
  | Typ_exist (kinds, _, body) ->
      if List.exists is_typ_kopt kinds then unsupported "existential type parameters";
      typ ~atomic body
  | Typ_var kid ->
      (match Hashtbl.find_opt type_variables (string_of_kid kid) with
       | Some name -> name
       | None -> unsupported ("unbound type parameter " ^ string_of_kid kid))
  | Typ_fn _ | Typ_bidir _ | Typ_internal_unknown -> unsupported (string_of_typ whole)

let check_closed ~declared payload =
  let previous = !check_type_name in
  let restore_imports = save_imports () in
  reset_widths ();
  check_type_name := (fun name ->
    if not (declared name) then unsupported ("type " ^ name ^ " has no translated declaration"));
  Fun.protect
    ~finally:(fun () -> check_type_name := previous; reset_widths (); restore_imports ())
    (fun () ->
      ignore (typ payload);
      match width_variables_written () with
      | [] -> ()
      | widths -> unsupported ("unbound widths " ^ String.concat ", " widths))

let documented sail_name = Documentation.block sail_name

(* Constructors can have curated documentation keyed by type and Sail
   member; without it, the type's documentation or pragma covers them. *)
let member_lines sail_name constructors =
  let member (source, constructor) =
    Documentation.member ~indent:2 (sail_name ^ "." ^ source) ^ "  " ^ constructor in
  String.concat " |\n" (List.map member constructors)

let rec range_bounds (BF_aux (range, _)) =
  let constant n =
    match get_nexp_constant (nexp_simp n) with
    | Some value ->
        (match Constant_arithmetic.nonnegative_int (Big_int.to_string value) with
         | Some position -> position
         | None -> unsupported ("bitfield position " ^ Big_int.to_string value ^ " is outside the supported range"))
    | None -> unsupported (string_of_nexp n) in
  match range with
  | BF_single position -> [(constant position, constant position)]
  | BF_range (high, low) -> [(constant high, constant low)]
  | BF_concat (a, b) -> range_bounds a @ range_bounds b

let declaration sail_name body =
  reset_widths ();
  match body () with
  | text -> Hashtbl.reset type_variables; Some text
  | exception (Unsupported reason | Naming.Unnamed reason) ->
      Hashtbl.reset type_variables;
      Hashtbl.replace refused_types sail_name reason;
      prerr_endline (Printf.sprintf "sail_to_graded: %s left out: %s" sail_name reason);
      None

(* A register layout: the word it lives in, and one accessor per field,
   from the most significant field down. The accessors are named after the
   register, without Sail's [_Type] suffix: [HCR_EL2_Type.TGE] is read by
   [hcr_el2_tge]. *)
(* The accessor of each field of a translated register layout, by the
   name of the getter [_get_T_F] that Sail generates for it. *)
let accessors : (string, string) Hashtbl.t = Hashtbl.create 4096

let field_accessor getter = Hashtbl.find_opt accessors getter

(* The translated register layouts, by Sail name, and the positions of
   each field, by the name of the updater [_update_T_F] Sail generates. *)
let layouts : (string, unit) Hashtbl.t = Hashtbl.create 1024

let field_positions : (string, (int * int) list) Hashtbl.t = Hashtbl.create 4096

(* The model's types whose equality is derived, by Sail name. *)
let equality_types : (string, unit) Hashtbl.t = Hashtbl.create 256

(* Discard only model-derived information. Library bindings remain in Library. *)
let equality_constructors : (string, unit) Hashtbl.t = Hashtbl.create 128

let constructor_has_equality name = Hashtbl.mem equality_constructors name

(* The surrounding constructors of a split union, from the member outward. *)
let constructor_groups = Hashtbl.create 128

let constructor_path member =
  Option.value ~default:[] (Hashtbl.find_opt constructor_groups member)

let enumeration_indices = Hashtbl.create 128

let enumeration_index id = Hashtbl.find_opt enumeration_indices (string_of_id id)

let reset_model () =
  state_core := None;
  memory_request_v2 := false;
  Hashtbl.reset equality_constructors;
  Hashtbl.reset constructor_groups;
  Hashtbl.reset enumeration_indices;
  Hashtbl.reset indexed_unions;
  Hashtbl.reset constructor_carriers;
  Hashtbl.reset record_indices;
  reset_widths ();
  Hashtbl.reset transparent;
  Hashtbl.reset indexed_aliases;
  Hashtbl.reset aliases;
  Hashtbl.reset numeric;
  Hashtbl.reset boolean_fields;
  Hashtbl.reset record_fields;
  Hashtbl.reset boolean_accessors;
  Hashtbl.reset accessors;
  Hashtbl.reset layouts;
  Hashtbl.reset field_positions;
  Hashtbl.reset equality_types;
  reset_refused_types ();
  reset_imports ()

let is_layout name = Hashtbl.mem layouts name

let field_updater updater = Hashtbl.find_opt field_positions updater

let bitfield sail_name name carrier fields =
  let stem =
    let suffix = "_type" in
    let n = String.length name - String.length suffix in
    if n > 0 && String.sub name n (String.length suffix) = suffix then String.sub name 0 n else name in
  let carrier_text = typ carrier in
  ignore (library "subrange"); width_numerals ();
  let first_high ranges = match ranges with (high, _) :: _ -> high | [] -> assert false in
  let ordered = List.sort (fun (_, a) (_, b) -> compare (first_high b) (first_high a)) fields in
  let accessor_name field = stem ^ "_" ^ String.concat "_" (Naming.words field) in
  let accessor (field, ranges) =
    let width (high, low) = Z.(add (sub (of_int high) (of_int low)) one) in
    let total = List.fold_left (fun n range -> Z.add n (width range)) Z.zero ranges in
    let detail = match ranges with
      | [(high, low)] when high = low -> Printf.sprintf "Bit %d." high
      | [(high, low)] -> Printf.sprintf "Bits %d to %d." high low
      | _ -> "Concatenated bit ranges, in source order." in
    let doc = Documentation.block ~detail:("(" ^ detail ^ ")") (sail_name ^ "." ^ field) in
    let name' = accessor_name field in
    let body = match ranges with
      | [(high, low)] when high = low ->
          ignore (library "bit read");
          Printf.sprintf "def %s : %s → %s where\n  %s value = value[%d]" name' name (library "boolean") name' high
      | [(high, low)] ->
          Printf.sprintf "def %s : %s → %s where\n  %s value = value[%d : %d]" name' name (word_type (Z.to_string total)) name' high low
      | _ ->
          ignore (library "concatenate");
          let parts = List.map (fun ((high, low) as range) ->
            Printf.sprintf "(value[%d : %d] : %s)" high low (word_type (Z.to_string (width range)))) ranges in
          Printf.sprintf "def %s : %s → %s where\n  %s value = %s (%s)" name' name (word_type (Z.to_string total)) name' (library "resize") (String.concat " ∥ " parts) in
    doc ^ body in
  let header = documented sail_name ^ "alias " ^ name ^ " = " ^ carrier_text in
  let text = String.concat "\n\n" (header :: List.map accessor ordered) in
  List.iter (fun (field, ranges) ->
    Naming.declare_global (accessor_name field);
    (match ranges with [(high, low)] when high = low -> Hashtbl.replace boolean_accessors (accessor_name field) () | _ -> ());
    Hashtbl.replace accessors ("_get_" ^ sail_name ^ "_" ^ field) (accessor_name field);
    Hashtbl.replace field_positions ("_update_" ^ sail_name ^ "_" ^ field) ranges) fields;
  Hashtbl.replace layouts sail_name ();
  text

(* The binding roles whose owners give values of a Sail type the library's
   equality, when they all have it: each library type by the role of its
   equality test, which the table lists with the theory of its instance, a
   type bound to the library as [sail type NAME] by [sail type NAME equal],
   and a type of the model by its derived equality. A type that the table
   gives no equality, such as a memory request, has none. *)
let rec equality_roles_with_parameters ~parameters (Typ_aux (aux, _)) =
  let equality_roles = equality_roles_with_parameters ~parameters in
  let role name = if Library.has name then Some [name] else None in
  let both a b = match (a, b) with Some a, Some b -> Some (a @ b) | _ -> None in
  let all types = List.fold_left (fun found t -> both found (equality_roles t)) (Some []) types in
  let named name =
    match Hashtbl.find_opt transparent name with
    | Some target -> equality_roles target
    | None when Library.has ("sail type " ^ name) -> role ("sail type " ^ name ^ " equal")
    | None -> if Hashtbl.mem equality_types name then Some [] else None in
  match aux with
  | Typ_id id ->
      (match string_of_id id with
       | "bool" -> role "boolean equal"
       | "bit" -> role "word equal"
       | "unit" -> role "unit equal"
       | "int" -> role "integer equal"
       | "nat" -> role "natural equal"
       | "real" -> role "real equal"
       | "string" -> role "string equal"
       | name when Hashtbl.mem indexed_aliases name ->
           equality_roles (instantiate_alias name (Hashtbl.find indexed_aliases name) [])
       | name -> named name)
  | Typ_app (id, args) ->
      (match (string_of_id id, args) with
       | ("bitvector" | "bits"), [_] -> role "word equal"
       | ("atom" | "range" | "implicit"), _ -> role "integer equal"
       | "atom_bool", _ -> role "boolean equal"
       | ("vector" | "list"), [_; A_aux (A_typ element, _)] | "list", [A_aux (A_typ element, _)] ->
           both (role "list equal") (equality_roles element)
       | name, args when Hashtbl.mem indexed_aliases name ->
           equality_roles (instantiate_alias name (Hashtbl.find indexed_aliases name) args)
       | name, args ->
           let parameters = List.filter_map (fun (A_aux (arg, _)) -> match arg with A_typ t -> Some t | _ -> None) args in
           both (named name) (all parameters))
  | Typ_tuple parts -> both (role "product equal") (all parts)
  | Typ_exist (_, _, body) -> equality_roles body
  | Typ_var kid when parameters && Hashtbl.mem type_variables (string_of_kid kid) -> Some []
  | Typ_var _ | Typ_fn _ | Typ_bidir _ | Typ_internal_unknown -> None

let equality_roles = equality_roles_with_parameters ~parameters:false

let require_equality typ =
  match equality_roles_with_parameters ~parameters:true typ with
  | None -> unsupported ("no decidable equality for " ^ string_of_typ typ)
  | Some roles ->
      List.iter (fun role -> List.iter require (Library.owners role)) roles;
      Ast_compare.KOptSet.iter (fun parameter ->
        if is_typ_kopt parameter then
          equality_parameters := Ast_compare.KidSet.add (kopt_kid parameter) !equality_parameters)
        (kopts_of_typ typ)

let required_equalities () = Ast_compare.KidSet.elements !equality_parameters

let equality_constraint kid =
  let letter = Hashtbl.find type_variables (string_of_kid kid) in
  library "equality class" ^ " " ^ letter

(* The clause that derives the equality of a model type from the roles of
   equality of the types it holds, when they all have one: the owners of
   those roles are imported, and the type is recorded as having equality. *)
let deriving_equality sail_name held =
  let combine found roles = match (found, roles) with Some a, Some b -> Some (a @ b) | _ -> None in
  match List.fold_left combine (Some []) held with
  | None -> ""
  | Some roles ->
      List.iter (fun role -> ignore (library role)) roles;
      Hashtbl.replace equality_types sail_name ();
      "\n  deriving " ^ library "equality class"

let is_unit (Typ_aux (aux, _)) = match aux with Typ_id unit -> string_of_id unit = "unit" | _ -> false

(* The roles of equality of the constructors of a union with the given
   payloads: none for a unit payload, which a constructor does not hold, and
   the equality of an enumeration's indices when no constructor holds one. *)
let payload_roles ~parameters payloads =
  if List.for_all is_unit payloads then [Some ["enumeration equal"]]
  else List.map (fun payload -> if is_unit payload then Some []
    else equality_roles_with_parameters ~parameters payload) payloads

let payload_equality_roles = payload_roles ~parameters:false

(* A wide union is represented by an ordered tree of small sums. Its
   public type has one branch per group, and each source constructor
   retains its name and payload at a leaf. The small arity keeps datatype
   proof construction tractable. *)
let union_group_arity = 32

let split_union ~sail_name ~name ~parameters members payloads =
  let arity = union_group_arity in
  let chunks entries =
    let rec take count group = function
      | rest when count = 0 -> List.rev group, rest
      | [] -> List.rev group, []
      | item :: rest -> take (count - 1) (item :: group) rest in
    let rec gather = function
      | [] -> []
      | entries ->
          let group, rest = take arity [] entries in
          group :: gather rest in
    gather entries in
  let deriving =
    deriving_equality sail_name
      (List.concat_map (payload_roles ~parameters:true) (chunks payloads)) in
  let next = ref 0 in
  let stem = Naming.words name |> List.map String.capitalize_ascii |> String.concat "" in
  let declarations = ref [] in
  let rec group entries =
    if List.length entries <= arity then entries else
    chunks entries |> List.map (fun entries ->
      incr next;
      let number = string_of_int !next in
      let part = Naming.fresh_generated (name ^ "_constructors_" ^ number) in
      let wrapper = Naming.fresh_generated (stem ^ "Group" ^ number) in
      Naming.declare_global wrapper;
      let body = entries |> List.map (fun (line, _) -> line) |> String.concat " |\n" in
      let doc = Documentation.docstring ("A group of constructors of " ^ sail_name ^ ".") in
      declarations := (doc ^ "data " ^ part ^ parameters ^ " =\n" ^ body ^ deriving) :: !declarations;
      let carrier = if parameters = "" then part else "(" ^ part ^ parameters ^ ")" in
      let paths = List.concat_map (fun (_, paths) ->
        List.map (fun (member, path) -> member, path @ [wrapper]) paths) entries in
      ("  " ^ wrapper ^ " " ^ carrier, paths))
    |> group in
  let leaves = List.map (fun (member, constructor) ->
    let doc = Documentation.member ~indent:2 (sail_name ^ "." ^ member) in
    (doc ^ "  " ^ constructor, [member, []])) members in
  let branches = group leaves in
  List.iter (fun (_, paths) -> List.iter (fun (member, path) ->
    Hashtbl.replace constructor_groups member path) paths) branches;
  let body = branches |> List.map fst |> String.concat " |\n" in
  String.concat "\n\n" (List.rev !declarations
    @ [documented sail_name ^ "data " ^ name ^ parameters ^ " =\n" ^ body ^ deriving])

(* The documentation of an enumeration's unspecified instance, within the line width. *)
let unknown_documentation name =
  let line = "/// An UNKNOWN `" ^ name ^ "` is the constructor at the index its digits name." in
  if Graded.length line <= Graded.line_width then line ^ "\n"
  else "/// An UNKNOWN `" ^ name ^ "` is the constructor at the index\n/// its digits name.\n"

(* The lines of [prefix[a; b; ...]suffix] within the line width: the items fill
   each line, and a later line is indented under the first item.
   The suffix follows the last item, on a line of its own when it does not fit. *)
let bracketed_lines ~prefix ~suffix items =
  let indent = String.make (Graded.length prefix + 1) ' ' in
  let count = List.length items in
  let words = List.mapi (fun i item -> item ^ (if i = count - 1 then "]" else ";")) items in
  let lines = Graded.fill_words ~first:(prefix ^ "[") ~margin:indent words in
  (* The suffix continues the last line, or the line after it when it does not fit. *)
  if suffix = "" then lines
  else
    match List.rev lines with
    | last :: earlier when Graded.length (last ^ suffix) <= Graded.line_width -> List.rev ((last ^ suffix) :: earlier)
    | reversed -> List.rev ((indent ^ String.trim suffix) :: reversed)

(* A numeric record index may select several distinct field widths.
   Abstract those widths independently and recover each one when the
   source record type is applied. Numeric field refinements are erased. *)
let indexed_record env quantifier fields =
  let kinds = quant_kopts quantifier in
  if not (List.for_all (fun k -> unaux_kind (kopt_kind k) = K_int) kinds) then
    unsupported "an indexed record with nonnumeric parameters";
  let scope = Type_check.Env.add_typquant Parse_ast.Unknown quantifier env in
  let indices = List.map kopt_kid kinds in
  let dependent typ = List.exists (fun kid -> Ast_compare.KidSet.mem kid (tyvars_of_typ typ)) indices in
  let fields = List.map (fun ((id, typ), annot) ->
    let typ = if dependent typ then Type_check.Env.expand_synonyms scope typ else typ in
    ((id, typ), annot)) fields in
  let rec widths (Typ_aux (shape, _) as typ) =
    match shape with
    | Typ_app (id, [A_aux (A_nexp width, _)])
      when List.mem (string_of_id id) ["bits"; "bitvector"] && dependent typ -> [width]
    | Typ_tuple parts -> List.concat_map widths parts
    | _ when not (dependent typ) || Type_check.destruct_numeric typ <> None -> []
    | Typ_app (id, _) when string_of_id id = "atom_bool" -> []
    | _ -> unsupported ("an indexed record field of type " ^ string_of_typ typ) in
  let widths = List.fold_left (fun found ((_, typ), _) ->
    List.fold_left (fun found width ->
      if List.exists (nexp_identical width) found then found else found @ [width])
      found (widths typ)) [] fields in
  if widths = [] then unsupported "an indexed record with no dependent word fields";
  let carriers = List.mapi (fun i width -> width, mk_kid ("record_width#" ^ string_of_int i)) widths in
  equate_widths (List.map (fun (width, kid) -> width, nvar kid) carriers);
  let parameters = List.map (fun (_, kid) -> width_variable kid) carriers in
  " " ^ String.concat " " parameters, fields, Some (indices, widths)

(* An existential word travels beside the scalar that records its effective
   width. The constructor stores the word in a closed carrier that Sail
   proves large enough at every allowed width. *)
let existential_carrier env (Typ_aux (shape, _)) =
  match shape with
  | Typ_exist (variables, constraint_, body) ->
      let indices = List.map kopt_kid variables |> Ast_compare.KidSet.of_list in
      let TypSchm_aux (TypSchm_ts (quantifier, _), _) =
        mk_typschm (List.map (fun variable -> mk_qi_kopt variable) variables @ [mk_qi_nc constraint_]) body in
      let scope = Type_check.Env.add_typquant Parse_ast.Unknown quantifier env in
      let body = Type_check.Env.expand_synonyms scope body in
      let rec parts (Typ_aux (shape, _) as typ) =
        match shape with Typ_tuple items -> List.concat_map parts items | _ -> [typ] in
      let leaves = parts body in
      let witness kid =
        List.exists (fun leaf ->
          Option.fold ~none:false ~some:(nexp_identical (nvar kid)) (Type_check.destruct_atom_nexp scope leaf)) leaves in
      let proves = Numeric_proof.prove __POS__ scope in
      let rec carrier (Typ_aux (shape, _) as typ) =
        match shape with
        | Typ_tuple items ->
            let stored = List.map carrier items in
            if List.for_all Option.is_none stored then None
            else Some (mk_typ (Typ_tuple (List.map2 (fun item stored -> Option.value ~default:item stored) items stored)))
        | Typ_app (id, [A_aux (A_nexp width, _)]) when List.mem (string_of_id id) ["bits"; "bitvector"] ->
            let used = Ast_compare.KidSet.inter indices (tyvars_of_nexp width) in
            if Ast_compare.KidSet.is_empty used then None else begin
              if not (Ast_compare.KidSet.for_all witness used && proves (nc_gt width (nint 0))) then
                unsupported ("an existential word without a positive width recorded in its payload: " ^ string_of_typ typ);
              let capacities = List.init 13 (fun exponent -> 1 lsl exponent) in
              match List.find_opt (fun limit -> proves (nc_lteq width (nint limit))) capacities with
              | Some limit -> Some (bitvector_typ (nint limit))
              | None -> unsupported ("no supported fixed carrier bounds " ^ string_of_nexp width)
            end
        | _ -> None in
      carrier body
  | _ -> None

let type_def ~env ~layout ~layout_error definition =
  let sail_name = string_of_id (id_of_type_def_aux definition) in
  if Library.has ("sail type " ^ sail_name) then None else
  match layout_error (id_of_type_def_aux definition) with
  | Some reason -> declaration sail_name (fun () -> unsupported reason)
  | None -> match Naming.type_name sail_name with
  | exception Naming.Unnamed reason ->
      Hashtbl.replace refused_types sail_name reason;
      prerr_endline (Printf.sprintf "sail_to_graded: %s left out: %s" sail_name reason);
      None
  | name ->
  match definition with
  | TD_enum (_, members, _) ->
      let siblings = List.map (fun (id, _) -> string_of_id id) members in
      declaration sail_name (fun () ->
        let constructors = List.map (Naming.constructor ~siblings) siblings in
        (* An UNKNOWN value of the enumeration is the constructor at the
           index its digits name, the first when they name none. *)
        ignore (library "choose from");
        let choice_text =
          let flat = "    choice digits = choose_from " ^ List.hd constructors ^ " [" ^ String.concat "; " constructors ^ "] digits" in
          let own_line = "      choose_from " ^ List.hd constructors ^ " [" ^ String.concat "; " constructors ^ "] digits" in
          if Graded.length flat <= Graded.line_width then flat
          else if Graded.length own_line <= Graded.line_width then "    choice digits =\n" ^ own_line
          else
            String.concat "\n"
              (["    choice digits ="; "      choose_from " ^ List.hd constructors]
               @ bracketed_lines ~prefix:"        " ~suffix:"" constructors
               @ ["        digits"]) in
        (* Every constructor is listed, so the list holds every value: the
           lookup of the position that [index] gives each constructor
           succeeds, which [nth_member_bound] turns into membership. The
           lookups are closed computations, so the proof costs the search
           steps of one induction rather than a simplification of the list
           for each constructor. *)
        let proof =
          String.concat "\n"
            (["proof -"]
             @ bracketed_lines ~prefix:"  have indexed: nth " constructors
                 ~suffix:(" (" ^ name ^ ".index y) = " ^ library "sail constructor Some" ^ " y for y")
             @ ["    by (induct y; compute add: " ^ name ^ ".index.simps)"]
             @ bracketed_lines ~prefix:"  have listed: x ∈ " ~suffix:" for x" constructors
             @ ["    using " ^ library "nth member bound" ^ "[OF indexed]";
                "    by blast";
                "  show ?thesis";
                "    by (simp add: choice.def " ^ library "choose from listed" ^ "[OF listed])";
                "qed"]) in
        let deriving = deriving_equality sail_name [Some ["enumeration equal"]] in
        if deriving <> "" then
          List.iter (fun constructor -> Hashtbl.replace equality_constructors constructor ()) constructors;
        Hashtbl.replace enumeration_indices sail_name (name ^ ".index", constructors);
        documented sail_name ^ "data " ^ name ^ " =\n" ^ member_lines sail_name (List.combine siblings constructors)
        ^ deriving
        ^ "\n\n" ^ unknown_documentation name
        ^ "instance " ^ library "unspecified" ^ " " ^ name ^ " where\n"
        ^ "  /// Select a value using the supplied choice digits.\n"
        ^ "  def choice : " ^ library "list" ^ " " ^ library "boolean" ^ " → " ^ name ^ " where\n"
        ^ choice_text ^ "\n"
        ^ proof)
  | TD_variant (owner, quantifier, members, _) ->
      let siblings = List.map (fun (Tu_aux (Tu_ty_id (_, id), _)) -> string_of_id id) members in
      declaration sail_name (fun () ->
        let kinds = quant_kopts quantifier in
        let indexed = List.exists (fun k -> unaux_kind (kopt_kind k) = K_int) kinds in
        let carriers = List.filter_map (fun (Tu_aux (Tu_ty_id (payload, id), _)) ->
          Option.map (fun carrier -> string_of_id id, carrier) (existential_carrier env payload)) members in
        let payload id payload = Option.value ~default:payload (List.assoc_opt (string_of_id id) carriers) in
        let payloads = List.map (fun (Tu_aux (Tu_ty_id (t, id), _)) -> payload id t) members in
        let parameters =
          if not indexed then parameters quantifier
          else
            let indices = kinds |> List.filter_map (fun k ->
              if unaux_kind (kopt_kind k) = K_int then Some (kopt_kid k) else None)
              |> Ast_compare.KidSet.of_list in
            let rec direct_widths (Typ_aux (typ, _) as payload) =
              match typ with
              | Typ_app (id, [A_aux (A_nexp width, _)]) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
                  tyvars_of_nexp width
              | Typ_app (id, _) when List.mem (string_of_id id) ["atom"; "range"; "implicit"] ->
                  Ast_compare.KidSet.empty
              | Typ_tuple parts ->
                  List.fold_left (fun widths part -> Ast_compare.KidSet.union widths (direct_widths part))
                    Ast_compare.KidSet.empty parts
              | _ when not (Ast_compare.KidSet.disjoint indices (tyvars_of_typ payload)) ->
                  unsupported ("an indexed payload with a nested carrier: " ^ string_of_typ payload)
              | _ -> Ast_compare.KidSet.empty in
            let widths = List.fold_left (fun widths payload -> Ast_compare.KidSet.union widths (direct_widths payload))
                Ast_compare.KidSet.empty payloads in
            ignore (bind_type_parameters quantifier);
            let bind k =
              let kid = kopt_kid k in
              match unaux_kind (kopt_kind k) with
              | K_type -> Hashtbl.find type_variables (string_of_kid kid)
              | K_int when Ast_compare.KidSet.mem kid widths -> width_variable kid
              | K_int -> unsupported ("the index " ^ string_of_kid kid ^ " has no word payload")
              | K_bool -> unsupported "an indexed union with a Boolean parameter" in
            " " ^ String.concat " " (List.map bind kinds) in
        let constructor (Tu_aux (Tu_ty_id (t, id), _)) =
          let head = Naming.constructor ~siblings (string_of_id id) in
          match payload id t with
          | Typ_aux (Typ_id unit, _) when string_of_id unit = "unit" -> head
          | single -> head ^ " " ^ typ ~atomic:true single in
        let declared_widths = width_variables_written () in
        let constructors = List.map constructor members in
        (match List.filter (fun width -> not (List.mem width declared_widths)) (width_variables_written ()) with
         | [] -> ()
         | widths -> unsupported ("unbound widths in constructor payloads: " ^ String.concat ", " widths));
        let nullary = List.filter_map (fun (Tu_aux (Tu_ty_id (t, id), _)) ->
            if is_unit (payload id t) then Some (Naming.constructor_of (string_of_id id)) else None) members in
        let members = List.combine siblings constructors in
        let text =
          if List.length members > union_group_arity
             && not (List.exists (fun payload -> Ast_compare.IdSet.mem owner (ids_of_typ payload)) payloads) then
            split_union ~sail_name ~name ~parameters members payloads
          else
            let deriving = deriving_equality sail_name (payload_roles ~parameters:true payloads) in
            (* A constructor without a payload of a type with an equality
               is tested by that equality, as an enumeration's is. *)
            if deriving <> "" && parameters = "" then
              List.iter (fun constructor -> Hashtbl.replace equality_constructors constructor ()) nullary;
            documented sail_name ^ "data " ^ name ^ parameters ^ " =\n" ^ member_lines sail_name members ^ deriving in
        if indexed then Hashtbl.replace indexed_unions sail_name ();
        List.iter (fun (constructor, carrier) -> Hashtbl.replace constructor_carriers constructor carrier) carriers;
        text)
  | TD_record (_, quantifier, fields, _) ->
      declaration sail_name (fun () ->
        let parameters, fields, indices =
          if List.exists (fun k -> unaux_kind (kopt_kind k) = K_int) (quant_kopts quantifier)
          then (try indexed_record env quantifier fields with
            Type_error.Type_error (_, error) -> unsupported (fst (Type_error.string_of_type_error error)))
          else parameters quantifier, fields, None in
        List.iter (fun ((id, t), _) ->
          let field = Naming.field ~record:sail_name (string_of_id id) in
          Naming.declare_global field;
          Naming.declare_global ("with_" ^ field);
          Hashtbl.replace record_fields (sail_name ^ "." ^ string_of_id id) t;
          if is_bit t then Hashtbl.replace boolean_fields (sail_name ^ "." ^ string_of_id id) ()) fields;
        (* A field of one digit is a truth value. *)
        let field ((id, t), _) =
          let doc =
            Documentation.member ~indent:2
              (sail_name ^ "." ^ string_of_id id) in
          doc ^ "  " ^ Naming.field ~record:sail_name (string_of_id id) ^ " : " ^ (if is_bit t then library "boolean" else typ t) in
        let fields_text = String.concat ",\n" (List.map field fields) in
        let deriving =
          deriving_equality sail_name
            (List.map (fun ((_, t), _) -> if is_bit t then Some ["boolean equal"]
              else equality_roles_with_parameters ~parameters:true t) fields) in
        let text = documented sail_name ^ "structure " ^ name ^ parameters ^ " =\n" ^ fields_text ^ deriving in
        Option.iter (Hashtbl.replace record_indices sail_name) indices;
        text)
  | TD_abbrev (id, quantifier, A_aux (A_typ (Typ_aux (Typ_app (word, _), _) as t), _))
    when layout id = None && List.mem (string_of_id word) ["bitvector"; "bits"]
      && not (List.exists is_typ_kopt (quant_kopts quantifier)) ->
      Hashtbl.replace transparent sail_name t;
      None
  | TD_abbrev (id, quantifier, A_aux (A_typ (Typ_aux (Typ_exist (variables, _,
        Typ_aux (Typ_app (word, [A_aux (A_nexp width, _)]), _)), _) as t), _))
    when layout id = None && quant_kopts quantifier = []
      && List.mem (string_of_id word) ["bitvector"; "bits"]
      && List.exists (fun variable -> Ast_compare.KidSet.mem (kopt_kid variable) (tyvars_of_nexp width)) variables ->
      (* A source use must supply the width by opening the synonym. There
         is no closed Graded alias for a word of an unknown dimension. *)
      Hashtbl.replace transparent sail_name t;
      None
  | TD_abbrev (id, quantifier, A_aux (A_typ t, _))
    when layout id = None &&
         (List.exists (fun k -> not (is_typ_kopt k)) (quant_kopts quantifier)
          || snd (quant_split quantifier) <> []) ->
      Hashtbl.replace indexed_aliases sail_name (quantifier, t);
      None
  | TD_abbrev (id, quantifier, A_aux (A_typ t, _)) ->
      declaration sail_name (fun () ->
        match layout id with
        | Some fields -> bitfield sail_name name t fields
        | None ->
            let parameters = parameters quantifier in
            let body = typ t in
            Hashtbl.replace aliases sail_name (quantifier, t);
            documented sail_name ^ "alias " ^ name ^ parameters ^ " = " ^ body)
  | TD_bitfield (_, carrier, fields) ->
      declaration sail_name (fun () ->
        bitfield sail_name name carrier (List.map (fun ((id, range), _) -> (string_of_id id, range_bounds range)) fields))
  | TD_abbrev (_, _, A_aux (A_nexp n, _)) ->
      Hashtbl.replace numeric sail_name n;
      None
  (* The checked environment expands these predicates in numeric constraints.
     They have no corresponding runtime type declaration. *)
  | TD_abbrev (_, _, A_aux (A_bool _, _)) -> None
  | TD_abstract _ ->
      Hashtbl.replace refused_types sail_name "unsupported type declaration";
      None
