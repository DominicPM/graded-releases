open Libsail
open Ast
open Ast_util
module G = Graded
open Library_terms

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun text -> raise (Unsupported text)) fmt

type kind = Natural | Integer

(* The kinds that the values a function returns are made: of an integer
   result its own, and of a tuple result the shape of each component, or
   none for a component that is not numeric. *)
type shape = Number of kind | Word_carrier of string | Components of shape option list

(* A local whose name a definition, accessor or lens has is marked while
   its scope is translated, so that its uses are told apart from uses of
   the definition, which keep the plain name; {!resolve} names it when the
   whole definition is translated. *)
let marker = "\000"

let mark name = if Naming.global name then name ^ marker else name

(* A variable in scope: its term, integer kind or product storage when
   known, whether it has its own binder, and known nonnegativity. *)
type local = { term : G.term; kind : kind option; storage : shape option; binder : bool; nonnegative : bool }

(* The variables in scope, by Sail name, each with the term that stands
   for it; the value of each width variable; the names chosen in advance
   for temporaries that a later [let] names; the registers whose values
   have been read into variables since the last write; by Sail name, the
   variables whose widths the sizes name; the Sail expressions in the
   scope of a test's temporaries, its own and its branches; and the names
   of results whose temporaries in scope are named after their
   arguments. *)
type context = {
  locals : (string * local) list;
  sizes : (string * (unit -> G.term * kind)) list;
  universal : string list;
  renames : (string * string) list;
  read : (string * G.term) list;
  returns : shape option;
  entries : (Type_check.tannot exp * G.term) list;
  pinned : (string * string) list;
  following : Type_check.tannot exp list;
  by_argument : string list;
  early : bool;
  escaping : bool;
  returned : shape option;
}

(* [returns] is the shape of the function's numeric result, which the
   values it returns are made, and [returned] keeps it for the early
   returns of a pure body ([early]) or of a computation ([escaping])
   within computations whose own results are not the function's. *)
let context ?returns ?(universal = []) ?(parameter_storage = []) ~parameters ~sizes () =
  { locals = List.map (fun (sail, name, kind) ->
      let storage = List.assoc_opt sail parameter_storage in
      sail, { term = G.Name name; kind; storage; binder = true; nonnegative = false }) parameters;
    sizes = List.map (fun (kid, term) -> (string_of_kid kid, term)) sizes;
    universal = List.map string_of_kid universal;
    renames = [];
    read = [];
    returns;
    entries = [];
    pinned = [];
    following = [];
    by_argument = [];
    early = false;
    escaping = false;
    returned = returns }

(* The context of a computation whose result is not the function's. *)
let operand ctx = { ctx with returns = None }

let bind_term ctx sail term kind =
  { ctx with locals = (sail, { term; kind; storage = None; binder = false; nonnegative = false }) :: ctx.locals }

(* An additional Sail name for an existing parameter, not another binder. *)
let alias_parameter ctx sail name kind = bind_term ctx sail (G.Name name) kind

let unmarked name =
  let k = String.length marker and n = String.length name in
  if n > k && String.sub name (n - k) k = marker then String.sub name 0 (n - k) else name

(* Whether a binder named [binder] hides the local [name] of [term]: a
   binder of a marked name is renamed where a definition of its name is
   used, so hides only that name, while one of a plain name also hides
   the marked one, which may print as it. *)
let hides binder term =
  Simplify.occurrences binder term > 0 || (unmarked binder = binder && Simplify.occurrences (binder ^ marker) term > 0)

(* A binder of the variable [sail] named [name]. A register value read
   into a variable of that name is no longer known; a vector entry or a
   width named by another variable of that name would be hidden, which is
   refused. *)
let bind ?storage ctx sail name kind =
  if List.exists (fun (_, t) -> hides name t) ctx.entries then
    unsupported "a variable %s in the scope of a vector entry of that name" (unmarked name);
  (match List.find_opt (fun (other, n) -> other <> sail && hides name (G.Name n)) ctx.pinned with
   | Some (other, _) -> unsupported "the variable %s is hidden by %s, whose name is also %s" other sail (unmarked name)
   | None -> ());
  { ctx with
    locals = (sail, { term = G.Name name; kind; storage; binder = true; nonnegative = false }) :: ctx.locals;
    read = List.filter (fun (_, t) -> not (hides name t)) ctx.read }

(* A variable's entry, refused when a later binder of another variable
   takes a name that its term uses, which would hide it: no name stands
   for two variables at once. *)
let local_entry ctx sail =
  let rec find newer = function
    | [] -> None
    | (s, l) :: _ when s = sail ->
        (match List.find_opt (fun (other, l') ->
                 other <> sail && l'.binder && (match l'.term with G.Name b -> hides b l.term | _ -> false)) newer with
         | Some (other, { term = G.Name b; _ }) ->
             unsupported "the variable %s is hidden by %s, whose name is also %s" sail other (unmarked b)
         | _ -> Some l)
    | entry :: older -> find (entry :: newer) older in
  find [] ctx.locals

(* A bound vector can witness its width through the operation of its
   carrier. Fixed words use [width] and runtime bitvectors carry a size. *)
let sized_by ctx bound rhs =
  let rec id (P_aux (aux, _)) = match aux with P_id i -> Some i | P_typ (_, p) | P_var (p, _) -> id p | _ -> None in
  let width_kid =
    let env = Type_check.env_of rhs in
    match Type_check.destruct_bitvector env (Type_check.Env.expand_synonyms env (Type_check.typ_of rhs)) with
    | Some n -> (match nexp_simp n with
        | Nexp_aux (Nexp_var kid, _) -> Some (string_of_kid kid, Types.is_dynamic n)
        | _ -> None)
    | None -> None in
  match (id bound, width_kid) with
  | Some i, Some (kid, dynamic) when List.mem kid ctx.universal ->
      (match List.assoc_opt (string_of_id i) ctx.locals with
       | Some { term = G.Name name; _ } ->
           let role = if dynamic then "runtime bitvector size" else "width" in
           { ctx with
             sizes = (kid, fun () -> (library role [G.Name name], Natural)) :: ctx.sizes;
             pinned = (string_of_id i, name) :: ctx.pinned;
             universal = List.filter (fun k -> k <> kid) ctx.universal }
       | _ -> ctx)
  | _ -> ctx

(* After a computation that may write registers, no register value read
   before it is known. *)
let forget ctx = { ctx with read = [] }

(* The context of a test [condition] of [arms]: the expressions in the
   scope of its temporaries. *)
let testing ctx condition arms = { ctx with following = condition :: arms }

let proves_numeric_type env typ predicate =
  match Type_check.destruct_numeric (Type_check.Env.expand_synonyms env typ) with
  | Some (kids, constraints, nexp) ->
      let env =
        List.fold_left (fun env kid -> Type_check.Env.add_typ_var Parse_ast.Unknown (mk_kopt K_int kid) env) env kids in
      let env = Type_check.Env.add_constraint constraints env in
      Numeric_proof.prove __POS__ env (predicate nexp)
  | None -> false

let kind_of_typ env typ =
  if proves_numeric_type env typ (fun n -> nc_gteq n (nint 0)) then Natural else Integer

let is_integer env typ = Type_check.destruct_numeric (Type_check.Env.expand_synonyms env typ) <> None

let rec coerce wanted (term, kind) =
  match (wanted, kind) with
  | Natural, Natural | Integer, Integer -> term
  | Integer, Natural ->
      (* A numeral is an integer as it is, and a choice between naturals
         is a choice between their integers. *)
      (match term with
       | G.Literal _ -> use "integer"; term
       | G.If (c, yes, no) -> G.If (c, coerce wanted (yes, kind), coerce wanted (no, kind))
       | G.Case (scrutinee, arms) -> G.Case (scrutinee, List.map (fun (p, arm) -> (p, coerce wanted (arm, kind))) arms)
       | _ -> library "of_nat" [term])
  | Natural, Integer -> library "magnitude" [term]

(* Names. The rewrites introduce temporaries whose names contain a double
   underscore or a hash; they are renamed or removed, never shown. *)

let is_temporary sail =
  let n = String.length sail in
  let rec scan i = i + 1 < n && ((sail.[i] = '_' && sail.[i + 1] = '_') || scan (i + 1)) in
  String.contains sail '#' || scan 0

(* A [let] of Sail's own temporary [__X], as the system-register
   accessors name the fields they read ([__HCR_EL2_TGE]), rather than one
   the rewrites make ([w__0], [__tup_0]). *)
let named_temporary sail =
  let n = String.length sail in
  n > 2 && String.sub sail 0 2 = "__"
  && (let rest = String.sub sail 2 (n - 2) in
      not (is_temporary rest) && String.exists (fun c -> c >= 'A' && c <= 'Z') rest)

(* The names of the variables of the function being translated whose
   Graded names another of its variables has, differing from it only in
   case: [N] beside [n] is [n_field]. *)
let case_names : (string, string) Hashtbl.t = Hashtbl.create 16

let forget_variables () = Hashtbl.reset case_names

let variable_name sail =
  match Hashtbl.find_opt case_names sail with
  | Some name -> name
  | None ->
      if named_temporary sail then Naming.local (String.sub sail 2 (String.length sail - 2)) else Naming.local sail

(* The variables a function binds: its parameters and those of its body's
   patterns. *)
let bound_variables exp =
  let found = ref [] in
  let rec pattern (P_aux (aux, _)) =
    match aux with
    | P_id id -> found := string_of_id id :: !found
    | P_typ (_, p) | P_var (p, _) | P_not p -> pattern p
    | P_as (p, id) -> found := string_of_id id :: !found; pattern p
    | P_tuple ps | P_app (_, ps) | P_vector ps | P_list ps | P_vector_concat ps | P_string_append ps -> List.iter pattern ps
    | P_or (a, b) | P_cons (a, b) -> pattern a; pattern b
    | P_struct (_, fields, _) -> List.iter (fun (_, p) -> pattern p) fields
    | P_lit _ | P_wild | P_vector_subrange _ -> () in
  let rec go (E_aux (aux, _)) =
    match aux with
    | E_id _ | E_ref _ | E_lit _ | E_sizeof _ | E_constraint _ | E_undef | E_internal_value _ | E_config _ -> ()
    | E_typ (_, e) | E_field (e, _) | E_return e | E_exit e | E_throw e | E_internal_return e
    | E_internal_assume (_, e) -> go e
    | E_block es | E_tuple es | E_vector es | E_list es | E_app (_, es) -> List.iter go es
    | E_if (a, b, c) -> go a; go b; go c
    | E_loop (_, _, a, b) | E_cons (a, b) | E_vector_append (a, b) | E_assert (a, b) -> go a; go b
    | E_for (id, a, b, c, _, d) -> found := string_of_id id :: !found; go a; go b; go c; go d
    | E_struct (_, fs) -> List.iter (fun (FE_aux (FE_fexp (_, e), _)) -> go e) fs
    | E_struct_update (e, fs) -> go e; List.iter (fun (FE_aux (FE_fexp (_, e), _)) -> go e) fs
    | E_match (e, arms) | E_try (e, arms) ->
        go e;
        List.iter (fun (Pat_aux (a, _)) ->
          match a with Pat_exp (p, e) -> pattern p; go e | Pat_when (p, g, e) -> pattern p; go g; go e) arms
    | E_let (p, v, body) | E_internal_plet (p, v, body) -> pattern p; go v; go body
    | E_assign (LE_aux (LE_id id, _), e) -> found := string_of_id id :: !found; go e
    | E_assign (_, e) -> go e
    | E_var (LE_aux (LE_id id, _), v, body) | E_var (LE_aux (LE_typ (_, id), _), v, body) ->
        found := string_of_id id :: !found; go v; go body
    | E_var (_, v, body) -> go v; go body in
  go exp;
  !found

let plan_variables ~parameters body =
  Hashtbl.reset case_names;
  let variables = List.sort_uniq compare (parameters @ List.filter (fun v -> not (is_temporary v) || named_temporary v) (bound_variables body)) in
  let groups = Hashtbl.create 64 in
  List.iter (fun sail ->
    let graded = variable_name sail in
    Hashtbl.replace groups graded (sail :: Option.value ~default:[] (Hashtbl.find_opt groups graded))) variables;
  let fresh base =
    let rec choose name =
      if Hashtbl.mem groups name || Naming.global name then choose (name ^ "'")
      else (Hashtbl.add groups name []; name) in
    choose base in
  (* Visit a snapshot in spelling order: allocating one group's names must
     not depend on hash-table iteration or modify the table being visited. *)
  let collisions = Hashtbl.fold (fun graded sails found -> (graded, sails) :: found) groups []
    |> List.sort compare in
  List.iter (fun (graded, sails) ->
    match sails with
    | [_] | [] -> ()
    | _ ->
        (match List.filter (fun sail -> String.lowercase_ascii sail <> sail) sails with
         | [upper] when List.length sails = 2 ->
             Hashtbl.replace case_names upper (fresh (graded ^ "_field"))
         | _ ->
             let sails = List.sort (fun a b ->
                 match a = graded, b = graded with
                 | true, false -> -1 | false, true -> 1 | _ -> compare a b) sails in
             List.iter (fun sail -> Hashtbl.replace case_names sail (fresh (graded ^ "'")))
               (List.tl sails))) collisions

let rec bound_id (P_aux (aux, _)) =
  match aux with P_id id -> Some id | P_typ (_, inner) | P_var (inner, _) -> bound_id inner | _ -> None

(* The type variable of the value a pattern binds, as [let 'i = ...] binds
   ['i]. *)
let rec bound_kid (P_aux (aux, annot)) =
  match aux with
  | P_var (_, TP_aux (TP_var kid, _)) -> Some kid
  | P_typ (_, inner) | P_var (inner, _) -> bound_kid inner
  | P_id _ ->
      (match Type_check.destruct_atom_nexp (Type_check.env_of_annot annot) (Type_check.typ_of_annot annot) with
       | Some (Nexp_aux (Nexp_var kid, _)) -> Some kid
       | _ -> None)
  | _ -> None

(* A variable whose value is a width bounded at run time gives the size of
   that width. *)
let with_size ctx sail kid =
  (* A later binder may shadow a same-named width.  The context is
     lexical, so the new size must take precedence only in its body. A
     width that only the body names has a size too, for the calls that are
     split at its values ({!split_unwritable}). *)
  if not (Types.bounded_kid kid || not (Types.names_width kid)) then ctx
  else
    match List.assoc_opt sail ctx.locals with
    | Some { term; kind = Some kind } -> { ctx with sizes = (string_of_kid kid, fun () -> (term, kind)) :: ctx.sizes }
    | _ -> ctx
