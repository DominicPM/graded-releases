[@@@warning "+4"]

open Kernel
open Syntax

type t = {
  dictionaries : term list;
  laws : thm list;
  tests : Simp.simpset;
  successor_head : string;
}

exception Refused of string

let refuse message = raise (Refused message)
let require condition message = if not condition then refuse message

let role roles name = match List.assoc_opt name roles with
  | Some term -> term
  | None -> refuse ("missing term role " ^ name)

let head value = fst (strip_applications value)
let same_head left right = match head left, head right with
  | Constant (a, _), Constant (b, _) -> symbol_equal a b
  | (Variable _ | Constant _ | Application _ | Abstraction _), (Variable _ | Constant _ | Application _ | Abstraction _) -> false

(* The closed dictionary of each bound operation: the four required
   operations of the naturals and those optional ones the roles bind. *)
let natural_dictionaries ~control ~signature roles =
  let dictionaries = List.map (fun (role_name, operation_name) ->
      Search_control.step control;
      let value = Matching.eta_norm (role roles role_name) in
      let operation, arguments = strip_applications value in
      require (match operation with Constant (symbol, _) ->
          symbol_equal symbol (constant_symbol signature (Algebra_laws.operations ^ operation_name))
        | Variable _ | Application _ | Abstraction _ -> false) ("wrong prelude operation in " ^ role_name);
      match arguments with [dictionary] -> dictionary
      | _ -> refuse (role_name ^ " must bind its one closed dictionary"))
      ["natural_zero", "zero_value"; "natural_one", "one_value";
       "natural_add", "add"; "natural_multiply", "multiply"] in
  let dictionaries = List.fold_left (fun dictionaries (name, operation_name) ->
      match List.assoc_opt name roles with
      | None -> dictionaries
      | Some value ->
          Search_control.step control;
          let operation, arguments = strip_applications (Matching.eta_norm value) in
          require (match operation with Constant (symbol, _) ->
              symbol_equal symbol (constant_symbol signature operation_name)
            | Variable _ | Application _ | Abstraction _ -> false) (name ^ " has another prelude operation head");
          match arguments with [dictionary] -> dictionary :: dictionaries
          | _ -> refuse (name ^ " must carry one explicit closed dictionary")) dictionaries
      ["natural_quotient", Algebra_laws.operations ^ "quotient";
       "natural_remainder", Algebra_laws.operations ^ "remainder";
       "natural_le", Algebra_laws.order ^ "le";
       "natural_less", Algebra_laws.order ^ "less"] in
  List.iter (fun dictionary -> require (free_variables dictionary = []) "internal natural dictionaries must be closed")
    dictionaries;
  dictionaries

let create ~control ~signature ~roles ~facts =
  let dictionaries = natural_dictionaries ~control ~signature roles in
  let natural = List.filter_map (fun (name, theorem) ->
      if String.starts_with ~prefix:"natural_" name then Some theorem else None) facts in
  (* A portable packet may conjoin several closed laws in one theorem.
     Arithmetic relevance is per clause: treating the conjunction as one
     law would require every unrelated operation before using any clause. *)
  let laws = List.concat_map Logic.conjuncts natural in
  let successor = head (make_successor zero_term)
  and natural_add = Matching.eta_norm (role roles "natural_add") in
  let successor_expansions = List.filter (fun theorem ->
      let body = conclusion (Logic.specialise_all theorem) in
      match as_equation body with
      | Some (left, right) -> same_head left successor && same_head right natural_add
      | None -> false) laws in
  require (successor_expansions <> []) "the natural scalar packet lacks its checked successor law";
  (* Evidence for arithmetic identities is not a terminating rewrite system:
     [1 = Suc Zero], [Suc n = n + 1] and [0 + n = n] form a cycle. Only
     reflected scalar tests belong to the evaluator's auxiliary simpset. *)
  let tests = List.filter (fun theorem ->
      let body = snd (strip_implications (snd (strip_forall (conclusion theorem)))) in
      match as_equation body with
      | Some (left, right) when free_variables right = []
                         && not (type_equal (type_of left) nat_type || type_equal (type_of left) prop_type) ->
          (match List.rev (snd (strip_applications left)) with
           | second :: first :: _ -> type_equal (type_of first) nat_type && type_equal (type_of second) nat_type
           | _ -> false)
      | Some _ | None -> false) laws in
  {dictionaries; laws; tests = Simp.addsimps Simp.basic_ss tests; successor_head = head_name successor}

let successor_head evidence = evidence.successor_head

let environment ~work environment evidence =
  let algebra = environment.Computation.algebra in
  let resolve ~scope ty =
    match List.find_opt (fun dictionary -> type_equal (type_of dictionary) ty) evidence.dictionaries with
    | Some dictionary -> Some dictionary
    | None ->
        (* Only the supplied closed capabilities enter this temporary scope.
           The ordinary class resolver provides checked inheritance;
           replacing its fresh scope variables restores closed expressions. *)
        let used = ref (List.map fst scope) in
        let bindings = List.mapi (fun index dictionary ->
            let rec fresh suffix =
              let name = "natural_capability_" ^ string_of_int index ^ suffix in
              if List.mem name !used then fresh (suffix ^ "'") else name in
            let name = fresh "" in
            used := name :: !used;
            make_variable (name, type_of dictionary), dictionary) evidence.dictionaries in
        let scope = List.map (fun (variable, _) -> destruct_variable variable) bindings @ scope in
        Option.map (fun value -> substitute (List.map (fun (variable, dictionary) -> dictionary, to_variable variable)
                                               bindings) value)
          (algebra.resolve ~scope ty) in
  (* Evaluation binds this immutable simpset to its final protected worker.
     Binding it here would capture a control that the callback guard replaces. *)
  let tests = Simp.configure evidence.tests {Search_control.default with max_steps = work} in
  let simplifier = Simp.delsimps environment.simplifier
      (Simp.rules_for environment.simplifier evidence.successor_head) in
  (* The supplied scalar evidence is the whole of it: widening to the
     ancestry would bring back the caller's laws and simpset, with its own
     resolver and control, for every numeral operation. *)
  {environment with simplifier;
                    algebra = {algebra with resolve; laws = evidence.laws; simplifier = tests;
                                            established = Algebra_laws.cache (); ancestry = None; hidden = (fun () -> [])}}
