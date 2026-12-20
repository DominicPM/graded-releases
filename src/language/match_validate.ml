[@@@warning "+4"]

open Kernel
open Syntax
open Match_spec

let validate (syntax : Syntax_context.t) ?(fixed = []) (s : t) =
  let signature = syntax.signature in
  if s.clauses = [] then Refusal.refuse "match: expected at least one clause";
  if List.exists (fun c -> c.arguments = [] && c.guard <> None) s.clauses then
    Refusal.refuse "match: a guarded function needs an explicit argument";
  let f = make_variable (Ident.to_string s.name, s.signature) in
  if not (Signature.admits_term signature f) then Refusal.refuse "match: type belongs to another signature";
  ignore
    (List.fold_left
       (fun ty class_ ->
         let registered =
           match Class_registry.find syntax.classes class_ with
           | Some r -> r
           | None -> Refusal.refuse "match: unknown class context"
         in
         let domain, result = destruct_function_type ty in
         if not (Class_registry.is_dictionary registered domain) then
           Refusal.refuse "match: class context does not match its dictionary types";
         result)
       s.signature s.context);
  let linear vs =
    let seen = Hashtbl.create 16 in
    List.iter
      (fun (name, _) ->
        if Hashtbl.mem seen name then Refusal.refuse ("match: pattern binds " ^ name ^ " more than once");
        Hashtbl.add seen name ())
      vs
  in
  let within allowed term =
    List.iter
      (fun v ->
        if not (term_member v allowed) then Refusal.refuse ("match: unbound pattern variable " ^ fst (destruct_variable v)))
      (free_variables term)
  in
  let nodes = ref 0 in
  let admit t =
    if not (Signature.admits_term signature t) then Refusal.refuse "match: pattern belongs to another signature"
  in
  let rec check ?(ambient = []) ?(depth = 0) p =
    Work_budget.step ();
    incr nodes;
    if depth > 512 || !nodes > 100000 then
      raise (Search_control.Resource_limit "pattern validation exceeds its depth or node budget");
    let child p = check ~depth:(depth + 1) p in
    match p with
    | Variable v -> admit (make_variable v)
    | Literal literal ->
        admit literal;
        if free_variables literal <> [] then Refusal.refuse "match: a literal pattern is a closed term"
    | Constructor (c, ps) ->
        admit c;
        if (not (is_constant c)) || not (Syntax_context.is_constructor syntax (fst (destruct_constant c))) then
          Refusal.refuse "match: expected a declared constructor";
        let arity = Syntax_context.constructor_arity syntax (fst (destruct_constant c)) in
        if List.length ps <> arity then
          Refusal.refuse "match: constructor has the wrong number of fields";
        ignore
          (List.fold_left
             (fun ty p ->
               let a, b = destruct_function_type ty in
               if not (type_equal a (type_of p)) then Refusal.refuse "match: constructor field has another type";
               child p;
               b)
             (Kernel.type_of c) ps)
    | And (p, q) ->
        child p;
        child q;
        if not (type_equal (Match_spec.type_of p) (Match_spec.type_of q)) then
          Refusal.refuse "match: alias argument has another type"
    | Or (p, q) ->
        child p;
        child q;
        linear (variables p);
        linear (variables q);
        if not (type_equal (type_of p) (type_of q)) then Refusal.refuse "match: alternatives have different types";
        let vars p =
          List.filter (fun (n, _) -> not (String.starts_with ~prefix:"_·" n)) (variables p)
          |> List.sort (fun (a, _) (b, _) -> String.compare a b)
        in
        if not (List.equal (fun (a, t) (b, u) -> a = b && type_equal t u) (vars p) (vars q)) then
          Refusal.refuse "match: alternatives must bind the same names at the same types"
    | As (p, ((_, ty) as v)) ->
        child p;
        admit (make_variable v);
        if not (type_equal (type_of p) ty) then Refusal.refuse "match: as-binding has another type"
    | When (p, g) ->
        child p;
        admit g;
        let boolean =
          List.exists
            (fun d ->
              match Mixfix.case_constructors d with
              | Some (_, cs) when List.length cs = 2 ->
                  List.for_all (fun c -> List.mem (Ident.basename (Ident.of_string c)) [ "True"; "False" ]) cs
                  && List.for_all (fun c -> type_equal (constant_type signature c) (Kernel.type_of g)) cs
              | _ -> false)
            (Notation.mixfixes syntax.notation)
        in
        if not boolean then Refusal.refuse "match: when requires a Boolean test, not a proposition";
        within ((f :: fixed) @ ambient @ List.map make_variable (variables p)) g
  in
  (* A literal and a constructor in one column would compare a value by both
     its equality test and its shape, and neither tells what the other
     covers: a numeral is not a constructor. A literal that is a constructor
     term, as a string is, may meet constructors. A column is an argument,
     or a field of a constructor within one, reached by its path of
     constructors and field positions. *)
  let rec heads path = function
    | Literal literal -> [ path, `Literal literal ]
    | Constructor (c, ps) ->
        let name = fst (destruct_constant c) in
        (path, `Constructor) :: List.concat (List.mapi (fun index p -> heads (path @ [ name, index ]) p) ps)
    | As (p, _) | When (p, _) -> heads path p
    | And (p, q) | Or (p, q) -> heads path p @ heads path q
    | Variable _ -> [] in
  let mixed position =
    let found = List.concat_map (fun c -> match List.nth_opt c.arguments position with
        | Some p -> heads [] p | None -> []) s.clauses in
    (* Only a constant head can be a constructor. *)
    let[@warning "-4"] constructor_term literal = match strip_applications literal with
      | Constant (c, _), _ -> Syntax_context.is_constructor syntax c.name
      | _ -> false in
    let field = function
      | [] -> ""
      | path ->
          let name, index = Internal_error.nth path (List.length path - 1) in
          Printf.sprintf " at field %d of %s" (index + 1) (Ident.basename (Ident.of_string name)) in
    List.iter (function
        | path, `Literal literal when not (constructor_term literal) && List.mem (path, `Constructor) found ->
            Refusal.refuse (Printf.sprintf
                              "match: argument %d mixes literals with constructor patterns%s; a literal at %s is not a \
                               constructor: write its constructors, or use literals in every clause of this column"
                              (position + 1) (field path) (Literal_equality.show_type (Kernel.type_of literal)))
        | _ -> ()) found in
  let arity = List.length (Internal_error.head s.clauses).arguments in
  List.iter
    (fun c ->
      if List.length c.arguments <> arity then Refusal.refuse "match: clauses have different arities";
      List.iter (fun p -> check p) c.arguments;
      let vars = List.concat_map variables c.arguments in
      linear vars;
      Option.iter
        (fun g ->
          check ~ambient:(List.map make_variable vars)
            (When (Variable ("_·guard", Match_spec.type_of (Internal_error.head c.arguments)), g)))
        c.guard;
      within ((f :: fixed) @ List.map make_variable vars) c.body;
      if not (Signature.admits_term signature c.body) then Refusal.refuse "match: body belongs to another signature";
      let result =
        List.fold_left
          (fun ty p ->
            let a, b = destruct_function_type ty in
            if not (type_equal a (type_of p)) then Refusal.refuse "match: argument has another type";
            b)
          s.signature c.arguments
      in
      if not (type_equal result (Kernel.type_of c.body)) then Refusal.refuse "match: body has another type";
      List.iter
        (fun t ->
          List.iter
            (fun ty ->
              if not (type_member ty (type_variables s.signature @ List.concat_map term_type_variables fixed)) then
                Refusal.refuse "match: undeclared type variable")
            (term_type_variables t))
        ((c.body :: Option.to_list c.guard) @ List.concat_map terms c.arguments))
    s.clauses;
  for position = 0 to arity - 1 do mixed position done
