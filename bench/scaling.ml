(** Reproducible scaling workloads; timings are observations, not test gates. *)
open Graded
open Kernel
open Syntax

let bootstrap = Bootstrap.create ()

let environment = Environment.create bootstrap.state

module Package = (val bootstrap.datatype)

let measure label f =
  Gc.full_major ();
  let before = Gc.allocated_bytes () and start = Sys.time () in
  f ();
  Printf.printf "%s: %.6fs CPU, %.0f allocated bytes\n%!" label
    (Sys.time () -. start) (Gc.allocated_bytes () -. before)

let () =
  let n = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 2000 in
  if n <= 0 then invalid_arg "positive workload size required";
  measure "signature growth" (fun () ->
      for i = 0 to n - 1 do ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("bench_" ^ string_of_int i, prop_type), truth_term)))) done);
  measure "lookup of oldest/newest symbols" (fun () ->
      for _ = 1 to n do
        ignore ((constant_type (Environment.signature environment)) "bench_0");
        ignore ((constant_type (Environment.signature environment)) ("bench_" ^ string_of_int (n - 1)))
      done);
  measure "parsing in a large signature" (fun () ->
      for _ = 1 to n do ignore ((Parser.parse_prop (Environment.syntax environment)) "bench_0 ==> bench_0") done);
  let syntax = Environment.syntax environment in
  let notation = List.fold_left (fun notation index ->
      let namespace = "Bench.Syntax" ^ string_of_int index in
      Notation.add_mixfix notation (Mixfix.make ~name:(Ident.of_string (namespace ^ ".literal"))
          ~precedence:1001 ~pattern:[Literal ["literal" ^ string_of_int index]]
          ~expansion:(Mixfix.term_expansion (Constant "T")) ())) syntax.notation (List.init 64 Fun.id) in
  let syntax = {syntax with notation} in
  let scope = Namespace.open_namespace (Ident.of_string "Bench.Syntax0") Namespace.empty in
  measure "repeated parsing with scoped imported notation" (fun () ->
      for _ = 1 to n do ignore (Parser.parse_prop syntax ~scope "literal0 ==> literal0") done);
  let f = make_variable ("f", make_function_type (prop_type, prop_type)) in
  let tm = List.fold_left (fun t _ -> make_application (f, t)) truth_term (List.init n Fun.id) in
  measure "deep term free variables and support" (fun () ->
      ignore (free_variables tm); ignore (term_support tm));
  (* A chain of definitions, each using the last, so that the certificate of
     the newest names every declaration before it. *)
  let chained = List.fold_left (fun previous index ->
      let name = "bench_chain_" ^ string_of_int index in
      ignore (Environment.declare environment (fun signature ->
          new_basic_definition signature (make_equation (make_variable (name, prop_type), make_conjunction (previous, previous)))));
      make_constant (Environment.signature environment) (name, [])) truth_term (List.init n Fun.id) in
  measure "inferences about the newest of a chain of definitions" (fun () ->
      for _ = 1 to n do ignore (Conversion.sym (Conversion.reflexive chained)) done);
  let suc = make_constant (Environment.signature environment) ("Suc", []) in
  let numeral = List.fold_left (fun t _ -> make_application (suc, t)) zero_term (List.init (10 * n) Fun.id) in
  measure "a deep uniform chain: reflexivity, free variables and support" (fun () ->
      ignore (Conversion.reflexive numeral); ignore (free_variables numeral); ignore (term_support numeral));
  measure "datatype with six fields" (fun () ->
      ignore ((Package.define_types environment) ((Parser.parse_datatype (Environment.syntax environment)) "data bench_record = Bench_record nat nat nat nat nat nat")))
