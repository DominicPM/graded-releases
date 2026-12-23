(** The Rust intermediate form is checked before it is serialised: a form
    lowering may produce has no fault, and one breaking an invariant is
    reported under that invariant's rule. *)
open Graded
open Graded_codegen
open Check
open Rust_ir

let destination ?(modules = []) name = {Layout.file = "lib.rs"; modules; name; visibility = Layout.Public}
let nat = Syntax.nat_type
let local ?(boxed = false) id name = {id; name; ty = nat; boxed}
let x = local 1 "x" and y = local 2 "y" and z = local 3 "z" and f = local 4 "f"

let truth = Named ("::core::primitive::bool", [])
let deque = Named ("::std::collections::VecDeque", [Parameter "T"])
let vector = Named ("::std::vec::Vec", [Parameter "T"])
let option = Named ("::core::option::Option", [Parameter "T"])
let word = Named ("::core::primitive::u8", [])
let named name = Named (name, [])

let datatype ?modules ?(parameters = []) ?(copy = false) ?(tuple = false) ?alias ?fields ?phantom name constructors =
  {name; parameters; copy; debug = false; ordered = false; equated = false; tuple; alias;
   record_fields = Option.map (List.map (fun name -> {Functional_native.name; visibility = Layout.Public; projection = None})) fields;
   selectors = []; lazy_layer = None; field_documentation = List.map (fun _ -> None) (Option.value ~default:[] fields);
   constructors = List.map (fun (name, fields) -> name, fields, None) constructors;
   destination = destination ?modules name; phantom; linked = false; documentation = None}

let definition ?modules ?(name = "f") ?(constant = false) ?(callables = []) ?(result = Parameter "T") parameters body =
  {destination = destination ?modules name; constant; parameters; generics = ["a", "T"]; clone_variables = Names.empty;
   static_variables = Names.empty; result; callables; conversions = []; body; documentation = None}

let callback ?(repeated = true) arguments =
  {name = "F"; arguments; result = Parameter "T"; repeated; cloned = false; escaping = false}

let constructor ?fields ?(tuple = false) ?option ?list ?phantom path = {path; fields; tuple; option; list; phantom}
let some = constructor ~option:true "Some" and none = constructor ~option:false "None"

(* An enumeration, a record of a deque and a recursive tree. *)
let colour = datatype ~copy:true "Colour" ["Red", []; "Green", []]
let queue = datatype ~parameters:["T"] ~fields:["items"; "flag"] "Queue" ["Queue", [deque; truth]]
let tree = datatype "Tree" ["Leaf", []; "Node", [Boxed (named "Tree"); word]]
let datatypes = [colour; queue; tree]
let red = constructor "Colour::Red" and green = constructor "Colour::Green"
let record = constructor ~fields:["items"; "flag"] "Queue"
let leaf = constructor "Tree::Leaf" and node = constructor "Tree::Node"

let closure ?(repeatable = true) ?(initializers = []) parameters captures body =
  Closure {parameters; captures; repeatable; escaping = false; result = None; initializers; body}

let rules ?(datatypes = datatypes) definitions =
  List.map (fun (fault : Rust_check.fault) -> fault.rule)
    (Rust_check.faults ~control:(Search_control.resolve None) datatypes definitions)

let accepts what ?datatypes definitions = check what (rules ?datatypes definitions = [])
let rejects what rule ?datatypes definitions = check what (rules ?datatypes definitions = [rule])

let () =
  run "well-formed programs have no faults" (fun () ->
      accepts "a match on every constructor, by a path from another module"
        [definition ~modules:["m"; "n"] [x, Named ("crate::Colour", [])] ~result:truth
           (Match (Local x, [constructor "crate::Colour::Red", [], Boolean true; constructor "crate::Colour::Green", [], Boolean false]))];
      accepts "a value copied before its last use, and moved once on each path"
        [definition [x, deque; y, truth] ~result:(Tuple [deque; deque])
           (Conditional (Local y, Construct (constructor ~tuple:true "", [Clone (Local x); Local x]),
                         Construct (constructor ~tuple:true "", [Local x; List_empty])))];
      accepts "a closure reading its own clone of a value used after it"
        [definition [x, deque] ~result:deque
           (Let (f, closure ~initializers:[x, Clone (Local x)] [y, truth] [x] (Clone (Local x)),
                 Let (z, Invoke (f, [Boolean true]), Local x)))];
      accepts "a recursive value linked where it is built and matched"
        [definition [x, named "Tree"] ~result:(named "Tree")
           (Match (Local x, [leaf, [], Construct (leaf, []);
                             node, [local ~boxed:true 5 "child"; y], Construct (node, [Box (Local (local ~boxed:true 5 "child")); Local y])]))];
      accepts "a definition called before its declaration, in a module of its own"
        [definition ~modules:["m"] ~name:"g" [x, deque] ~result:deque (Call ("super::f", [Local x]));
         definition [x, deque] ~result:deque (Local x)];
      accepts "a record built and read by its declared fields"
        [definition [x, deque] ~result:truth (Project (Construct (record, [Local x; Boolean true]), "flag", y))];
      accepts "external paths, and one through an external type"
        [definition [x, word] (Call ("::external::item", [Call ("u64::from", [Local x])]))];
      accepts "an update whose entry reads the array it has taken"
        [definition [x, vector; y, word; z, Parameter "T"] ~result:vector
           (Vector (Vector_set ("::external::index", local 5 "updated", local 6 "index", local 7 "slot"),
                    [Local x; Borrow (Local y); Local z]))]);
  run "a local is read where it is bound" (fun () ->
      rejects "an unbound local" Rust_check.Scope [definition [] (Local x)];
      rejects "a binding does not scope over its own value" Rust_check.Scope [definition [] (Let (x, Local x, Integer_literal "0"))];
      rejects "a name another local has taken" Rust_check.Scope
        [definition [x, word] (Let (local 9 "x", Integer_literal "0", Local x))];
      rejects "a closure's uncaptured local" Rust_check.Scope
        [definition [x, word] ~result:(Callable ([], word)) (Shared_callable (closure [] [] (Local x)))];
      rejects "an undeclared type parameter" Rust_check.Scope [definition [x, Parameter "U"] (Integer_literal "0")]);
  run "a generated path names a generated item" (fun () ->
      rejects "a missing function" Rust_check.Reference [definition [] (Call ("missing", []))];
      rejects "a missing constructor" Rust_check.Reference [definition [] (Construct (constructor "Colour::Blue", []))];
      rejects "a constant called" Rust_check.Reference
        [definition [] (Call ("K", [])); definition ~name:"K" ~constant:true [] ~result:truth (Boolean true)]);
  run "everything takes its number of operands" (fun () ->
      rejects "a call" Rust_check.Arity [definition [x, word] (Call ("f", []))];
      rejects "a callback" Rust_check.Arity
        [definition ~callables:[callback [word; word]] [f, Parameter "F"; x, word] (Invoke (f, [Local x]))];
      rejects "a constructor" Rust_check.Arity [definition [] ~result:option (Construct (some, []))];
      rejects "a pattern" Rust_check.Arity
        [definition [x, option] ~result:word (Match (Local x, [none, [], Integer_literal "0"; some, [y; z], Integer_literal "1"]))];
      rejects "a native operation" Rust_check.Arity
        [definition [x, vector] ~result:vector (Vector (Vector_push y, [Local x]))];
      rejects "a generic type" Rust_check.Arity [definition [x, named "Queue"] (Integer_literal "0")]);
  run "a value is used as what it is" (fun () ->
      rejects "a deque as a condition" Rust_check.Shape
        [definition [x, deque] (Conditional (Local x, Integer_literal "0", Integer_literal "1"))];
      rejects "branches of different types" Rust_check.Shape
        [definition [x, truth] (Conditional (Local x, List_empty, Boolean true))];
      rejects "an argument of another type" Rust_check.Shape [definition [x, truth] (Call ("f", [List_empty]))];
      rejects "a result of another type" Rust_check.Shape [definition [] ~result:truth List_empty];
      rejects "a field the record lacks" Rust_check.Shape
        [definition [x, Named ("Queue", [Parameter "T"])] (Project (Local x, "length", y))];
      rejects "a record built with other field names" Rust_check.Shape
        [definition [x, deque] ~result:(Named ("Queue", [Parameter "T"]))
           (Construct (constructor ~fields:["flag"; "items"] "Queue", [Local x; Boolean true]))];
      rejects "a recursive field bound without its link" Rust_check.Shape
        [definition [x, named "Tree"] ~result:word (Match (Local x, [leaf, [], Integer_literal "0"; node, [y; z], Local z]))];
      rejects "a recursive field built without its link" Rust_check.Shape
        [definition [x, word] ~result:(named "Tree") (Construct (node, [Construct (leaf, []); Local x]))]);
  run "a match covers each constructor once" (fun () ->
      rejects "a constructor omitted" Rust_check.Coverage
        [definition [x, named "Colour"] ~result:truth (Match (Local x, [red, [], Boolean true]))];
      rejects "an option's absence omitted" Rust_check.Coverage
        [definition [x, option] (Match (Local x, [some, [y], Local y]))];
      rejects "a constructor repeated" Rust_check.Coverage
        [definition [x, named "Colour"] ~result:truth
           (Match (Local x, [red, [], Boolean true; green, [], Boolean false; red, [], Boolean false]))]);
  run "a value that is not Copy is moved once" (fun () ->
      rejects "a deque used after its move" Rust_check.Move
        [definition [x, deque] ~result:(Tuple [deque; deque]) (Construct (constructor ~tuple:true "", [Local x; Local x]))];
      rejects "a borrow after a move on one path" Rust_check.Move
        [definition [x, deque; y, truth] ~result:truth
           (Let (z, Conditional (Local y, Local x, List_empty), Call ("::external::empty", [Borrow (Local x)])))];
      rejects "a value moved into a closure and used after it" Rust_check.Move
        [definition [x, deque] ~result:deque (Let (f, closure ~repeatable:false [] [x] (Local x), Local x))];
      rejects "a value moved out of a closure called again" Rust_check.Move
        [definition [x, deque] ~result:(Callable ([], deque)) (Shared_callable (closure [] [x] (Local x)))];
      rejects "a callback called once, called twice" Rust_check.Move
        [definition ~callables:[callback ~repeated:false [word]] [f, Parameter "F"; x, word]
           ~result:(Tuple [Parameter "T"; Parameter "T"])
           (Construct (constructor ~tuple:true "", [Invoke (f, [Local x]); Invoke (f, [Local x])]))]);
  run "names are declared once" (fun () ->
      rejects "two functions" Rust_check.Duplicate [definition [] (Integer_literal "0"); definition [] (Integer_literal "1")];
      rejects "a struct and a function of its constructor's name" Rust_check.Duplicate
        ~datatypes:[datatype ~tuple:true "Unit" ["Unit", []]] [definition ~name:"Unit" [] (Integer_literal "0")];
      accepts "one name in two modules"
        [definition [] (Integer_literal "0"); definition ~modules:["m"] [] (Integer_literal "0")];
      rejects "two parameters" Rust_check.Duplicate [definition [x, word; local 9 "x", word] (Integer_literal "0")];
      rejects "two constructors" Rust_check.Duplicate ~datatypes:[datatype "Two" ["A", []; "A", []]] []);
  run "a datatype's layout fits its constructors" (fun () ->
      let rejects what datatype = rejects what Rust_check.Declaration ~datatypes:[datatype] [] in
      rejects "a deque alias without a cons" (datatype ~alias:Deque_alias "List" ["Nil", []]);
      rejects "a record with a field fewer than its names" (datatype ~fields:["a"; "b"] "Pair" ["Pair", [word]]);
      rejects "Copy derived over a deque" (datatype ~copy:true "Held" ["Held", [Named ("::std::collections::VecDeque", [word])]]);
      rejects "a type parameter no field uses" (datatype ~parameters:["T"] "Tagged" ["Tagged", [word]]);
      accepts "a type parameter its marker field uses"
        ~datatypes:[datatype ~parameters:["T"] ~tuple:true ~phantom:("", ["T"]) "Tagged" ["Tagged", [word]]] []);
  run "a numeral is written in digits" (fun () ->
      rejects "an expression in place of a numeral" Rust_check.Literal [definition [] (Integer_literal "1 + 1")]);
  finish ()
