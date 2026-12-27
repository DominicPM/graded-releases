(** The OCaml intermediate form is checked before it is serialised, so that a
    malformed form is reported as a fault in the definition that holds it. *)
open Graded_codegen
open Check
open Ocaml_ir

let definition ?(parameters = []) name body =
  Definitions [{name; parameters; signature = Variable "a"; body; recursive = false; documentation = None;
                destination = {Layout.file = "graded.ml"; modules = []; name; visibility = Layout.Public}}]
let unit declarations =
  {file = "graded.ml"; prefix = []; declarations = List.map (fun declaration -> Ocaml_scope.Declaration declaration) declarations}
let faults declarations = Ocaml_check.faults [unit declarations]
let some = Option_constructor true

let () =
  run "a well-formed form has no faults" (fun () ->
      check "scoped locals, applied constructors and branches"
        (faults [definition ~parameters:["x"] "f"
                   (Let_tuple (["y"], Construct (some, [Local "x"]),
                      Match (Local "y", [some, ["z"], Local "z"; Option_constructor false, [], Local "x"])));
                 definition "g" (Lambda ("a", External_call (["Stdlib"; "fst"], [Local "a"])))] = []));
  run "a local is read only where it is bound" (fun () ->
      check "an unbound local is named with its definition"
        (match faults [definition "f" (Apply (Global "g", Local "x"))] with
         | [fault] -> fault = "definition f: local x is read where it is not bound" | _ -> false);
      check "a let does not bind its own value's names"
        (List.length (faults [definition "f" (Let_tuple (["x"], Local "x", Local "x"))]) = 1);
      check "a lambda's binder is out of scope beside it"
        (List.length (faults [definition "f" (Apply (Lambda ("a", Local "a"), Local "a"))]) = 1));
  run "constructors have the arity of their form" (fun () ->
      check "Some applied to nothing" (List.length (faults [definition "f" (Construct (some, []))]) = 1);
      check "a cons of one operand" (List.length (faults [definition "f" (Construct (List_constructor true, [Global "x"]))]) = 1);
      check "a branch binding too many names"
        (List.length (faults [definition "f" (Match (Global "x", [Option_constructor false, ["a"], Global "y"]))]) = 1);
      check "a record with a field fewer than its labels"
        (List.length (faults [definition "f" (Construct (Record_constructor (["a"; "b"], Variable "t"), [Global "x"]))]) = 1);
      check "a named constructor applied to the wrong number of operands"
        (List.length (faults [Datatypes [{name = "t"; parameters = []; form = Variant; destination = {file = "graded.ml"; modules = []; name = "t"; visibility = Public};
                                          constructors = ["Pair", [Variable "a"; Variable "a"], None]; documentation = None}];
                              definition "f" (Construct (Named_constructor "Pair", [Global "x"]))]) = 1));
  run "calls and literals" (fun () ->
      check "a projection takes one operand"
        (List.length (faults [definition "f" (External_call (["Stdlib"; "snd"], [Global "x"; Global "y"]))]) = 1);
      check "a literal that is not a number"
        (List.length (faults [definition "f" (Integer_literal "1 + 1")]) = 1);
      check "a hexadecimal literal with separators is a number"
        (faults [definition "f" (Integer_literal "0xFFFF_FFFF")] = []));
  run "a datatype's form agrees with its constructors" (fun () ->
      let datatype form constructors =
        Datatypes [{name = "t"; parameters = []; form; constructors; documentation = None;
                    destination = {Layout.file = "graded.ml"; modules = []; name = "t"; visibility = Layout.Public}}] in
      check "a list alias needs a cons of two fields" (List.length (faults [datatype List_alias ["Nil", [], None]]) = 1);
      check "a tuple alias has exactly one constructor" (List.length (faults [datatype Tuple_alias []]) = 1);
      check "a record has a field for each label"
        (List.length (faults [datatype (Record_type ["a", None; "b", None]) ["R", [Variable "a"], None]]) = 1);
      check "a record with its fields is well formed"
        (faults [datatype (Record_type ["a", None]) ["R", [Variable "a"], None]] = []));
  finish ()
