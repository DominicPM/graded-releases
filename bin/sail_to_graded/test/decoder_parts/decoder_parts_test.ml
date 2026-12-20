module G = Graded
module Split = Decoder_parts

let variable name = G.Variable name
let name symbol = G.Name symbol
let apply function_name argument = G.Apply (name function_name, [argument])
let pure term = G.Apply (G.Library "pure", [term])

let attempt probe argument tail =
  G.Bind (variable "candidate", apply probe argument,
    G.Case (name "candidate",
      [G.Constructor_pattern ("Just", [variable "value"]), pure (name "value");
       G.Constructor_pattern ("Nothing", []), tail]))

let signature = {Split.constraints = ""; parameters = ["x", "word 32"]; result = "instruction"}

let original =
  attempt "first" (name "x")
    (attempt "second" (name "x")
       (attempt "third" (name "x") (apply "unmatched" (name "x"))))

let split term =
  Split.split ~minimum:1 ~reserved:(String.equal "decode_part_1") ~name:"decode" signature term

type value =
  | Number of int
  | Maybe of int option
  | Function of (value -> value)
  | Program of (int list -> int list * (value, string) result)

let rec eval env = function
  | G.Name symbol -> List.assoc symbol env
  | G.Library "sail constructor None" -> Maybe None
  | G.Apply (G.Library "sail constructor Some", [term]) ->
      (match eval env term with Number n -> Maybe (Some n) | _ -> assert false)
  | G.Apply (G.Library "pure", [term]) -> Program (fun state -> state, Ok (eval env term))
  | G.Apply (f, [argument]) ->
      (match eval env f with Function call -> call (eval env argument) | _ -> assert false)
  | G.Let (G.Variable binder, value, body) -> eval ((binder, eval env value) :: env) body
  | G.Bind (G.Variable binder, program, body) ->
      Program (fun state ->
        match run state (eval env program) with
        | next, Ok result -> run next (eval ((binder, result) :: env) body)
        | next, Error reason -> next, Error reason)
  | G.Case (subject,
      [G.Constructor_pattern ("Just", [G.Variable binder]), on_success;
       G.Constructor_pattern ("Nothing", []), on_failure]) ->
      (match eval env subject with
       | Maybe (Some value) -> eval ((binder, Number value) :: env) on_success
       | Maybe None -> eval env on_failure
       | _ -> assert false)
  | _ -> failwith "unsupported term in decoder test"
and run state = function
  | Program program -> program state
  | _ -> assert false

let outcome state = function
  | 0 -> Ok (Maybe None)
  | 1 -> Ok (Maybe (Some (List.length state)))
  | _ -> Error "failure"

let fixture first second third =
  let probe action answer = Function (fun _ -> Program (fun state ->
    let next = state @ [action] in
    next, outcome next answer))
  in
  ["x", Number 0; "first", probe 1 first; "second", probe 2 second; "third", probe 3 third;
   "unmatched", Function (fun _ -> Program (fun state -> state @ [4], Ok (Number 99)))]

let same_result plan first second third =
  let original_env = fixture first second third in
  let env = List.fold_left (fun env (part : Split.part) ->
    let chunk argument = eval (("x", argument) :: original_env) part.body in
    (part.name, Function chunk) :: env) original_env plan.Split.parts in
  let expected = run [] (eval original_env original) in
  let actual = run [] (eval env plan.dispatch) in
  assert (actual = expected)

let render name typ body =
  Printf.printf "%s  %s x =\n    %s\n"
    (G.declaration_head "def" name typ) name
    (String.concat "\n" (G.layout ~column:4 ~level:G.atomic body))

let () =
  Library.load Sys.argv.(1);
  let plan = Option.get (split original) in
  assert (List.length plan.parts = 3);
  assert (List.for_all (fun (part : Split.part) ->
    part.typ = "word 32 → machine (maybe instruction)") plan.parts);
  assert (List.map (fun (part : Split.part) -> part.references) plan.parts =
    [["first"]; ["second"]; ["third"]]);
  (* Exhaust all combinations of miss, success and machine failure. The
     successful value depends on the current state, so equality checks both
     effects and the state passed from earlier alternatives. *)
  List.iter (fun first ->
    List.iter (fun second ->
      List.iter (same_result plan first second) [0; 1; 2]) [0; 1; 2]) [0; 1; 2];
  let captured =
    G.Let (variable "local", name "x",
      attempt "first" (name "local")
        (attempt "second" (name "local") (apply "unmatched" (name "x")))) in
  assert (split captured = None);
  let after_capture =
    G.Let (variable "local", name "x",
      attempt "first" (name "local")
        (attempt "second" (name "local")
           (attempt "third" (name "x") (apply "unmatched" (name "x"))))) in
  let extended = Option.get (split after_capture) in
  assert (List.map (fun (part : Split.part) -> part.references) extended.parts =
    [["first"; "second"]; ["third"]]);
  assert (split (G.If (name "p", pure (name "x"), original)) = None);
  List.iter (fun (part : Split.part) ->
    render part.name part.typ part.body;
    print_newline ()) plan.parts;
  render "decode" "word 32 → machine instruction" plan.dispatch
