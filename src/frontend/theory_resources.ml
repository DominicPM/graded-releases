[@@@warning "+4"]

(** Explicit resource requests never establish a mathematical statement. *)
let maximum_steps = 100_000_000

type item =
  | Command of Theory_syntax.command
  | Text of Proof_text.t
  | Step of Proof_text.command
  | Script of Proof_script.t

(* Whether checking a command may search: every declaration does but an
   import, a heading, a change of scope or context, and the registration of
   a method or of OCaml code, which only record what they name. *)
let[@warning "-4"] searches (command : Theory_syntax.command) =
  match command.node with
  | Import _ | Heading _ | Scope _ | Context _ | Method _ | Macro _ | ML _ -> false
  | _ -> true

let saturating_add allowance work =
  if work >= maximum_steps - allowance then maximum_steps else allowance + work

let source_steps ~control (document : Theory_syntax.t) =
  let declarations = ref 0 and requested = ref 0 in
  let pending = ref (List.rev_map (fun command -> Command command) document.commands) in
  let push item = pending := item :: !pending in
  let texts bodies = List.iter (fun body -> push (Text body)) bodies in
  let steps bodies = List.iter (fun (body : Proof_text.step) -> push (Step body.node)) bodies in
  while !pending <> [] do
    Work_budget.step ();
    Search_control.poll control;
    match !pending with
    | [] -> assert false
    | item :: rest ->
        pending := rest;
        match item with
        | Command command ->
            if searches command then incr declarations;
            texts (Theory_syntax.proofs command);
            (* No other command holds a proof script beyond its own proofs. *)
            ((match command.node with
             | Theory_syntax.Instance instance -> List.iter (fun child -> push (Command child)) instance.definitions
             | Macro {script; _} -> push (Script script)
             | _ -> ()) [@warning "-4"])
        | Text text ->
            (match text.node with
             | Proof_text.Method script -> push (Script script)
             | Block body | Incomplete (body, _) -> steps body
             | Using (_, body) -> push (Text body))
        | Step step ->
            (* The remaining steps hold no nested proof. *)
            ((match step with
             | Proof_text.Have (_, _, body) | Show (_, body) | Obtain (_, _, _, body)
             | Consider (_, body) -> push (Text body)
             | Apply script -> push (Script script)
             | Scope body -> steps body
             | Chained command -> push (Step command)
             | _ -> ()) [@warning "-4"])
        | Script script ->
            (match script.node with
             | Proof_script.Call (name, arguments) ->
                 (match Proof_method.requested_work script.range name arguments with
                  | Some work -> requested := saturating_add !requested work
                  | None -> ())
             | Then (first, second) | Or_else (first, second) -> push (Script first); push (Script second)
             | Try body | Repeat body -> push (Script body))
  done;
  let default = Search_control.default.max_steps in
  let ordinary = if !declarations >= maximum_steps / default then maximum_steps else max 1 !declarations * default in
  saturating_add ordinary !requested
