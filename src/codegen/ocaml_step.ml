[@@@warning "+4"]

let module_name = "Work_hook"
let contract = "scope-counter"

(* The configured hook [M.step] keeps its scope's counter where [M]
   documents it, so the support module counts the steps of a scope that is
   the calling domain's, short of a full batch, without a call; every other
   step is the hook's own, which counts it as the inline count would. The
   module names [M] by a local alias, so that its text is the same whatever
   the hook's path, and is laid out as ocamlformat's default profile lays it
   out; only the documentation and the hook's own name are filled or broken
   within the margin. *)
let implementation ~hook =
  let separator = match String.rindex_opt hook '.' with
    | Some index -> index
    | None -> invalid_arg "Ocaml_step.implementation: the hook has no module" in
  let owner = String.sub hook 0 separator
  and name = String.sub hook (separator + 1) (String.length hook - separator - 1) in
  let open Pretty in
  let words sentence = List.map text (String.split_on_char ' ' sentence) in
  let documentation =
    text "(** " ^^ nest 4 (fill (words "The work hook, counting a step inline while the current scope is this domain's \
                                      and its batch is not full; any other step is" @ [text ("[" ^ hook ^ "]'s,")]
                                @ words "which counts it just as the inline count would, by the scope-counter \
                                         contract of its module."))
    ^^ group (space ^^ text "*)") in
  (* A path too long for its line breaks before its last component. *)
  let path = group (text "Control" ^^ cut ^^ text ("." ^ name)) in
  let call = group (text "else" ^^ nest 2 (space ^^ group (path ^^ nest 2 (space ^^ text "()")))) in
  render ~width:80 documentation ^ "\nmodule " ^ module_name ^ " = struct\n  module Control = " ^ owner ^ {|

  let[@inline] step () =
    let entry = !Control.current in
    let counter = entry.Control.counter in
    let pending = counter.Control.pending + 1 in
    if entry.Control.owner == Control.domain_state () && pending < Control.batch
    then counter.Control.pending <- pending
|} ^ String.concat "\n" (List.map (fun line -> "    " ^ line) (String.split_on_char '\n' (render ~width:76 call)))
  ^ "\nend"

let assumption hook =
  "The work hook's module keeps the scope-counter contract that Solver_control documents: " ^
  module_name ^ ".step counts a step in the counter of the current entry when the entry is the calling domain's " ^
  "and its batch is not full, and otherwise calls " ^ hook ^ ", so that every step is counted exactly once, as " ^
  hook ^ " counts it"
