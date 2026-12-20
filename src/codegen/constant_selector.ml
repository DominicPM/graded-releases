[@@@warning "+4"]

open Graded
open Kernel
type t = {constant : term; exact : bool}
let constant selection = selection.constant
let matches selection constant =
  if selection.exact then term_equal selection.constant constant else
  (* Only two constants can be the same one. *)
  match[@warning "-4"] selection.constant, fst (Syntax.strip_applications constant) with
  | Constant (selected, _), Constant (actual, _) -> symbol_equal selected actual
  | _ -> false
let resolve ?control ~source_code ~instance_code ?source theory written =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let error code message = Error [Problem.make ?primary:source code message] in
  let selector = match String.index_opt written ':' with
    | None -> Some (written, None)
    | Some index ->
        let name = String.sub written 0 index |> String.trim
        and instance = String.sub written (index + 1) (String.length written - index - 1) |> String.trim in
        if name = "" || instance = "" then None else Some (name, Some instance) in
  match selector with
  | None -> error instance_code "typed constant selectors require a source constant name and a complete type after ':'"
  | Some (name, instance) ->
      let signature = Theory.signature theory in
      let nominal = try
          match Namespace.resolve (Theory.scope theory)
              ~exists:(fun name -> Option.is_some (constant_type_opt signature name)) (Ident.of_string name) with
          | None -> error source_code ("unknown or inaccessible constant selector " ^ name ^ Theory.hidden_note theory (Ident.of_string name))
          | Some name -> Ok (make_constant signature (Ident.to_string name, []))
        with Kernel.Refused message | Refusal.Refused message -> error source_code message in
      Result.bind nominal (fun constant -> match instance with
        | None -> Ok {constant; exact = false}
        | Some instance ->
            try
              let syntax = Theory.syntax theory and scope = Theory.scope theory in
              let requested = Parser.parse_type syntax ~scope instance in
              let actual = Parser.parse_term syntax ~scope ~expected:requested name in
              let head, arguments = Syntax.strip_applications actual in
              (* The name elaborates to its declaration, applied to the
                 dictionaries of the declaration's class constraints. *)
              let dictionaries = match[@warning "-4"] head, constant with
                | Constant (found, _), Constant (declared, _) when symbol_equal found declared ->
                    Class_registry.dictionaries syntax.classes declared.name
                | _ -> Refusal.refuse "the selected term is not an instance of this declaration" in
              if not (type_equal (type_of actual) requested && List.length arguments = List.length dictionaries
                      && free_variables actual = []) then
                Refusal.refuse "selected type is not an exact instance of this declaration";
              Ok {constant = actual; exact = true}
            with Kernel.Refused message | Refusal.Refused message -> error instance_code ("constant selector " ^ written ^ ": " ^ message))
