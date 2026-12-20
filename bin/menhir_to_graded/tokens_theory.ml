(* The theory of the grammar's tokens. *)

let theory (terminals : Terminals.t) ~arguments ~owners provenance =
  let tokens = List.filter (fun (t : Terminals.terminal) -> t.token) terminals in
  let constructors =
    List.mapi
      (fun i (t : Terminals.terminal) ->
        let argument a = if String.contains a ' ' then "(" ^ a ^ ")" else a in
        let arguments = Option.value ~default:[] (List.assoc_opt t.row.token arguments) in
        Documentation.doc ~indent:"  " (Terminals.summary t)
        ^ Printf.sprintf "  %s %s\n" (if i = 0 then "=" else "|") (String.concat " " (t.row.constructor :: List.map argument arguments)))
      tokens
  in
  let datatype =
    Documentation.doc ~indent:"" "A token, as the lexer gives it to the parser, with the value it carries."
    ^ "data token\n" ^ String.concat "" constructors
  in
  Theory_text.theory provenance ~name:"Tokens"
    ~documentation:
      [
        Printf.sprintf "The tokens that %s declares." provenance.source;
        "Each token is a constructor of `token`, applied to the components of the value the token carries, such as \
         the spelling of an identifier or the contents of a string literal. The automaton chooses its actions by \
         the constructor alone; the values are read only by the actions that build the parsed program.";
      ]
    ~imports:(List.map (fun owner -> Theory_text.Open owner) owners)
    [ datatype ]
