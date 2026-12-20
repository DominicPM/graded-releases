(** The command line of the Menhir-to-Graded generator.

    [menhir_to_graded --cmly FILE --token-table FILE --type-table FILE
    --output-directory DIR --theory-prefix PATH --source PHRASE] reads the
    .cmly file that Menhir wrote for a grammar, with the token table (see
    {!Token_table}) and the type table (see {!Payload_types}), and writes the
    theories of the grammar's tokens, its grammar and its automaton into
    [DIR]. [PHRASE] names the grammar in the theories' documentation, as
    [parsing/parser.mly of OCaml 5.5.1]. It prints the sizes of the grammar
    and the automaton. *)
