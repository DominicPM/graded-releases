(** The Graded names of the grammar's nonterminals.

    A nonterminal's constructor is its Menhir name in UpperCamelCase: each
    word between underscores is capitalised, and an instance of a
    parameterised nonterminal joins the names of its arguments, a terminal
    argument by its Graded constructor. With [SEMI ↦ Semicolon],
    [separated_nonempty_list(SEMI,expr)] becomes
    [SeparatedNonemptyListSemicolonExpr], and the anonymous rule
    [__anonymous_43] becomes [Anonymous43]. The start nonterminal [S'] that
    Menhir adds for the entry point [S] is [S] followed by [Start], as
    [ImplementationStart].

    The terminals and nonterminals share the generated grammar's namespace,
    so a nonterminal named like a terminal, as [method_] would be [Method]
    like the token [METHOD], needs a name of its own: the nonterminal table
    gives it, one row per nonterminal with its Menhir name and its Graded
    constructor, separated by a tab. *)

(** The rows of a nonterminal table, as [(Menhir name, constructor)]. A
    malformed row, a repeated nonterminal or constructor, or a constructor
    that is not UpperCamelCase fails with the file and line. *)
val load : string -> (string * string) list

(** [nonterminals model ~token ~table] is the constructor of every nonterminal
    of [model], by index, where [token] gives the constructor of a terminal by
    its name in the grammar and [table] is the nonterminal table. It fails with
    [Failure] naming every pair of nonterminals or terminals that receive one
    name, and every row of the table that names no nonterminal. *)
val nonterminals : Model.t -> token:(string -> string option) -> table:(string * string) list -> string array
