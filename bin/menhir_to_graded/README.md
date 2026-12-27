# menhir_to_graded

`menhir_to_graded` reads Menhir’s `.cmly` file through MenhirSdk. It
generates Graded theories for the tokens, expanded context-free grammar and
LR automaton. Mapping tables supply the Graded names and imports.

The [OCaml example](../../src/libraries/ocaml/Language/OCaml/Source) uses
`parsing/parser.mly` from OCaml 5.5.1. Graded checks the automaton against
the grammar and parses source by evaluation.

## Toolchain

Install the pinned versions of Menhir and MenhirSdk in the active Graded
opam switch. Run the commands below from the repository root.

    opam install menhir.20260209 menhirSdk.20260209

[ocaml-parser.sh](ocaml-parser.sh) fetches the grammar, verifies its
digest and checks the Menhir version.

| Input | Pin |
| --- | --- |
| OCaml | tag `5.5.1`, commit `46e1c324fb9e9f21f52c9cc3399020f7ef8b9b91` |
| `parsing/parser.mly` | SHA-256 `a913c20b0acc0c9a5abb19794daf770ff755ef8586ce5c34e0b01ca97b9a1085` (4388 lines) |
| Menhir | `20260209` |

### Menhir's flags

Menhir runs with OCaml's `MENHIRBASICFLAGS` from `Makefile.menhir` at the
pinned commit:

    --lalr --explain --dump --require-aliases --strict -lg 1 -la 1
    --unused-token COMMENT --unused-token DOCSTRING --unused-token EOL
    --unused-token GREATERRBRACKET

The generator passes `--no-code-generation --cmly` in place of OCaml's
remaining flags (`--infer --ocamlc … --fixed-exception --table --strategy simplified`).
Those flags leave the automaton unchanged. The compiler options
`--table` and `--fixed-exception` determine how Menhir compiles the
automaton to OCaml. The `--infer` flag types the semantic actions, and
`--strategy simplified` controls the generated parser's error handling.

### The Menhir version

OCaml 5.5.1 uses Menhir 20250912 for its boot parser. The generator uses
20260209. Both runs use `--lalr`. The grammar’s precedence and associativity
declarations resolve shift/reduce conflicts, and `--strict` rejects
unresolved conflicts. The generator also rejects conflicting actions on
one terminal in a state.

A comparison on the pinned grammar found byte-for-byte identical
`.automaton` and `.conflicts` files, with 2,327 states and 1,370 conflicts
resolved by precedence. Reading each `.cmly` with its own MenhirSdk gave
the same productions, states, kernel items, transitions, 741 default
reductions and 42,602 reductions. To repeat the comparison with 20250912,
omit `--no-code-generation`. That version writes the files before stopping
at its type check.

This comparison concerns the tables. Graded’s checks cover soundness and
safety for the grammar, following Jourdan, Pottier and Leroy. They do not
establish completeness or equivalence to the OCaml parser’s semantic
actions and error handling. In particular, the grammar contains productions
for Menhir’s `error` terminal, which the lexer never emits.

## Building and testing

    make menhir-to-graded        # opam exec -- dune build --root bin/menhir_to_graded
    make menhir-to-graded-test   # opam exec -- dune test --root bin/menhir_to_graded

The tests in [test](test) run Menhir on the small grammar
[test/arith.mly](test/arith.mly), which has payload tokens, precedence,
parameterised and `%inline` nonterminals, an `error` production and two
entry points, and compare each generated theory with its `.expected` text.
Two further tests check that the generator rejects a missing token-table
entry and an erased type nested inside another type. Accept a reviewed
change of output with `dune promote` in this directory.

## Running

    make ocaml-parser-sources    # fetch and verify parser.mly
    make ocaml-parser-model      # run Menhir and the generator
    make ocaml-parser-check      # regenerate and compare with the library

`OCAML_PARSER_SCRATCH` (default `_build/ocaml-parser`) holds the fetched
`parser.mly`, Menhir's `parser.cmly` and the generated theories in `out/`.
The check compares `Tokens.grd`, `Grammar.grd`, `Decoding.grd` and the `Automaton`
directory with those in `src/libraries/ocaml/Language/OCaml/Source`. Run
`make menhir-to-graded-test` and `make ocaml-parser-check` locally after
changing the generator or its inputs.

The generator itself takes:

    bin/menhir_to_graded/_build/default/menhir_to_graded.exe --cmly FILE --token-table FILE --type-table FILE
      [--nonterminal-table FILE] --library FILE [--library FILE ...] --output-directory DIR
      --theory-prefix PATH --source PHRASE

and prints the numbers of terminals, nonterminals, productions and states,
and the number and total size of the theories it wrote.

## Tables

Every table is tab separated, with `#` comment lines.

- [library.tsv](library.tsv) maps each role of the generated text, such as
  the trie type or the `Shift` action, to its Graded name and owning
  theories; a template's `·` marks its arguments. A grammar adds its own
  roles in a further table: [ocaml/library.tsv](ocaml/library.tsv) gives
  the type of a token with its location and the classifier of such pairs.
  The imports of each theory are exactly the owners of the roles it uses.
- `tokens.tsv` gives each terminal, in `%token` order, its UpperCamelCase
  constructor and, for a token with a value or a curated meaning, a
  sentence of documentation; a keyword or symbol is documented from its
  alias. Menhir's `error` terminal has a row, and becomes a terminal but no
  token.
- `types.tsv` maps each OCaml type in a token's value to a Graded type and
  its owners, with `-` for a type that is erased; a row for `TOKEN/N` maps
  the Nth component of that token's value alone.
- `nonterminals.tsv` (optional) names a nonterminal whose derived name
  would collide, such as OCaml's `method_`, which would otherwise be
  `Method` like the terminal `METHOD`.

A nonterminal's name is derived from Menhir's: `separated_list(COMMA,expr)`
becomes `SeparatedListCommaExpr`, a terminal in it takes its constructor,
an anonymous rule `__anonymous_N` becomes `AnonymousN`, and a start symbol
`S'` becomes `SStart`. The generator reports every collision.

## Representation

The generated directory holds:

| Theory | Contents |
| --- | --- |
| `Tokens.grd` | `data token`, a constructor per `%token` with its value's types |
| `Grammar.grd` | `data terminal`, `kind : Tokens.token → terminal`, `terminal_code`, `data nonterminal`, `nonterminal_code`, and `productions` |
| `Decoding.grd` | `terminals_by_code` and `nonterminals_by_code`, tries that decode the codes |
| `Automaton/ActionRows/PartNN.grd` | distinct lookahead rows, grouped by first use and bounded by trie size |
| `Automaton/ActionRows/ActionRows.grd` | the umbrella of the lookahead-row parts |
| `Automaton/GotoRows.grd` | the distinct rows of gotos, `goto_row_N` |
| `Automaton/States/Part0j.grd` | the tables of the jth block of states |
| `Automaton/States/States.grd` | the umbrella of the blocks |
| `Automaton/Basic.grd` | `automaton`, and a `parser` per entry point |
| `Automaton/Certificate.grd` | the state sets and the safety `certificate` |
| `Automaton/Automaton.grd` | the directory's umbrella |

The tables are tries keyed by positive binary numbers (`num`) in heap
order. The root has key 1 and the children of k have keys 2k and 2k + 1.
The generator writes 1 as `One`. For larger keys, it opens the
`BinaryNumerals` bundle of `Data.Nat.Binary` with
`context includes BinaryNumerals where … end`. Arguments to `Shift`,
`Reduce` and `Default` already have type `num`, so decimal numerals suffice.
Where the type would be ambiguous, the generator writes the final binary
digit explicitly, for example `Bit1 2056` for 4113.

- A terminal's or nonterminal's code is its position in its datatype, from
  1; the start symbols come first among the nonterminals.
- A production's key is its Menhir number plus 1, and the start productions
  come first.
- A state's key is its Menhir number plus 2^b, for the least b ≥ 3 with
  2^b at least the number of states (4096 for OCaml's 2327 states), so that
  the subtries at the keys 8 to 15 each hold a block of 2^(b-3) states
  (OCaml's fill the keys 8 to 12). Each block is a theory of its own, and
  `Basic.grd` joins the blocks by the three levels of nodes above them,
  which hold nothing.

Each state has one of two kinds of action.

- `Default p` reduces production p.
- `Lookahead action_row_N` looks up `Shift s` or `Reduce p` by terminal
  code. Each row belongs to a part for the block where it first occurs.
  Dense blocks are split between rows at a budget of 3,500 trie nodes.
  State blocks import only the parts whose rows they use. The generator
  omits Menhir’s end-of-stream pseudo-terminal `#` for default reductions
  and rejects any other action on it.

The `gotos` table maps nonterminal codes to target states. The generator
numbers distinct rows from 1 in order of first use.

In the separate action table, 1,013 distinct lookahead rows serve OCaml’s
1,586 states without a default reduction.

The `incoming` table records the symbol that led to each non-initial state.
The `past_symbols` table lists the known symbols below it, nearest first.
For the safety check, `past_states` records a set of possible states for
each of these symbols and one more for the state below them. It refers to
numbered entries in `state_sets`, each a strictly ascending list of state
keys. The safety certificate combines these annotations with the start
symbol codes for the initial states.

The `automaton` combines `Grammar.terminal_code`, `Grammar.nonterminal_code`
and `Grammar.productions` with `actions`, `gotos`, `incoming` and
`past_symbols`. Each entry point has type
`parser (Tokens.token × location) terminal nonterminal`. It classifies a
located token by `kind ∘ fst` and starts in the initial state for its start
symbol, for example `ImplementationStart` for `implementation`.

A comment before each entry of a block, of `productions` and of the state
sets gives the state, production or set it belongs to. OCaml's
theories total 6.7 MB, of which the rows are 3.3 MB, the five blocks
2.7 MB and the state sets 0.3 MB.

## Structure

| Module | Role |
| --- | --- |
| `model` | the grammar and automaton read from the `.cmly` |
| `tsv`, `token_table`, `payload_types`, `naming`, `library` | the tables |
| `terminals`, `codes`, `annotations` | terminals, keys, and past symbols and states |
| `documentation`, `layout`, `numbers`, `trie_text`, `theory_text` | text of comments, lists, numerals, tries and theories |
| `tokens_theory`, `grammar_theory`, `automaton_theory` | the generated theories |
| `menhir_to_graded` | the command line |
