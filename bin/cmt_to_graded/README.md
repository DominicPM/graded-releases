# Export an annotated OCaml expression

Run these examples from the repository root in an OCaml 5.5.1 switch.
The exporter requires that exact compiler version. Compile the sample expression and the kernel utility module in a
temporary directory to keep the annotations out of the source tree.

```sh
work=$(mktemp -d)
cp bin/cmt_to_graded/test/reference.ml src/trusted/util.ml src/trusted/util.mli "$work/"
opam exec -- sh -c 'cd "$1" && ocamlc -bin-annot -c reference.ml util.mli util.ml' sh "$work"
opam exec -- dune exec bin/cmt_to_graded/cmt_to_graded.exe -- "$work/reference.cmt" "$work/reference.ml"
```

To select the kernel’s `merge_uniq` function, use the same annotations.

```sh
opam exec -- dune exec bin/cmt_to_graded/cmt_to_graded.exe -- --value merge_uniq "$work/util.cmt" "$work/util.ml"
```

This mode wraps the selected value in the structure’s function bindings
in declaration order. It accepts structures containing function definitions,
optional compiler warning directives and floating documentation.

Standard output contains a provenance comment and an expression for use at
type `term name`. The checked direct imports are `Arithmetic.Integer.Basic`,
`Arithmetic.Natural.Basic`, `Data.Bytes.Basic`, `Data.List.Basic`, `Data.String.Basic`,
and the theories `Flags`, `Literals`, `Names`,
`Notation`, and `Terms` under `Language.OCaml.Syntax`. A let binding uses the
start of the compiler’s pattern location. This records the filename bytes,
the line number after line directives and the zero-based byte column. The
exporter checks the supplied source bytes against the annotation's BLAKE128
digest and checks the pinned compiler version. Primitives are identified by the compiler's own description of
them in the annotation, so no digest of the installed Stdlib is involved. The result depends on the compiler, the
annotation and the translation from Typedtree.

The supported fragment includes local and recursive functions, labelled and
unlabelled parameters and applications, variable bindings, sequences,
conditionals, integer literals of all four kinds, byte characters and
strings, physical and structural equality, short-circuit Boolean operators,
and creating, reading and incrementing references. Matches support tuple,
list, variable, wildcard, alias and or-patterns. List and Boolean constructors are identified by their predefined
result type and representation. Local uses are identified by compiler identity
in the lexical environment. Shadowing and primitive resolution are checked
before printing the term. Each unsupported form exits with a diagnostic.

The focused test regenerates the reference expression and the `merge_uniq`
closure from the repository’s actual kernel source.

    opam exec -- dune runtest bin/cmt_to_graded

## Dependency ledger

    opam exec -- dune build bin/cmt_to_graded/kernel-dependencies.tsv

The generated TSV under `_build/default/bin/cmt_to_graded` covers the
implementation and interface annotations of the trusted units and their
generated Dune wrapper. The general command accepts annotation/source pairs.

    opam exec -- dune exec bin/cmt_to_graded/cmt_to_graded.exe -- --dependencies "$work/util.cmt" "$work/util.ml" "$work/util.cmti" "$work/util.mli"

Each use records its compilation unit, source digest, enclosing binding,
source position, use kind, scope, operation, resolved use, compiler primitive
and specification obligation key. Includes and opens are traversed. A call to
`Nodes.merge`, where `Nodes = Weak.Make (...)`, is recorded with the operation
`Stdlib.Weak.Make.merge` and the resolved use `Nodes.merge`. Functor
applications have a row of their own, and accesses through functor parameters
carry their parameter scope. A persistent unit is internal exactly when the
inputs include its annotation. Include the wrapper when analysing a wrapped
library. The sorted output is independent of input order.

The obligation keys group uses of external values, modules, functors and
compiler primitives. They index specifications still to be supplied or
matched with a theorem. The ledger inventories resolved references in the
Typedtree, including uses of first-class values. It does not establish their
contracts, infer runtime call frequency, expand the implementation of
dependencies, or follow arbitrary higher-order calls.
