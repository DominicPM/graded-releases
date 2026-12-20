# Solver target scripts

These SMT-LIB 2.6 scripts exercise specific solver capabilities. Each
declares its expected answer with `(set-info :status ...)` and names its
target in `:source`, for example `EUF-1`. Most scripts are unsatisfiable.
Satisfiable variants test model finding. Their filenames end in `-sat` or
the table marks them as `sat`.

Use `--reference z3` to compare results with Z3. A timeout leaves the
comparison unresolved. In `str2-first-separator.smt2`, the first separator
must be at `str.len x`. The character `"@"` does not occur in `x` and follows
it immediately in the concatenation. The script denies this and is
unsatisfiable.

Where the `smt` tactic already proves a version of a target, the table names
the checked theory that holds it.

| Family | Logic | Scripts | Statement | Checked version |
| --- | --- | --- | --- | --- |
| EUF-1 | `QF_UF` | `euf1-diamonds-{10,14,20,40}` | A chain of n equality diamonds joins its ends | [`Logic.SMT.EGraph.Examples.Congruence`](../../../src/mathematics/Logic/SMT/EGraph/Examples/Congruence.grd) (five diamonds) |
| EUF-2 | `QF_UF` | `euf2-equation-argument`, `…-denied`, sat `…-sat` | An equation as the argument of a function takes its truth value | — |
| LRA-1b | `QF_LRA` | `lra1b-two-machines-deadline-6`, sat `…-deadline-7` | Jobs of durations 2–5 on two machines by a deadline | [`Logic.SMT.Linear.Examples.Scheduling`](../../../src/mathematics/Logic/SMT/Linear/Examples/Scheduling.grd) (one machine) |
| CMB-2 | `QF_UFLIA` | `cmb2-nelson-oppen`, `…-sat` | Nelson and Oppen's combination example | — |
| LIA-1 | `QF_LIA` | `lia1-gcd-test`, `…-large`, `…-sat` | The GCD test for linear Diophantine equations | [`Logic.SMT.Integer.Examples.Diophantine`](../../../src/mathematics/Logic/SMT/Integer/Examples/Diophantine.grd) |
| LIA-2 | `QF_LIA` | `lia2-frobenius-43`, `…-44-sat`, `…-seven-eleven`, `…-sat` | Frobenius numbers of 6, 9, 20 and of 7, 11 | [`Numbers.CoinProblem`](../../../src/mathematics/Numbers/CoinProblem.grd) |
| LIA-3 | `QF_LIA` | `lia3-pugh-parallelogram`, `…-sat`, `lia3-strip` | Polygons with rational but no lattice points | [`Logic.SMT.Integer.Examples.Diophantine`](../../../src/mathematics/Logic/SMT/Integer/Examples/Diophantine.grd) |
| LIA-4 | `QF_LIA` | `lia4-binary-search-midpoint`, `lia4-chinese-remainder`, each with `…-sat` | Loop bounds and a system of remainders | [`Logic.SMT.Examples.Indexing`](../../../src/mathematics/Logic/SMT/Examples/Indexing.grd), [`Logic.SMT.Integer.Examples.Diophantine`](../../../src/mathematics/Logic/SMT/Integer/Examples/Diophantine.grd) |
| ARR-1 | `QF_AX` | `arr1-swap-twice`, `arr1-equal-slots`, sat `arr1-swap-once-sat` | Extensionality after exchanging two cells | — |
| DT-1 | `QF_UFDT` | `dt1-list-injective`, `…-sat` | Injectivity and acyclicity of list construction | [`Logic.SMT.Datatypes.Examples.Stacks`](../../../src/mathematics/Logic/SMT/Datatypes/Examples/Stacks.grd) |
| DT-2 | `QF_UFDT` | `dt2-tree-mirror`, `…-sat` | Injectivity and acyclicity of tree construction | [`Logic.SMT.Datatypes.Examples.Trees`](../../../src/mathematics/Logic/SMT/Datatypes/Examples/Trees.grd) (acyclicity) |
| DT-3 | `QF_DT` | `dt3-colour-split`, `…-sat` | Case splitting on a finite datatype | [`Logic.SMT.Datatypes.Examples.Signals`](../../../src/mathematics/Logic/SMT/Datatypes/Examples/Signals.grd) |
| BV-1 | `QF_BV` | `bv1-average-without-overflow`, sat `bv1-average-naive-sat` | The floor average of two 32-bit words without overflow | [`Logic.SMT.BitVector.Examples.Overflow`](../../../src/mathematics/Logic/SMT/BitVector/Examples/Overflow.grd) (bytes) |
| BV-2 | `QF_BV` | `bv2-divide-by-three`, `…-short-sat` | Division by three as a multiplication and a shift | — |
| BV-3 | `QF_BV` | `bv3-popcount-32`, `…-sat` | The parallel population count of a 32-bit word | [`Logic.SMT.BitVector.Examples.Population`](../../../src/mathematics/Logic/SMT/BitVector/Examples/Population.grd) (bytes) |
| BV-4 | `QF_BV` | `bv4-signed-overflow-test`, `…-sat` | The sign-bit test for signed overflow | — |
| BV-5 | `QF_BV` | `bv5-rotate-compose`, `…-sat` | Composing rotations by symbolic amounts | — |
| BV-6 | `QF_ABV` | `bv6-little-endian-store-load`, sat `bv6-big-endian-load-sat` | Storing a word into byte memory and loading it back | — |
| BV-7 | `QF_BV` | `bv7-multiply-by-{nine,seven}-32`, `bv7-multiply-by-nine-sat`, `bv7-exchange-by-sum-32` | Multiplication by constants and exchange by sums at 32 bits | [`Logic.SMT.BitVector.Examples.Words`](../../../src/mathematics/Logic/SMT/BitVector/Examples/Words.grd) (exchange at 8 bits) |
| BV-8 | `QF_BV` | `bv8-carry-is-sum-top-bit-32`, `bv8-saturating-add-32`, `…-sat` | The meaning of the carry and of saturating addition | [`Logic.SMT.BitVector.Examples.Overflow`](../../../src/mathematics/Logic/SMT/BitVector/Examples/Overflow.grd) (bytes) |
| STR-1 | `QF_SLIA` | `str1-rotated-letter`, sat `str1-commuting-letter` | A word equation refuted by counting letters | — |
| STR-2 | `QF_SLIA` | `str2-first-separator` | The first separator after a prefix without one | — |
| Q-1 | `UF` | `q1-group-inverse-product` | The inverse of a product, from the group axioms | [`Logic.SMT.Quantifiers.Examples.Groups`](../../../src/mathematics/Logic/SMT/Quantifiers/Examples/Groups.grd) |
| Q-4 | `UFLIA` | `q4-sorted-array`, `…-sat` | An instance of a sortedness invariant | [`Logic.SMT.Quantifiers.Examples.Orders`](../../../src/mathematics/Logic/SMT/Quantifiers/Examples/Orders.grd) (a sorted prefix below a key) |
| Q-5 | `UF` | `q5-matching-loop`, `…-sat` | A fact whose triggers form a matching loop | — |

## Running

Build the harness, then run it on the whole directory:

```
opam exec -- dune build bench/smt/smt_bench.exe
_build/default/bench/smt/smt_bench.exe --timeout 60 \
  --output /tmp/targets.jsonl --summary /tmp/targets-summary.json \
  --files bench/smt/targets
```

Options come before `--files`, which takes every remaining argument as a path.
The scripts form one family, `files`. Add `--reference z3` to record Z3's
answer beside each result. The options are described in
[`smt_bench.mli`](../smt_bench.mli). The harness reports a script that the
SMT-LIB front end refuses as `unsupported`, with the front end's error.
