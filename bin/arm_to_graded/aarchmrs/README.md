# aarchmrs_to_graded

This tool generates the theories of `Language.AArch64.Configuration` from Arm's
machine-readable architecture (AARCHMRS) and the feature table of the Arm
model. It is an offline generator with its own Dune project. `bin/dune`
marks `bin/arm_to_graded` as data only, so the Graded build leaves it out,
and its output enters the library only after review.

## Inputs

- `Features.json` from the pinned AARCHMRS release
  (`AARCHMRS_OPENSOURCE_A_profile_FAT-2026-09`).
- `features.tsv`, the feature table: the Arm name, Graded name, group and
  source of each feature and architecture version. An optional noun phrase
  supplies the description, rendered as
  ``Whether `FEAT_X` is implemented: <phrase>.`` The Sail translator uses the
  same table for feature names.

## Building and testing

```
opam install yojson
opam exec -- dune build --root bin/arm_to_graded/aarchmrs
opam exec -- dune test --root bin/arm_to_graded/aarchmrs
```

The test translates a small fixture and compares each theory with its
expected text in `test/`.

## Running

From the repository root, replace `Features.json` with the path to the
release file and `OUT` with the output directory.

```
bin/arm_to_graded/aarchmrs/_build/default/aarchmrs_to_graded.exe \
  --features-json Features.json --feature-table bin/arm_to_graded/aarchmrs/features.tsv \
  --output-directory OUT --theory-prefix Language.AArch64.Configuration
```

The generator writes `Features.grd`, `Constraints.grd` and the umbrella
`Configuration.grd`. It reports how many constraints it translated and how
many involve ID register fields that the implementation must check.

For a constraint involving register fields, the generator retains any
consequence for features and versions alone. It treats each field comparison
as an unknown truth value. For example, `FEAT_A ==> (FEAT_B && ID.f >= 2)`
implies `FEAT_A ==> FEAT_B`, whereas `FEAT_A <=> ID.f >= 2` places no
independent restriction on `FEAT_A`.
