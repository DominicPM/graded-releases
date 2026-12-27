# Extraction examples

`naive_bayes.toml` exports the naïve Bayes predictor of the
`machine-learning` [library](../../../docs/libraries.md) for Boolean
features and observations. It processes the feature list in order,
including repeated features, and selects `true` on a tie. It uses exact
non-negative integer weights without requiring normalised probabilities.

From the repository root, with the Graded CLI built, run the commands of this
page in one shell. They keep their files in a private directory that
`mktemp` makes, never at a path another user could have created:

```sh
scratch=$(mktemp -d)
opam exec -- _build/default/bin/graded_cli.exe export generate \
  --root src/libraries/machine-learning --library-path src/mathematics \
  --profile src/codegen/examples/naive_bayes.toml \
  --output "$scratch/naive-bayes" --external-contract
```

The output directory must not already exist. The selected target profiles
require OCaml 5.5.1 or later and Rust 1.92.0 or later. Their generated files
are `$scratch/naive-bayes/ocaml/graded.{mli,ml}` and
`$scratch/naive-bayes/rust/lib.rs`.

To compile the OCaml files and run a small client, install `ocamlfind`, Zarith
and GMP, then run from the repository root:

```sh
graded_build="$scratch/bayes-ocaml"
graded_generated="$scratch/naive-bayes/ocaml"
mkdir "$graded_build"
opam exec -- ocamlfind ocamlopt -I "$graded_build" \
  -c runtimes/ocaml/solver_control.mli -o "$graded_build/solver_control.cmi"
opam exec -- ocamlfind ocamlopt -I "$graded_build" \
  -c runtimes/ocaml/solver_control.ml -o "$graded_build/solver_control.cmx"
opam exec -- ocamlfind ocamlopt -package zarith -I "$graded_build" \
  -c runtimes/ocaml/graded_rational.mli -o "$graded_build/graded_rational.cmi"
opam exec -- ocamlfind ocamlopt -package zarith -I "$graded_build" \
  -c runtimes/ocaml/graded_rational.ml -o "$graded_build/graded_rational.cmx"
opam exec -- ocamlfind ocamlopt -package zarith -I "$graded_build" \
  -c "$graded_generated/graded.mli" -o "$graded_build/graded.cmi"
opam exec -- ocamlfind ocamlopt -package zarith -I "$graded_build" \
  -c "$graded_generated/graded.ml" -o "$graded_build/graded.cmx"
cat > "$graded_build/client.ml" <<'EOF'
let one = Graded_rational.natural_literal "1"
let () = assert (Graded.list_predict_nat [false; true]
  (fun _ -> one) (fun _ _ _ -> one) Fun.id)
EOF
opam exec -- ocamlfind ocamlopt -package zarith -linkpkg -I "$graded_build" \
  "$graded_build/solver_control.cmx" "$graded_build/graded_rational.cmx" "$graded_build/graded.cmx" \
  "$graded_build/client.ml" -o "$graded_build/client"
"$graded_build/client"
```

For Rust, copy the generated library into a Cargo project and depend on the
repository's `graded-rational` crate. From the repository root:

```sh
graded_repo=$(pwd)
graded_rust="$scratch/bayes-rust"
mkdir -p "$graded_rust/src"
cp "$scratch/naive-bayes/rust/lib.rs" "$graded_rust/src/lib.rs"
cat > "$graded_rust/Cargo.toml" <<EOF
[package]
name = "graded-bayes-example"
version = "0.1.0"
edition = "2024"

[dependencies]
graded-rational = { path = "$graded_repo/runtimes/rust/graded-rational" }
EOF
cat > "$graded_rust/src/main.rs" <<'EOF'
use graded_bayes_example::list_predict_nat;
use std::collections::VecDeque;

fn main() {
    let one = || graded_rational::natural_literal("1");
    assert!(list_predict_nat(VecDeque::from([false, true]),
        |_| one(), |_, _, _| one(), |x| x));
}
EOF
cargo run --manifest-path "$graded_rust/Cargo.toml"
```

Cargo must be able to obtain `num-bigint`, `num-integer`, and `num-traits`, or
find them in its cache. See [the runtime guide](../../../runtimes/README.md)
for the bindings' behaviour and dependencies. The profile records those
implementations' arithmetic and allocation assumptions; source correspondence
does not certify a compiler, runtime, native program, or final serialised bytes.
