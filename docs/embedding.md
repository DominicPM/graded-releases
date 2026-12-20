# Extend Graded from OCaml

When extending Graded or writing tools for it, start with the
[trust boundary](contributing.md#what-must-be-trusted). Read the relevant
`.mli` files for module interfaces and invariants.

## Choose an interface

| Module/layer | Responsibility |
| --- | --- |
| `Kernel` | Checked constructors, primitive rules and nominal declaration identity |
| `Environment` | Transactional package declarations |
| `Theory` | Immutable lexical contexts, facts and registrations |
| `Theory_loader` | Dependency-aware checking, invalidation and shared reuse |
| `Proof_state.finish` | Reconstruct evidence against the original goal, variables, hypotheses and grade |
| `Search_control` | Separate ordinary tactic refusal from cancellation and resource exhaustion |
| `Printer` | Distinguish human display, lossless source and bounded diagnostic previews |

Pass the theory explicitly and preserve the caller's context. If a command
fails, its immutable input context remains available. Use the owning
package's typed interface to build a declaration.

## Apply a typed declaration

This example declares binary trees and looks up their induction theorem.
Both arguments of `Fork` refer to sort zero, the tree itself. The two
`None` values indicate unnamed fields. Run the example in `make repl`,
ending the last line with `;;`.

```ocaml
open Graded
let bootstrap = Bootstrap.create ()
let base = Foundation.create bootstrap
let theory = Theory.import ~name:(Theory_name.of_string "Example") base []
let declaration : Datatype_spec.t = {
  parameters = [];
  sorts = [{
    name = Ident.of_string "Example.tree";
    constructors = [
      {name = Ident.of_string "Example.Leaf"; arguments = []};
      {name = Ident.of_string "Example.Fork"; arguments = [Rec 0; Rec 0]};
    ];
  }];
}
let theory, _ = Theory.apply theory
    (Command.Type {spec = declaration; fields = [[]; [None; None]]; deriving = None})
let induction = Theory.fact theory (Ident.of_string "Example.tree.induct")
```

Here `induction.theorems` contains one kernel theorem. Two theories can
use the same printed name for distinct declarations. When transferring a
proof, check declaration identities against the receiving signature.

`make repl` opens `Graded.Prelude` with printers for interactive implementation
work. Use MCP for changes to library theories.

## Proof methods in OCaml

A theory can define a proof method in an isolated OCaml worker. This one
returns the first assumption. It closes the goal only if that assumption
proves the required conclusion.

```text
ML Tools : { val assumption : Extension.method_ } = {
  let assumption _connection goal =
    match goal.Extension.assumptions with
    | (_, theorem) :: _ -> theorem
    | [] -> failwith "assumption: the goal has no assumptions"
}
method local_assumption = Tools.assumption
```

The worker asks the host kernel to build terms and apply primitive rules.
Only the host can declare types, constants or axioms. It checks the theorem
returned by the worker against the original obligation.
Antiquotations `@{term …}`, `@{type …}` and `@{thm …}` retain checked objects in
the declaration context. Requests have size, work and time bounds.

Each theory starts a fresh worker and initialises imported modules in a fixed
order. Commands in that theory can share changes to the worker's memory.
Importers start with their own worker state. Changes to files can
persist after the worker exits. Only load projects whose code you trust.

MCP rejects new embedded OCaml in private declarations and proposed edits.
See [the worker example](../tests/cli/Embedded.grd) for a complete theory
with three methods and their proofs.
