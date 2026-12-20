# Plan for verifying OCaml programs

Each example pairs an OCaml program with a client and an observable result.
Start by stating the weakest precondition (WP) for the client in the source
semantics. Finish by proving an adequacy corollary that states what follows
for executions under the chosen evaluation policy, memory model and external
contracts.

Use `sep` to apply the registered `[wp]` rules. These rules reduce an expression
to obligations for its subexpressions and continuations. Supply function
contracts through `[spec]` and state any loop invariants or bounds needed to
exclude overflow. If a step fails, inspect the remaining goal. Prove any
missing ownership lemma or correct the rule or its dispatch, then check the
example again. Reason about individual machine steps when proving the
reusable rule sound.

| Example | Program and proof objective |
| --- | --- |
| 1. Reference operation | From ownership of a cell containing zero, `incr r` returns unit and leaves the cell containing one. |
| 2. Closed reference | `let r = ref 0 in incr r; !r` runs safely from empty ownership and every finished execution returns one. |
| 3. Captured state | Create one counter closure, invoke it twice in explicit sequence, and return the pair of observed results. Prove the pair is `(1, 2)` using the same hidden cell across both calls. |
| 4. Recursion | Verify a closed call of factorial at five returns 120. Generalise to nonnegative inputs whose mathematical factorial fits the modelled OCaml integer. |
| 5. Higher-order lists | Verify length, map and fold-left against their list operations. Specify the supplied function and check a closed client that distinguishes left-to-right accumulation. |
| 6. Exceptions | A closure assigns one to a captured reference and raises a local exception. The handler reads the updated reference and returns one. Then verify a failing association-list lookup and its handler. |
| 7. Mutable aggregates | Specify a mutable record counter and an array-filling loop. Verify the client’s final count and each initialised array element. |
| 8. Kernel list utility | Verify the exported `Util.merge_uniq` on sorted duplicate-free inputs under its comparator contract. Establish safety, ordering, absence of duplicates and equality with the represented union. |
| 9. Modules | Seal an ordered-set functor by its signature and prove an insert-and-query client through the exposed operations. |
| 10. Memoisation | Verify a repeated lookup in a `Hashtbl.Make` memo table, including the cache-hit case. |
| 11. Hash-consing | Verify the kernel's weak hash-consing client under explicit weak-reference and identity assumptions. |
| 12. Concurrency | Verify the atomic stamp counter, mutex-protected sharded table and domain-local cache against their client specifications. |
| 13 onward. Kernel clients | Compose verified operations into kernel slices. For each slice, name the exported OCaml entry point, visible result and remaining external assumptions. |

The examples need not be tackled in order. A single execution establishes
that its result is reachable. A partial-correctness proof with adequacy
establishes safety and constrains the result of every terminating execution.
Termination requires a separate proof.
