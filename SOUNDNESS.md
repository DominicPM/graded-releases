# Soundness of Graded

When Graded says a theorem is proved, how much should you believe it? This
page answers in layers. It starts with what the kernel guarantees by
itself, then covers what the axioms add. It ends with what you must
also trust, which depends on how the proof was checked.

In brief:

- The kernel cannot prove a contradiction without using an axiom. This is
  argued below on paper, not yet checked by machine.
- Every axiom is one of thirteen fixed principles. All of them hold
  together in ordinary set theory with the axiom of choice, so using them
  is safe if that set theory is consistent.
- That guarantee covers the kernel's code. It also relies on the OCaml
  compiler, on the other code that runs in the same process, and, when
  Graded reuses an earlier check, on the store of saved results. The
  sections below say where each of these matters and how to remove it.

## What the kernel guarantees

The kernel is the small part of Graded that decides what counts as a
theorem. It lives in [`src/trusted`](src/trusted) and is compiled as a
separate library that cannot use any other part of Graded. Other code can
look inside terms and types. To make a new theorem, though, it must ask
the kernel, and the kernel accepts only the steps of the logic.

The central promise is this. Starting from the initial signature, no
sequence of calls to the kernel can produce a proof of falsity that

- has no variables in scope,
- rests on no hypotheses, and
- uses no axiom, as reported by `Kernel.axiom_dependencies`.

Image admission is the one exception, covered below. The promise holds
however the kernel is called. That includes calls in an unusual order and
calls that bypass the parser, the elaborator and the tactics.

The three conditions matter. A hypothesis may be false. A variable may
range over an empty type, and Graded allows empty types. Either can make
falsity follow without the logic being inconsistent.

### Why the rules keep the promise

Read each proposition as true or false, each function type as a set of
functions, and an equation as saying that two terms have the same value.
A theorem is then valid if its conclusion is true for every choice of
values for its variables that makes its hypotheses true. With no
variables and no hypotheses, its conclusion must simply be true. So it
cannot be falsity.

Each kernel rule turns valid theorems into valid theorems.

- The equality rules (reflexivity, transitivity, congruence and
  β-conversion) preserve values.
- The assumption rule keeps what it assumes as a hypothesis.
- Discharging a hypothesis is allowed only where the premises justify it.
- Abstraction checks that the variable it binds does not occur in a
  hypothesis.
- Substitution never captures a variable, and it keeps track of the
  variables needed to give each replacement a value.

A definition introduces a new name for a closed term, so it adds nothing
that was not already there. A constant defined by unique specification
names the one witness that a closed theorem provides, and it inherits
that theorem's dependencies. A new type cut out of an existing one by a
predicate names the subset the predicate selects. That subset may be
empty, and its laws hold either way.

Every theorem carries a record of the declarations and axioms it depends
on. The record stays with the theorem even after a name drops out of its
statement, for example through rewriting. When theories are combined, two
different declarations under one name are refused. So if a closed
theorem's record lists no axiom, the argument above needed no axiom, and
its conclusion cannot be falsity.

## What the axioms add

The kernel's axioms are fixed. The initial signature defines the logical
connectives and the natural numbers, and supplies thirteen named axiom
schemas:

- extensionality (`eta_ax`), unique choice, induction and recursion on the
  natural numbers;
- four intermediate principles between intuitionistic and classical logic
  (`kreisel_putnam`, `weak_excluded_middle`, `prelinearity`, `smetanich`),
  and `excluded_middle`;
- countable choice, dependent choice, the Boolean prime ideal theorem and
  full choice.

No part of Graded, inside the kernel or outside it, can add another axiom.
A theory that needs a further assumption must state it as a hypothesis of
the theorems that use it, where every reader can see it.

All thirteen schemas are true in the ordinary model of higher-order logic
built from sets, provided the set theory includes the axiom of choice. A
proof that uses any of them therefore still cannot reach falsity, unless
set theory with choice is itself inconsistent.

### Grades

A grade is a label on each theorem. It gives an upper bound on the
principles the proof may use. The weakest grade, `I`, means
intuitionistic logic. Stronger grades allow, for example, the law of the
excluded middle (`C`) or forms of choice. Each axiom carries the grade of
the principle it states, and no rule gives a conclusion a lower grade than
it gives its premises or an axiom it uses. So a theorem graded `I` needs
none of the classical or choice axioms, even though the same kernel can
prove theorems that do.

The record of dependencies and the grade answer different questions. The
record names the axioms a proof actually used. The grade is a promise
about what it was allowed to use. Grades never weaken the main
guarantee: falsity is unreachable at every grade.

### How far this has been checked by machine

The argument above is written on paper. The library contains a
[machine-checked consistency proof](src/mathematics/Logic/Graded/Consistency/Definitional.grd)
for a formal description of the calculus and its definitions. That proof
builds a model from a universe of sets, using choice. Two links are still
missing:

- a proof that every step the OCaml kernel performs matches a step of
  that formal calculus;
- a proof that the library's elaborated definitions meet that theorem's
  conditions.

## What else you are trusting

### OCaml and the checking process

The kernel's protections rest on OCaml's type system. Other code cannot
build a theorem because the theorem type is abstract. That holds only if
nothing in the same process breaks the language's rules.

Some code that runs alongside the kernel uses low-level features that
OCaml cannot check, for speed or to reach C libraries. Examples are the
generated solver code, the exact rational arithmetic (including the Zarith
library) and the solver control code. A fault in that code could corrupt
the kernel's memory, just as a fault in the compiler or the runtime could.
Such code is kept small and reviewed. It is nonetheless part of what you
trust when you check a proof in a process that loads it.

### Code that a project brings with it

A theory can contain embedded OCaml, for example to define a new proof
method. Checking the theory runs that code with your permissions, inside
the checking process. Code of that kind can do anything a program can do,
including faking a result. Only check projects whose code you trust. The
Graded MCP server refuses proposed edits that add embedded OCaml.

## Reusing earlier checks

Checking a large library from scratch takes time, so Graded can save the
result of a check as an *image* and reuse it later. Batch commands such as
`graded_cli check` use no images unless asked. The editor's language
server and the MCP server reuse them by default.

When Graded reuses an image, the kernel accepts the stored theorems
without repeating their proofs. It still checks that each theorem's
statement, grade and dependencies fit the current theory. It cannot check
that the proof was ever carried out. A theorem built on a reused result,
even indirectly through an import, inherits that trust.

Saved images are sealed with a secret key kept in
`graded/theory-image-secret` under `XDG_STATE_HOME`, or in
`~/.local/state` by default. Graded uses an image only if its seal is
valid, the file belongs to you, and it was made from the same kernel
source. Reusing a whole theory without elaborating it again also needs
the same front end. These checks stop accidents and other users. They do not stop
code running under your own account.

- **Any code running as you can forge an image.** It can read the secret
  key and seal a record of any statement it likes, including falsity. The
  kernel lets only one part of a process claim the right to admit stored
  theorems. Within the process, though, the real boundary is the secret key
  and the code that is loaded, not that right.
- **Checking an untrusted project can affect later checks.** `--cold`
  protects only the process it runs in. Embedded OCaml from the project
  still runs, and it could write forged images that a later editor or MCP
  session then accepts. If you have checked code you do not trust, delete
  the image store and the secret key before relying on cached results.
- **`--artefacts verify` does not replace everything.** It rechecks proofs
  and writes fresh images that any front end can use. An older image made
  for one particular front end is still read first in cache mode. To start
  afresh, delete the store.
- **Images are matched to source code, not to the whole build.** The kernel
  and front end are identified by their source files. Two builds that
  differ only in compiler version, build flags or libraries such as Zarith
  count as the same.
- **An MCP connection may use another build.** An MCP server that attaches
  to a running editor language server uses that server's build and
  settings. After a rebuild, restart both. Every MCP receipt names the build
  that checked it.

## Rechecking a proof from source

You can always rerun a proof and everything it depends on without trusting
any image. Start a fresh process and name the theory that contains the
proof. For example, to check `my-theories/Example.grd` and all its imports,
run

```sh
graded_cli check --cold --root my-theories Example
```

`--cold` overrides any image setting. It also turns off the kernel's
admission of stored theorems and leaves the store closed. A fresh process
also rules out results held in memory by an editor or server. If the check
from source fails, an earlier image cannot show that the current proof
works.

This check still relies on the kernel, on OCaml and on the code that runs
in the process, as described above. It does not rely on any earlier run.

To refresh the store while rerunning the proofs, use
[`--artefacts verify`](docs/checking.md#choose-an-image-mode). It writes new
images for eligible theories without reading old ones. Front-end-specific
images survive it, as noted above.
