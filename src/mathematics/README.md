# Graded mathematics library

This directory contains the checked `.grd` library. Qualified theory names follow
paths beneath it: `Arithmetic.Natural.Basic` is `Arithmetic/Natural/Basic.grd`.
`Standard` gathers the top-level subjects, while each subject umbrella gives a
more focused entry point.

The full guide is part of the [Graded handbook](../../docs/library/README.md):

- [Find a notable theorem](../../docs/library/catalogue.md).
- [Read the model conventions and scope](../../docs/library/conventions.md).
- [Follow the normative library style guide](../../docs/library/style.md).

Read a result's checked statement for its grade, hypotheses, carrier and
any degenerate cases.

Before editing library source, read [AGENTS.md](../../AGENTS.md), the complete
[style guide](../../docs/library/style.md), and the nearby theories. Publish all
`.grd` changes through the checked MCP prepare/apply workflow.

The publication configuration in [documentation.json](documentation.json)
selects the handbook's catalogue and tag registry. Theory names and figure
asset paths are relative to this directory.
