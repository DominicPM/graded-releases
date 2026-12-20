# Build the server

The extension uses the `graded_lsp` language server. In an opam switch
with OCaml 5.5.1, run these commands from the Graded repository root.

```sh
opam install dune cmarkit mtime uucp zarith
opam exec -- make build
```

When you open a theory, the extension looks for
`_build/default/bin/graded_lsp.exe` in the workspace or its nearest enclosing
Dune project, then for `graded_lsp` on your `PATH`. Set `graded.serverPath` to
select another executable.

Use **Graded: Show Setup Diagnostics** to see the chosen executable, launch
arguments and server state.
