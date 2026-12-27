# Translator output

The output staging shared by the source translators. `staged_output.ml` and
`staged_output.mli` are the one copy; the AARCHMRS, Menhir and Sail translator
projects, each built with its own `--root`, link them by relative symlinks.
