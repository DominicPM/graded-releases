(lang dune 3.0)

(name graded)

; One version for the prover and every library of the repository: the
; release identifier in a release's own commit, and in every other commit
; the release being prepared followed by -dev. releases/README.md says when
; it changes; Graded.Release reads it.
(version 2026-12-27)

; The package's dependencies, from which Dune generates graded.opam.
; graded.opam.locked pins the whole dependency closure at the versions
; development uses; docs/installation.md says how to install from it and how
; to regenerate it.  `dune install` installs the executables alone: an
; installed one is pointed at the embedded-OCaml SDK in the build directory
; with --ml-sdk _build/default/src.

(generate_opam_files true)

(source
 (github DominicPM/graded-releases))

(license BSD-3-Clause)

(authors "Dominic Mulligan")

(maintainers "Dominic Mulligan")

(package
 (name graded)
 (allow_empty)
 (synopsis "A prover for a graded higher-order logic, with a checked mathematics library")
 (depends
  (ocaml (>= 5.5.1))
  (cmarkit (>= 0.4.0))
  (mtime (>= 2.0))
  (uucp (>= 18.0.0))
  (zarith (>= 1.14))
  (ocamlfind :with-test)
  (ocamlformat :with-test)))
