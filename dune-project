(lang dune 3.0)

(name graded)

; The package's dependencies, which CI installs at fixed versions
; (.github/workflows/ci.yml).  No opam file is
; generated, since the repository's top level holds only the sources and
; their build files.  `dune install` installs the executables alone: an
; installed one is pointed at the embedded-OCaml SDK in the build directory
; with --ml-sdk _build/default/src.

(package
 (name graded)
 (allow_empty)
 (synopsis "A prover for a graded higher-order logic, with a checked mathematics library")
 (depends
  (ocaml (>= 5.5.1))
  (dune (>= 3.0))
  (cmarkit (>= 0.4.0))
  (mtime (>= 2.0))
  (uucp (>= 18.0.0))
  (zarith (>= 1.14))))
