# Coverage and resolution checks over the real wrapped library.
BEGIN { FS = "\t" }
NR == 1 { if ($12 != "obligation") exit 1; next }
{
  sources[$4] = 1
  if (length($2) != 32) bad = 1
  if ($8 == "external" && $9 ~ /^Graded_trusted[.]/) bad = 1
  if ($7 == "functor-application" && $9 == "Stdlib.Weak.Make" &&
      $12 == "functor:Stdlib.Weak.Make") weak = 1
  if ($7 == "value" && $9 == "Stdlib.Weak.Make.merge" &&
      $10 == "Nodes.merge" && $12 == "value:Stdlib.Weak.Make.merge") member = 1
  if ($7 == "value" && $8 == "parameter" && $10 == "E.compare") parameter = 1
  if ($7 == "value" && $9 == "Stdlib.Mutex.protect") mutex = 1
  if ($7 == "module" && $9 == "Stdlib.String") argument = 1
  if ($7 == "value" && $8 == "internal" && $10 == "Graded_trusted.Util.subset") own = 1
  if ($7 == "value" && $11 == "%eq" && $12 == "primitive:%eq") primitive = 1
}
END {
  if (bad || !weak || !member || !parameter || !mutex || !argument || !own || !primitive ||
      !("src/trusted/kernel.ml" in sources) || !("src/trusted/kernel.mli" in sources)) exit 1
}
