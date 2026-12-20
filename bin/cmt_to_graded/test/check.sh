set -eu
exporter=$1
compiler=$2
native_compiler=$8
"$compiler" -bin-annot -c reference.ml
"$exporter" reference.cmt reference.ml > actual
diff -u reference.expected actual

# Typedtree has already interpreted the sign, width and byte escapes.
while IFS='|' read -r literal expected; do
  printf '%s\n' "$literal" > literal.ml
  "$compiler" -bin-annot -c literal.ml
  "$exporter" literal.cmt literal.ml > actual
  test "$(tail -n 1 actual)" = "constant_expression ($expected)"
done <<'LITERALS'
-1|Int (-1)
0xffffffffl|Int32 (-1)
-9223372036854775808L|Int64 (-9223372036854775808)
-1n|NativeInt (-1)
'\255'|Character 255
"\000\255"|String (of_list [0; 255])
LITERALS
# A line directive may supply a filename which is not UTF-8.
printf '# 31 "\377"\n' > renamed.ml
cat reference.ml >> renamed.ml
"$compiler" -bin-annot -c renamed.ml
"$exporter" renamed.cmt renamed.ml > actual
grep -Fq 'mk_source_location (of_list [255]) 31 4' actual
cat reference.ml > changed.ml
echo >> changed.ml
if "$exporter" reference.cmt changed.ml > actual 2> diagnostic; then exit 1; fi
test ! -s actual
grep -q 'source digest mismatch' diagnostic

# A local function named incr must never resolve as the Stdlib primitive.
echo 'let incr = fun r -> r in incr 0' > shadow.ml
"$compiler" -bin-annot -c shadow.ml
"$exporter" shadow.cmt shadow.ml > actual
grep -q 'application (local_value "incr")' actual
if grep -q increment_reference actual; then exit 1; fi

# Unsupported evaluations must fail before emitting any partial expression.
echo 'while false do () done' > loop.ml
"$compiler" -bin-annot -c loop.ml
if "$exporter" loop.cmt loop.ml > actual 2> diagnostic; then exit 1; fi
test ! -s actual
grep -q 'unsupported expression' diagnostic

# Compile the actual kernel source. Copy it here to reproduce the source
# locations independently of the caller's checkout and Dune sandbox path.
cat "$4" > util.ml
cat "$5" > util.mli
"$compiler" -bin-annot -c util.mli util.ml
"$exporter" --value merge_uniq util.cmt util.ml > actual
"$3" actual 44d49ade2973da764be0ec4a369e5ccd
python3 "$6" actual "$7"
if "$exporter" --value unknown util.cmt util.ml > actual 2> diagnostic; then exit 1; fi
test ! -s actual
grep -q 'unknown binding unknown' diagnostic

"$native_compiler" -o merge_cases util.ml merge_cases.ml
./merge_cases
