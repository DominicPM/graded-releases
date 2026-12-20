# Run in the Dune build tree, which holds both sources and their annotations.
set -eu
exporter=$1
sources=$2
compiled="$sources/.graded_trusted.objs/byte"
set -- "$compiled/graded_trusted.cmt" "$sources/graded_trusted.ml-gen"
for source in "$sources"/*.ml "$sources"/*.mli; do
  filename=${source##*/}
  name=${filename%.*}
  unit=$(printf '%s' "$name" | awk '{ print toupper(substr($0,1,1)) substr($0,2) }')
  case "$filename" in *.mli) suffix=cmti ;; *) suffix=cmt ;; esac
  set -- "$@" "$compiled/graded_trusted__${unit}.$suffix" "$source"
done
exec "$exporter" --dependencies "$@"
