#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if (($#)); then
  mkdir "$1"
  out=$(cd "$1" && pwd)
else
  out=$(mktemp -d)
fi
export SOURCE_DATE_EPOCH=1798761600 TZ=UTC
for src in paper/Artin-Tate-v1.30.0 guida/Guida-v1.30.0; do
  name=$(basename "$src")
  cd "$here/$(dirname "$src")"
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory="$out" "$name.tex" > "$out/$name-$pass.txt"
  done
  if grep -E 'Overfull|undefined references|Citation .*undefined' "$out/$name.log"; then
    echo "Check $out/$name.log" >&2
    exit 1
  fi
  test -s "$out/$name.pdf"
done
printf 'PDFs and build logs are in %s\n' "$out"
