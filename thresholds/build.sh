#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
        -output-directory="$out" Trace-thresholds.tex
done
if grep -E 'undefined references|undefined citations|Overfull|Rerun to get' "$out/Trace-thresholds.log"; then
    echo "Inspect the PDF build diagnostics." >&2
    exit 1
fi
cp "$out/Trace-thresholds.pdf" Trace-thresholds.pdf
