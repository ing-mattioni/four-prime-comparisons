#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh checks.sh
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error isolated.tex >build.log || { tail -n 40 build.log; exit 1; }
done
if grep -E 'undefined references|undefined citations|Overfull|Rerun to get|Missing character' isolated.log; then exit 1; fi
echo 'PDF built successfully as isolated.pdf.'
