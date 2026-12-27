#!/bin/sh
set -eu
mkdir -p build
if [ "$#" -eq 0 ]; then
    set -- Trace-disagreement Prime-test-densities
fi
for paper in "$@"; do
    for n in 1 2 3; do
        pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build "$paper.tex" > "build/$paper.outlog" || { tail -30 "build/$paper.outlog"; exit 1; }
    done
    grep -E "Overfull|undefined|Warning|Missing character|Output written" "build/$paper.outlog" || true
    cp "build/$paper.pdf" .
done
