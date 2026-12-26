#!/bin/sh
set -eu
mkdir -p tmp/pdfs output/pdf
for paper in "$@"; do
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs "$paper.tex" >tmp/"$paper".log || { tail -25 tmp/"$paper".log; exit 1; }
  done
  grep -E 'Overfull|undefined|LaTeX Warning|Missing character|Output written' tmp/"$paper".log || true
  cp "tmp/pdfs/$paper.pdf" output/pdf/
done
