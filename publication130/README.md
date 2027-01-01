# Manuscripts and editorial sources

[Artin–Tate reciprocity for a family of cubics in Lean](paper/Artin-Tate-v1.30.0.pdf) · [LaTeX source](paper/Artin-Tate-v1.30.0.tex)

[Due radici, due risposte](guida/Guida-v1.30.0.pdf) · [Sorgente LaTeX](guida/Guida-v1.30.0.tex) · [Esempi](guida/esempiguida.py) · [Risultati attesi](guida/esempiguida.txt)

The paper is a standalone account of the main theorems and their proofs. The earlier [level-23 manuscript](../level23/paper/Cubic-level-23.pdf) remains available as a companion. The [release map](../RELEASE-MAP.md) provides direct links to the Lean declarations for all 21 stages.

[Additional exact computations for the paper](paper/examples.py) · [Expected output](paper/examples.txt)

The paper examples verify the modulo 11 calculations, the two uniformizer values at level 671, the negative twists, projective counts, the determinant recovered by Newton identities and the finite distinction between residue degrees. The Italian guide has its own lifting experiment. These two scripts supplement the 18 historical programs.

## Rebuild both PDFs

Run `bash publication130/typeset.sh` from the directory above this one. It requires a working pdfLaTeX installation with Latin Modern, AMS packages, mathtools, microtype, hyperref, fancyhdr, geometry, booktabs, TikZ, Palatino and Helvetica support. The script runs twice per document for references. It checks final logs for unresolved references and overfull boxes. The two rebuilt PDFs go to a new directory passed as an argument or a temporary directory printed on completion. PDF bytes may vary with the installed TeX distribution.

To compare the guide's illustrative calculations in Bash with Python 3, use the commands below from this directory.

~~~bash
set -eo pipefail
python3 -B paper/examples.py | diff -u paper/examples.txt -
python3 -B guida/esempiguida.py | diff -u guida/esempiguida.txt -
~~~

[Attribution](CREDITS.md) · [BibTeX](citation.bib) · [Verification manual](../REPRODUCE.md)
