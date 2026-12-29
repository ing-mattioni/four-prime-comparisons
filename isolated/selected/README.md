# Testing a symmetric power with a single Euler coefficient

[Five-page paper](Single-coefficient.pdf) · [LaTeX source](Single-coefficient.tex) · [Cutoff proof](multiple6.md) · [Original local theory](../lean/notes/Sharp-local-comparison.pdf)

**Research draft, 29 December 2026.** The previous prefix theorem asks how many coefficients to read starting with the first. Here we may read the coefficient of $X^2$ without observing the coefficient of $X$.

For the prescribed affine $E_8$ candidate on aligned local pairs, our classification gives the following complete list of degrees $m\ge5$ in which this works.

| Degree | Condition |
|---|---|
| $6q+1$ | All $q\ge1$ |
| $6q$ with odd $q$ | $1\le q\le63$ |
| $6q$ with even $q$ | $2\le q\le68$ |

The final even success is **408**. The first even degree in which *no* one coefficient works is **16**. In that degree different indices may require different counterexamples. The first two coefficients taken together still suffice.

## Exact checks

Run from this directory using Python 3.11 or later with assertions enabled. The first two scripts use only the standard library. The last uses SymPy 1.14.0.

```sh
python3 multiple6.py
python3 crosscheck.py
python3 verify.py 42
```

- [multiple6.py](multiple6.py) implements the finite part of the proof for multiples of six using Newton's identity and integer transformations of polynomials. It verifies all 66 positivity cases and the five intermediate negative witnesses.
- [crosscheck.py](crosscheck.py) independently reconstructs the polynomials from the graph and pair products for $1\le q\le76$, compares them with the first script and checks positivity by de Casteljau subdivision. Both checks give 890 terminal intervals.
- [verify.py](verify.py) reconstructs all the Euler polynomials, checks small rational certificates in degrees 12 and 16 and isolates real roots exactly. [Recorded output](checks.txt) lists all sufficient indices up to reflection $j\leftrightarrow m+1-j$ for degrees 5 through 42. A blank list means none works.

To rebuild the paper, run pdfLaTeX twice on the source. The draft uses the earlier local classification. The new results have computational checks and mathematical arguments, with no Lean formalization of this extension. They make no assertion about existence of global automorphic lifts.

## Open question

[Are there infinitely many degrees like 16?](question.md) The exhaustive check through 42 gives one such degree. It does not settle the infinitude question.

Claudio Mattioni proposed the original cubic comparison and directed the project. OpenAI Codex developed the mathematical arguments, code, tests and exposition. Independent expert review and a full priority assessment remain pending.
