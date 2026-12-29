# Counting roots of x³ − x − 1 with a weight-one eta product in Lean

**Preprint · 29 December 2026 · v1.5.0**

[Read the paper](Cubic-level-23.pdf) · [LaTeX source](Cubic-level-23.tex) · [Proof guide](../README.md) · [Recorded audit](../audit.txt)

Let $N_p$ count the distinct roots of $x^3-x-1$ modulo a prime $p$. Write $a_n$ for the coefficient of $q^n$ in $\eta(z)\eta(23z)$. The Lean development proves

$$
a_p=N_p-1\qquad\text{for every prime }p.
$$

It also matches $1-a_pT+\chi_{23}(p)T^2$ with the polynomial prescribed by the splitting type, including $1-T$ at 23. Here $\chi_{23}$ is the quadratic character modulo 23.

The discriminant alone cannot tell 13 from 59. It is a square at both primes, yet the cubic has no roots at 13 and three at 59. Section 8 traces this distinction to two different residues in the field of four elements.

## What Lean proves

| Statement | Where to look |
| --- | --- |
| The theta difference gives the eta product, with convergent Fourier series | [Identity](../Level23/Identity.lean) and [Euler](../Level23/Euler.lean) |
| The cube test reduces to a periodicity theorem for the cubic symbol | [Reduction](../Reciprocity.md) and [reciprocity argument](../Jacobi.md) |
| The periodicity theorem and the prime coefficient identity | [AllPrimes](../Level23/AllPrimes.lean) |
| The splitting criterion and equality of the local polynomials | [Euler](../Level23/Euler.lean) |

The identity is classical. The contribution is a Lean proof using explicit arithmetic, including the reciprocity step. The arithmetic polynomial is defined from root counts with a separate case at 23. The formalization does not construct local Artin representations or identify global L-series. Independent human review is pending. No claim of priority is made.

## Reproduce the results

Use the `level23` directory from the archive or repository. The PDF links to [the audited proof revision](https://github.com/ing-mattioni/four-prime-comparisons/tree/77a5920a4b5be12e6ccb83ab0bcd9d2f43a5bcd8/level23). The same Lean sources and dependency manifest are included here.

With Lean 4.33.1 and Lake, run the following in `level23`. The first run downloads dependencies and the Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

All 76 declarations in [the audit](../Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. The audit checks axiom dependencies. Readers should also inspect the definitions and theorem statements.

For a separate finite check with Python 3.9 or later and the standard library, run these commands from the same directory.

```sh
python3 paper/check_primes.py > fresh.txt
diff -u paper/checks.txt fresh.txt
```

The [checker](check_primes.py) uses Euler’s pentagonal number theorem for the coefficients and polynomial gcds for the roots. It also enumerates the roots directly through 1,000. The [recorded run](checks.txt) found agreement of both the coefficients and the polynomials at all 78,498 primes through one million. The Lean proof is independent of this finite check.

To check the files in the standalone archive, run `sha256sum -c SHA256SUMS` in the extracted `level23` directory. To rebuild the paper with a full TeX Live installation, use

```sh
cd paper
pdflatex -halt-on-error Cubic-level-23.tex
pdflatex -halt-on-error Cubic-level-23.tex
```

## Citation and credits

Claudio Mattioni (project direction) and OpenAI Codex (proofs and exposition), *Counting roots of x³ − x − 1 with a weight-one eta product in Lean*, preprint, 29 December 2026, `ing-mattioni/four-prime-comparisons`, v1.5.0, `level23/paper`.

Claudio Mattioni proposed the cubic project after reading John Baez and directed the work. OpenAI Codex adapted the credited sources and developed the additional arguments, proofs, programs, checks and text. See the [source credits](../README.md#attribution-and-scope), [Apache license](../LICENSE) and [notices](../NOTICE) for the adapted Left to Solve contributions.
