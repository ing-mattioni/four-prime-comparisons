# Counting roots of x³ − x − 1 with a weight-one eta product in Lean

**Preprint · 29 December 2026 · v1.7.0**

[Read the paper](Cubic-level-23.pdf) · [LaTeX source](Cubic-level-23.tex) · [Proof guide](../README.md) · [Recorded audit](../audit.txt)

## The results

Let $N_p$ be the number of distinct roots of $x^3-x-1$ modulo $p$ and let $a_n$ be the coefficients of $\eta(z)\eta(23z)$. The paper starts with $a_p=N_p-1$ and proves how to recover every positive coefficient from the prime-field counts. In particular $a_{13}=-1$ and $a_{13^2}=0$, while $a_{59}=2$ and $a_{59^2}=3$.

The second result identifies the local Artin denominators of the cubic with $1-a_pT+\chi_{23}(p)T^2$ for every finite prime. At 23 the inertia invariants have dimension one and the denominator is $1-T$. The proof constructs a continuous irreducible complex representation of the absolute Galois group of the rationals, with image isomorphic to $S_3$.

For the degree-three field $E=\mathbb Q[t]/(t^3-t-1)$, the number of ideals of norm $n\ge1$ is $\sum_{d\mid n}a_d$. The bound $|a_n|\le\tau(n)$ is sharp. The Dedekind zeta function satisfies $\zeta_E(s)=\zeta(s)\sum_{n\ge1} a_n n^{-s}$ throughout $\Re s>1$.

| Sections | Content | Lean sources |
|---|---|---|
| 1–3 | The theta–eta identity and prime comparison | [Identity](../Level23/Identity.lean), [Trace](../Level23/Trace.lean) |
| 4–7 | Cubic reciprocity and the last calculation modulo two | [AllPrimes](../Level23/AllPrimes.lean), [Euler](../Level23/Euler.lean) |
| 8–9 | Weight-one Hecke relation, recurrence, multiplicativity, closed formula and uniqueness | [HeckeIdentity](../Level23/HeckeIdentity.lean), [AllPositive](../Level23/AllPositive.lean) |
| 10 | Integral model and pullback to the absolute Galois group | [Standard](../Level23/Standard.lean), [Absolute](../Level23/Absolute.lean) |
| 11 | Arithmetic Frobenius on the inertia-fixed space | [ArtinPlaces](../Level23/ArtinPlaces.lean), [Artin](../Level23/Artin.lean) |
| 12 | Integral basis and local factors | [CubicField](../Level23/CubicField.lean), [NormFactors](../Level23/NormFactors.lean), [FactorDegrees](../Level23/FactorDegrees.lean) |
| 13 | Counting ideals of prescribed norm | [IdealSieve](../Level23/IdealSieve.lean), [IdealCount](../Level23/IdealCount.lean) |
| 14 | Sharp divisor bound, absolute convergence and zeta factorization | [DivisorBound](../Level23/DivisorBound.lean), [ZetaConvolution](../Level23/ZetaConvolution.lean), [DedekindZeta](../Level23/DedekindZeta.lean) |
| 15–16 | Statements, checks, provenance and references | [Audit](../Audit.lean), [verification script](../verify_release.py) |

This formalization concerns the coefficients, finite local factors and absolutely convergent Dirichlet series of this classical example. It does not establish analytic continuation of global L-functions or general Langlands reciprocity. Independent human review is pending. No claim of priority is made.

## Reproduce the results

Use the `level23` directory in the repository or the standalone proof archive. With Lean 4.35.0, Lake and Python 3.9+ installed, run

```sh
lake exe cache get
lake build
python3 verify_release.py
```

The cache command downloads compiled dependencies. See the [verification environment](../README.md#reproduce) for the cache used in these checks. The archive contains all project sources and the dependency manifest. It excludes the toolchain and compiled dependencies.

The checker verifies the file hashes and runs `lake env lean Audit.lean`. All 148 declarations report only `propext`, `Classical.choice` and `Quot.sound`. Review the definitions and theorem statements alongside the axiom reports.

[The prime check](check_primes.py) uses Euler’s pentagonal expansion and polynomial gcds, with direct root enumeration through 1,000. It verifies all [78,498 primes](checks.txt) through one million. [The index check](check_indices.py) checks the formula, divisor bound and equality criterion at [all one million positive indices](indices.txt). The [ideal check](check_ideals.py) compares counts from Hermite normal forms with divisor sums of the eta coefficients at [201 norms](ideals.txt), including 529. All three computations are independent of the Lean proof. The checker also runs the three supporting tests of the quadratic forms, normalization and cubic symbol.

To rebuild the preprint after checking the original files, run the following in `level23` with TeX Live installed. Rebuilding can change the PDF digest.

```sh
cd paper
pdflatex -halt-on-error Cubic-level-23.tex
pdflatex -halt-on-error Cubic-level-23.tex
pdflatex -halt-on-error Cubic-level-23.tex
```

## Citation and credits

Claudio Mattioni (project direction) and OpenAI Codex (proofs and exposition), *Counting roots of x³ − x − 1 with a weight-one eta product in Lean*, preprint, 29 December 2026, `ing-mattioni/four-prime-comparisons`, v1.7.0, `level23/paper`.

Claudio Mattioni proposed the cubic project after reading John Baez and directed the work. OpenAI Codex adapted the credited sources and developed the additional arguments, proofs, programs, checks and text. See the [source credits](../README.md#attribution-and-scope), [Apache license](../LICENSE) and [notices](../NOTICE) for the adapted Left to Solve contributions.
