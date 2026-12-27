# Hecke Eigenvalue Agreement and an Icosahedral Companion Theorem on GL₂

**Preprint v1.3.0 · 27 December 2026** · [PDF](Hecke-agreement.pdf) · [LaTeX source](Hecke-agreement.tex) · [Lean 4](lean/) · [Python output](checks.txt)

Claudio Mattioni proposed the original cubic comparison after reading John Baez and directed the project. OpenAI Codex developed the mathematical arguments, exposition, programs and Lean proofs. Independent human review is pending. Priority is unconfirmed.

## Reading guide

- **Theorems 1.1 and 1.2, pp. 1–2.** For two non-dihedral unitary cuspidal GL₂ representations over a number field, unrelated by twisting, upper natural density of trace agreement at least one half forces a density of 3/5 or 17/32. The paper characterizes both cases and gives an upper bound of 4917/10000 otherwise. Outside the shared-cubic tetrahedral case, each strict comparison of absolute values has lower natural density at least 27/200.
- **Theorem 7.1, p. 9.** For weight-one newforms subject to the same exclusions, the possible densities of **disagreement** through 39/64 are 2/5, 15/32, 35/64, 23/40 and 39/64. Section 7.1 constructs examples and infinite families.
- **Theorem 8.1, p. 12.** A third twist class with the same normalized cuspidal fourth power would force non-tempered primes to contribute at least 2/3 to the eighth moment. This gives a necessary condition for triples.
- **Theorem 9.1, p. 14.** For a single form with cuspidal fourth power, the paper deduces the unique normalized companion of (6) from a noncuspidal isobaric sixth lift without assuming a fifth lift. The higher lifts obtained are weak, with the specified local factors outside a finite set. No Artin representation is constructed.

## Prior work and questions for reviewers

Walji's [Theorem 4](https://arxiv.org/abs/1308.1469) already gives examples for both exceptional densities. Compare the absolute-value inequalities with [Tsang](https://arxiv.org/abs/2408.01643). For the companion problem, compare [Ramakrishnan's Theorem A′](https://arxiv.org/abs/0710.0676), [Proposition B and the question following it](https://arxiv.org/abs/0812.4787), and [Corollary B and equations (4.1) and (4.5)](https://arxiv.org/abs/1503.08242). [Lomelí and Navarro](https://arxiv.org/abs/2310.02458) treat the related function-field setting. The finite character argument follows the method of [Booker](https://arxiv.org/abs/1712.06876).

1. In Lemma 2.1, check the removal of higher prime powers in the eighth moment. In Lemma 2.2, check the absence of self-twists used for abelian classes.
2. In §9.1, check the exclusion of summands of ranks one and two and the quadratic determinant argument for the rank-three summand.
3. In §9.2, check how (7) and (8) imply the exact isobaric identity (9). The truncation uses the fifth moment of the squared magnitude. This argument retains prime powers throughout.
4. In §9.3, check the four cases of Asgari–Raghuram, alignment of the two central characters and the two cuspidal comparisons used to exclude opposite signs.

## Reproduction

Run these commands from this directory. The archive has the same layout after extraction. Check the original hashes before rebuilding.

```sh
sha256sum -c SHA256SUMS
sh check.sh > fresh.txt
diff -u checks.txt fresh.txt
sh lean/check.sh
sh build.sh
```

The Python checks need Python 3.9 or later and its standard library with assertions enabled. [verify.py](verify.py) expands the polynomial certificates, checks the leading minors, 1,400 integer coefficients, the eight-atom example and a moment identity. [check_solvable.py](check_solvable.py) enumerates projective counts, checks the five disagreement values and verifies arithmetic data for the seeds. [check_companion.py](check_companion.py) checks triple moments, the exterior-square factorization and all 81 binary icosahedral inner products. It tests both symmetric power decompositions through degree 60. The all-degree argument uses finite representation theory.

The [Lean guide](lean/README.md) explains the exact theorem statements and their limits. The Python and Lean checks are independent of each other. Neither verifies the global automorphic or lifting arguments.

The build runs the three Python programs and pdfLaTeX three times. It uses standard TeX Live packages including Latin Modern, AMS packages, geometry, booktabs, xcolor, fancyhdr, microtype and hyperref. The bibliography and matrices are in the single source file. PDF hashes may vary with the TeX installation, time and identifiers.
