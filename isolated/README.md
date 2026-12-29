# Isolated symmetric power lifts in a fourth-power fibre

**Preprint v1.4.0 · 28 December 2026** · [Paper](Isolated-symmetric-powers.pdf) · [LaTeX](isolated.tex) · [Four-page local proof](lean/notes/Sharp-local-comparison.pdf) · [Illustrated proof guide](lean/Isolated-powers-guide-v0.2.0.pdf) · [Lean sources and audit](lean/)

Claudio Mattioni proposed the original cubic comparison after reading John Baez and directed the project. OpenAI Codex developed the mathematical arguments, exposition, formalization, programs and checks. Independent expert review and a full priority assessment are pending.

## How many coefficients decide a local comparison?

Consider two pairs of complex eigenvalues with determinant one and real traces x and z. Assume x = z or both xz = −1 and x² + z² = 3. Compare the m-th symmetric power of the first pair with the candidate built from the two pairs by the affine E₈ recurrence. Section 5 gives the character description. The local note defines the candidate directly from the nine lists.

Theorem 6.3 determines the shortest initial segment of the nonconstant coefficients of ∏(1 − αX) that forces equality of the two eigenvalue multisets with multiplicity.

| Degree m | Minimum | Examples |
| --- | ---: | --- |
| 0 through 4 | 0 | Equality is automatic |
| 5 through 10 | 1 | 5, 6, 7, 8, 9, 10 |
| m ≥ 11 and m ≡ 5 modulo 12 | 1 | 17, 29, 41, 53 |
| Every other m ≥ 11 | 2 | 11, 12, 16, 18 |

The [Lean proof](lean/Isolated/Optimal.lean) gives tempered diagonal examples in every degree requiring two coefficients. The theorem concerns the prescribed candidate and initial coefficients. The [December 29 follow-up](selected/) classifies the quadratic coefficient alone and studies other individual indices. The examples establish local sharpness only.

## From local data to global lifts

The paper assumes two unitary cuspidal GL₂ representations over a number field in different twist classes with the same cuspidal normalized fourth symmetric power. A lift is an isobaric automorphic representation with matching semisimple parameters outside a finite set.

- **Theorems 1.1 and 1.2** propose that the two forms have the same set of lift degrees m ≥ 5. The possibilities are the empty set, {8, 9, 10, 16}, and all m ≥ 5. Section 2 gives the global twist argument. Sections 3–5 force the candidate multiplicities and treat mixed products.
- **Theorem 6.1 and Corollary 6.4** concern a proposed isobaric sum of unitary cuspidal representations of total rank m + 1. A linear match in degree 5, 6, 7 or m ≡ 5 modulo 12 forces all lifts for both forms. The comparison is required at all but finitely many primes. There is no bound here on the number of primes to sample.
- **Corollary 6.5** bounds the squared normalized traces of both forms by a common set of at most ⌈m/2⌉ + 2 algebraic integers in [0, 4], outside finitely many places, under first-coefficient agreement in any degree m ≥ 5.
- **Proposition 6.6** gives sufficient bounds for direct sums of a common parity with arbitrary repetitions. The first four coefficients in odd parity or five in even parity force each summand to pass separately. See [the proof](sums.tex) and [the Lean test](lean/Isolated/Local.lean).
- **Sections 7 and 8** give a critical-line criterion and a necessary condition for the four-degree case. Seven partial Rankin–Selberg functions would have to vanish at the same real point between 1/2 and 1. The paper does not establish that the four-degree case occurs.

The earlier [companion paper, §9](https://github.com/ing-mattioni/four-prime-comparisons/tree/v1.3.0/agreement) starts from a single form and a sixth lift. This paper starts with a pair and allows a lift in an arbitrary degree. Neither construction gives an Artin representation.

## What Lean checks

The [v0.2.0 companion](lean/) uses Lean 4.24.0 and Mathlib. Its 50 modules include the local spectral trichotomy, the sharp coefficient test, finite support and conditional results on lift sets. The audit checks 247 named public theorems, with only the standard axioms of propositional extensionality, choice and quotient soundness in their dependencies. The Lean proof of Lemma 6.2 uses a different large-degree estimate and 145 generated integer certificates. The Python proof in the paper instead checks all degrees 5–767 by two modular calculations.

The [Bridge](lean/Isolated/Bridge.lean) and [Certificate](lean/Isolated/Certificate.lean) modules specify what the automorphic applications assume. The global twist, transfers, analytic justification of pairing limits and saturation implications, and Sections 7–8 remain outside Lean. These are priorities for independent review.

## Reproducing the calculations

Use ordinary Python 3.9 or later with assertions enabled. There are no third-party Python dependencies. From the extracted directory run

    sh checks.sh

For comparison, checks.txt records the expected output. To verify the distributed files first, use a SHA-256 utility such as

    sha256sum -c SHA256SUMS

To rebuild the PDF, install a standard TeX Live distribution including pdfLaTeX, Latin Modern, AMS packages, booktabs, fancyhdr, microtype, hyperref and xcolor. Then run

    sh build.sh

The command runs the five Python checks and compiles isolated.tex three times. It writes isolated.pdf, leaving the distributed copy Isolated-symmetric-powers.pdf in place. TeX metadata can vary between rebuilds.

For the separate formal verification, install the pinned toolchain and Git dependencies as described in the [Lean README](lean/). Run the following in the lean directory.

    lake exe cache get
    lake build
    lake env python3 verify.py
    python3 check_identities.py

The last command checks the 145 identities independently with integer polynomial arithmetic. The Lean audit and build record are included in [build.log](lean/build.log) and [lake-build.log](lean/lake-build.log).

## Scope of the five paper checks

| File | Method and scope |
|---|---|
| check_table.py | Arithmetic in the integral quadratic ring generated by the golden ratio. Checks nine character rows, power maps, regular characters, four lift decompositions and seven Rankin–Selberg identities including the order-four discrepancy. |
| check_hermite.py | Integer polynomial identities through degree 120, low quadrature moments, and the explicit one-trace tests through degree 11. The general positivity proof uses a generating function. |
| check_diagonal.py | Compares interpolation with a separate eigenvalue calculation using the affine E8 recurrence. Certifies the all-degree residue argument and tests 324 mixed bidegrees. |
| check_two.py | Proves the coefficient bounds used above degree 767 in the two-trace lemma by twelve exact rational expansions. Tests every degree 5 through 767 by coprimality with the auxiliary polynomial modulo 65521. |
| check_direct.py | Independently uses the two original trace polynomials modulo 1000003 over the same finite range. It computes the interpolation remainder by monic division, bypassing the auxiliary equation. |

The modular checks are deterministic. Each excluded-root polynomial is monic and integral, so a nonconstant common factor over the rationals would have a monic integral representative still of positive degree after reduction. One coprimality certificate suffices in each degree.

The character and polynomial tests cannot check the cited global transfers, the restriction and packet argument, the convergence of analytic averages or the critical-line proof. Those steps are given in the manuscript for independent mathematical review.

