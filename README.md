# Frobenius comparisons and prime tests

**Research drafts · Artin–Tate v1.30.0 · [ing-mattioni](https://github.com/ing-mattioni)**

How often can distinct automorphic forms have the same trace at a prime? How many coefficients determine a form, even when some entries are wrong? The papers here study these questions and related comparisons at levels 23 and 25.

These are research drafts. Independent mathematical review is pending and priority is unconfirmed. Claudio Mattioni proposed the original cubic comparison and directed the project. OpenAI Codex developed the mathematical arguments, exposition, programs, checks and Lean companions.

## Artin–Tate reciprocity for a family of cubics in Lean

**v1.30.0** · [English preprint](publication130/paper/Artin-Tate-v1.30.0.pdf) · [Guida italiana](publication130/guida/Guida-v1.30.0.pdf) · [Release overview](ARTIN-TATE.md) · [Results and hypotheses](RELEASE-MAP.md) · [Rebuild the proofs](REPRODUCE.md) · [Verification record](verification/REPORT.md)

For every positive odd integer $m$, the cubic $x^3-x-m$ yields a weight-one theta form and an irreducible unitary representation. The [final theorems](level23/bridge130/SignedFamily.lean) identify a unique integer exponent and one of three finite types for each simple regular object, and recover the degree and finite action on simple graded subquotients.

The family uses a replayed class field theory result from OpenAI Math 384. The [arbitrary-rank criteria](level23/Level23/Rec130Conclusion.lean) retain explicit realization and comparison hypotheses. The comparison with Math 389 is a source inventory. See the [Italian overview](LEGGIMI.md), [credits](publication130/CREDITS.md) and [local audit index](verification/index.html). Download the archive and open the HTML file locally to search it.

## Counting roots of x³ − x − 1 with a weight-one eta product in Lean

**v1.9.0** · [24-page preprint](level23/paper/Cubic-level-23.pdf) · [LaTeX](level23/paper/Cubic-level-23.tex) · [Proofs and verification scripts](level23/Cubic-level-23-v1.9.0.zip) · [Reproduce the checks](level23/paper/)

[Guida divulgativa italiana di 14 pagine](level23/guida/Cubica-e-reciprocita.pdf) · [Sorgenti ed esempi](level23/guida/) · [Registri di verifica](level23/verifica/) · [Release v1.9.0](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.9.0)

Let $a_n$ denote the coefficients of $\eta(z)\eta(23z)$. The [prime comparison](level23/Level23/AllPrimes.lean) gives $a_p$ as the number of distinct roots of $x^3-x-1$ modulo $p$ minus one. The [formula for every positive index](level23/Level23/AllPositive.lean) uses just the prime factorization and these root counts. The [Artin representation](level23/Level23/Absolute.lean) is continuous and irreducible, with image of order six. Lean [computes the Frobenius determinants](level23/Level23/Artin.lean) on inertia invariants at every finite prime, including the fixed line at 23.

In the cubic field $E=\mathbb Q[t]/(t^3-t-1)$ the [number of ideals of norm $n$](level23/Level23/IdealCount.lean) equals $\sum_{d\mid n}a_d$ for every $n\ge 1$. The [sharp divisor bound](level23/Level23/DivisorBound.lean) and [Dedekind zeta factorization](level23/Level23/DedekindZeta.lean) give $\zeta_E(s)=\zeta(s)\sum_{n\ge1}a_n n^{-s}$ for $\Re s>1$. An [independent lattice computation](level23/paper/ideals.txt) checks 201 norms.

The [Artin Euler product](level23/Level23/ArtinL.lean) for this representation has a unique entire continuation $L(s)$. Its [Mellin completion](level23/Level23/FunctionalEquation.lean) satisfies $\Lambda(1-s)=\Lambda(s)$ on the whole plane. Lean proves [meromorphic continuation of the cubic zeta function](level23/Level23/CubicContinuation.lean), identifies $L(1)$ with its residue and locates the [simple trivial zeros of $L$](level23/Level23/ZeroLocation.lean) at all nonpositive integers.

The [boundary argument](level23/Level23/CubicBoundary.lean) places all zeros of $\Lambda$ in the open critical strip. [Applying the external ERH theorem](level23/erh/Full.lean) of the authors of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) places them on $\Re s=1/2$. This uses [a separate replay of the public proof terms](level23/erh/).

The [base audit](level23/audit.txt) covers 222 declarations and the [second audit](level23/erh/audit.txt) covers the imported theorem and five applications. A [separate computation](level23/paper/indices.txt) checked all one million positive indices through $10^6$ without discrepancy. See the [proof guide](level23/), [earlier v1.8.0 release](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.8.0) and [standalone Left to Solve Wiki contributions](left-to-solve/).

## Testing a symmetric power with a single Euler coefficient

[New research draft](isolated/selected/Single-coefficient.pdf) · [Proof and exact checks](isolated/selected/) · [Open question](isolated/selected/question.md)

We classify the degrees where the quadratic Euler coefficient alone forces equality. Degree 12 works. In degree 16 every individual coefficient can give a false match. Among even degrees, the quadratic test succeeds for the last time at 408. These results concern the prescribed local candidate.

## Isolated symmetric power lifts in a fourth-power fibre

**v1.4.0** · [Paper](isolated/Isolated-symmetric-powers.pdf) · [Local theorem](isolated/lean/notes/Sharp-local-comparison.pdf) · [Lean guide](isolated/lean/Isolated-powers-guide-v0.2.0.pdf) · [Lean 4 proofs](isolated/lean/) · [LaTeX](isolated/isolated.tex) · [Reproduction guide](isolated/) · [Standalone archive](isolated/Isolated-symmetric-powers-v1.4.0.zip)

How much local information determines a symmetric power? Theorem 6.3 gives the **exact number of initial nonconstant Euler coefficients** needed for comparison with the prescribed candidate over all aligned local pairs. For degrees m ≥ 5, one coefficient suffices exactly in degrees 5–10 and in the progression m ≡ 5 modulo 12. Every other degree requires two. For instance, degrees 16, 17 and 18 require two, one and two, respectively. Lean verifies the local result, including tempered examples showing why the second coefficient can be necessary.

The paper studies two unitary cuspidal GL₂ representations over a number field in different twist classes with the same cuspidal normalized fourth symmetric power. It proposes that their sets of higher lift degrees coincide and are either empty, **{8, 9, 10, 16}**, or all degrees from five onwards. Whether the four-degree case actually occurs remains open. The proposed lift test uses almost all primes.

The [formalization](isolated/lean/Isolated/Optimal.lean) treats the local comparison for every degree. The global twist, automorphic transfers, analytic inputs to the lift criterion and the arguments about zeros remain outside Lean. The local note and proof guide accompany the paper.

## Hecke Eigenvalue Agreement and an Icosahedral Companion Theorem on GL₂

**v1.3.0** · [Paper](agreement/Hecke-agreement.pdf) · [LaTeX](agreement/Hecke-agreement.tex) · [Lean 4 proofs](agreement/lean/) · [Reproduction guide](agreement/) · [Standalone archive](agreement/Hecke-agreement-v1.3.0.zip)

For two non-dihedral unitary cuspidal GL₂ representations over a number field, unrelated by twisting, Theorem 1.1 proposes that upper natural density of trace agreement at least one half forces a density of **3/5** or **17/32**. Otherwise it gives an upper bound of **4917/10000**. Walji gave examples attaining both exceptional values. The paper addresses the classification and the gap.

Theorem 9.1 starts with a single form whose symmetric fourth power is cuspidal. It proposes a construction of a unique normalized icosahedral companion from an automorphic noncuspidal sixth power without assuming automorphy of the fifth. The result concerns automorphic representations and does not construct an Artin representation.

Lean verifies the signed-trace inequality under stated moment assumptions, the coefficient checks for the absolute-value bound, local identities and a finite character calculation. The passage to prime densities and the construction of the global companion remain arguments in the paper.

## Sharp trace comparisons on GL₂ with a dihedral member

**v1.2.0** · [Paper](thresholds/Trace-thresholds.pdf) · [LaTeX](thresholds/Trace-thresholds.tex) · [Lean 4 proofs](thresholds/lean/) · [Reproduction guide](thresholds/) · [Standalone archive](thresholds/Trace-comparisons-v1.2.0.zip)

For a pair with exactly one dihedral member, the paper proposes a sharp lower bound of **9/16** for the lower Dirichlet density of unequal traces. It classifies the values through **45/64**, including a gap between **403/576** and **45/64**. Sections 6 and 6.1 give concrete examples from the 3-torsion of the curve y² = x³ − x − 1 and an order-eight twist modulo 73. Theorem 1.2 extends the earlier classification below 1/4 to all pairs below 1/3 and to pairs unrelated by twisting below 2/5.

The Lean companion proves exact matrix counts and the classification under explicit model hypotheses. The analytic and arithmetic arguments connecting automorphic representations to these models are in the paper. The full automorphic theorems and the five earlier manuscripts remain outside the formalization.

## Trace disagreement and simultaneous prime tests

| Paper | Proposed result | Files |
| --- | --- | --- |
| The trace disagreement spectrum below one quarter on GL₂ | For distinct unitary cuspidal representations over a number field, the only lower Dirichlet densities of trace disagreement below 1/4 are (n−1)/(4n) for integers n ≥ 2. Only 2/9 occurs for pairs unrelated by twisting. | [PDF](spectrum/Trace-disagreement.pdf) · [LaTeX](spectrum/Trace-disagreement.tex) |
| Counting simultaneous prime tests in weight one | A classification of when the generating function for failed tests is rational, with exact distance laws and optimal error-correcting lists at powers of 23. | [PDF](spectrum/Prime-test-densities.pdf) · [LaTeX](spectrum/Prime-test-densities.tex) |

For a concrete example, see §10 of the second paper. Among normalized holomorphic weight-one cusp newforms of 23-power level, the coefficients at **2, 3 and 13** identify any form uniquely even if one entry is wrong. If every prime must fail on its own to identify the form attached to x³ − x − 1, the five primes **47, 71, 139, 487 and 541** still suffice for the entire family with one error. These are uniqueness statements for exact coefficients. The papers use established arithmetic–modular correspondences.

[Reading guide and reproduction instructions](spectrum/README.md) · [Standalone archive of both papers and all ten checks](spectrum/Trace-and-prime-tests.zip) · [Recorded output](spectrum/checks.txt)

From the repository root, with Python 3.10 or later and assertions enabled, run

```sh
sha256sum -c SHA256SUMS
cd spectrum
python3 distance23.py --errors 1
python3 distance23.py --errors 1 --blind
sh check.sh > fresh.txt
diff -u checks.txt fresh.txt
```

The program computes minimum distances and chooses prime lists. The ten checks test finite instances of the arguments. To rebuild both papers with pdfLaTeX, run `sh build.sh` inside `spectrum/`.

## Four-prime comparisons at levels 23 and 25

The [v1.0.0 release](https://github.com/ing-mattioni/four-prime-comparisons/releases/tag/v1.0.0) preserves the initial three-paper collection. For the following papers, use the repository root as the working directory.

| Paper | Main result | Files |
| --- | --- | --- |
| The 2-adic image of J₀(23) and the collision factor 23/9 | An explicit mod-4 description of the image, a formula for the Hecke trace and the local limit **23/9** | [PDF](J0-23-image.pdf) · [LaTeX](J0-23-image.tex) |
| The joint arithmetic factor for collision primes of J₀(23) | Common division fields and a bound of **4.025838 to 4.025848** for the arithmetic factor | [PDF](J0-23-joint-factors.pdf) · [LaTeX](J0-23-joint-factors.tex) |
| Four primes at level 25 and a pair of elliptic pencils | A four-prime comparison with the weight-four modular form **25.4.a.a** | [PDF](Four-primes-level-25.pdf) · [LaTeX](Four-primes-level-25.tex) |

At level 23, the proof uses the splitting field of X³ − X − 1 and the primes 3, 5, 7 and 13. Formula (4) and Corollary 3.3 give the link between quadratic residue tests and Hecke traces. The joint calculation concerns divisibility densities. The prime-counting asymptotic for exact collisions remains open.

At level 25, the residual cubic has discriminant −200. Theorem 2.1 gives a four-prime test for representations unramified outside 2 and 5 under the stated determinant and odd-trace conditions. Theorem 3.1 applies it to the two elliptic pencils. The geometric and modular traces at 3, 7, 11 and 13 are −7, −6, −43 and 28, respectively.

### Reproduce the original seven checks

Use Python 3.10 or later with the standard library, from this directory. Run without optimization so assertions are active.

    python3 run_checks.py
    python3 run_checks.py --full

The quick mode uses reduced bounds for the secondary computations. The full command reproduces the transcript in [checks-full.txt](checks-full.txt). It compares all 68 good primes below 350 for the two pencils and all 9,590 good primes up to 100,000 for the cubics and theta expansion at level 23. It also computes an outward-rounded interval for the arithmetic product using every prime up to one million.

| File | What it checks |
| --- | --- |
| [criterion25.py](criterion25.py) | Cubic discriminant, residue rows, trace decomposition, sign coboundary |
| [trace25.py](trace25.py) | Two elliptic character sums, boundary correction, eta products, Hecke matrix and coefficients |
| [kummer23check.py](kummer23check.py) | Residue embeddings and Kummer rank, including the annihilator of the two rows at 13 |
| [image23check.py](image23check.py) | Hecke traces, matrix layers, counts through modulus 8, determinant classes, counts by an independent method in the identity class through modulus 32 |
| [trace23.py](trace23.py) | The two coordinates modulo 4 compared with Euler pentagonal and theta expansions |
| [check11.py](check11.py) | Split prime 11, determinant and transvection arithmetic, layer spans and counting |
| [joint23check.py](joint23check.py) | Orders at 23, ramified arithmetic at 5 and joint factors with rational interval bounds |

On systems with GNU Coreutils, run `sha256sum -c SHA256SUMS` from the repository root to verify the published files.

The programs verify the computations appearing in the arguments. They cannot certify mathematical inputs such as Eichler–Shimura, the cohomology comparison and specialization, residual-image theorems, class field theory, or the proofs of the infinite lifting and density statements. The [level-23 development](level23/) verifies selected inputs to the first paper. The full arguments of these three papers remain outside Lean.

### Rebuild the three original papers

With a standard TeX Live installation including pdfLaTeX, mathpazo, amsmath, microtype, hyperref and fancyhdr, run the following command in this directory.

    sh build.sh Four-primes-level-25 J0-23-image J0-23-joint-factors

The new PDFs are written to output/pdf. The included PDF copies are in this directory. The common style is research.sty. The included sources geometry25.tex, geometry25.bibitems.tex, refs23.tex, eleven.tex and eleven.refs are required by the three main files.

### Review and provenance

The first reference for the 2-adic question is [Jesús Vilela Jato, Collision primes of J0(23), §6(1)](https://hexagonmath.org/pdf/2611.00935v1). The [pinned repository](https://github.com/Dojo-1/J0-23-collision-primes/tree/b827908b5d8c9c3036d4a96b91747bf8fbc6c49f) credits R14c with the three-cycle congruence and R14d with the 3-adic result. Both are prior work. The level-25 paper discusses [Kapustka, Theorem 2.7](https://arxiv.org/abs/0802.3763), whose hypotheses exclude the unmatched I6 fibre considered here. This exclusion alone does not establish priority.

For independent review the most useful places to start are the Kummer formula (4), the scalar-residue Haar count, the common-field analysis at 11 and 23, and the geometric specialization and Gysin arguments at level 25.
