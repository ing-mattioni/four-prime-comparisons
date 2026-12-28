# Isolated symmetric powers in a fourth-power fibre

**Version 0.2.0** · Lean 4.24.0 companion to [the preprint](../Isolated-symmetric-powers.pdf) in v1.4.0, dated 28 December 2026. See the [five-page proof guide](Isolated-powers-guide-v0.2.0.pdf). The files formalize the local spectral classification, the polynomial positivity and moment arguments, and conditional implications for lift sets and proposed lifts. Start in **Isolated/Optimal.lean** for the exact coefficient threshold, **Isolated/Upgrade.lean** for its family consequences, **Isolated/Spectral.lean** for explicit eigenvalues, **Isolated/Bridge.lean** for lift sets and **Isolated/Local.lean** for the uniform test on sums.

## Main results

For two determinant-one complex eigenvalue pairs with real traces x and z, suppose either x = z or xz = −1 and x² + z² = 3. The second case is called paired. The scalar b in the spectral statements is a common nonzero multiplier of the normalized eigenvalues. In degree m use b = b₀^(m mod 2) for the manuscript's central character square root b₀.

* `Parameter.local_spectrum` compares the actual symmetric-power list with an explicit candidate, including multiplicities. It assumes no equality of higher traces. The candidate uses nine lists in the order 1, D, A, C, U, M, B, D′, A′ from the paper. They are built by symmetric powers of degrees up to four and two tensor products. The affine E₈ recurrence determines how many copies of each to take.
* `Parameter.diagonal_spectrum` says exactly when the two lists agree at a diagonal place in degree m ≥ 5. The ratio of the two eigenvalues has order 1, 2 or 3, or it has order 4 and m belongs to E = {8, 9, 10, 16}. The paired case has order 5 and always passes. See `Parameter.paired_fifth` and `candidate_local`.
* `Parameter.spectral_trichotomy` proves that the degrees m ≥ 5 giving equality of spectra at all but finitely many places form the same set in both orientations. This set is empty, E, or all degrees m ≥ 5. The finite exceptional set may depend on m.
* `Bridge.classification` and `Bridge.isolated_lift` give the conditional higher-lift statements. Once both orientations satisfy the stated interfaces, one degree outside E in either higher-lift set forces the full set in both. `Parameter.lift_set` identifies such a set with the spectral set.
* `finite_test`, `finite_to_all` and `Euler.sum_euler` prove a uniform diagonal test for finite sums of common parity with arbitrary repetitions. It takes five positive powers in even parity and four in odd parity. Equality of the sums forces each term to pass, irrespective of how many terms are present. `mixedCriterion` applies this to the diagonal Clebsch–Gordan decomposition. In the middle case, the only passing positive indices with total at least five are (1,9) and (9,1).

All declaration names here have the prefix `Isolated.`.

## The sharp coefficient test

Write P(L) = ∏ (1 − αX) for a list L with entries α. Its constant coefficient is always one. For each fixed nonzero common scale, Lean proves the **minimum length of the initial segment** of nonconstant coefficients that decides equality between the symmetric-power list and its specified affine E₈ candidate, uniformly over all aligned local pairs.

| Symmetric degree m | Minimum number of coefficients | Examples |
| --- | ---: | --- |
| 0–4 | 0 | The lists already agree |
| 5–10 | 1 | 5, 6, 7, 8, 9, 10 |
| m ≥ 11 with m ≡ 5 modulo 12 | 1 | 17, 29, 41, 53 |
| Every remaining m ≥ 11 | 2 | 11, 12, 16, 18, 258 |

* `Parameter.optimal_prefix` proves that a length k works exactly when it is at least `Parameter.threshold m`. `Parameter.one_coefficient_iff` and `single_iff` specialize this to the linear coefficient and to the first trace.
* `Parameter.tempered_witness` constructs a diagonal determinant-one pair in each degree requiring two tests. Both entries have modulus one. Its trace is an algebraic integer with 0 < x² < 4. For this same pair, at **every** nonzero common scale, the first coefficients agree, the second coefficients differ and the spectra differ.
* `Euler.count` always selects at least one coefficient because `Certificate.extraction` uses the first trace for a proposed family. For all m ≥ 5 it equals the optimal local length. `Parameter.proposed` also requires the correct rank.
* This minimum is for initial segments and the prescribed local candidate. It leaves open tests using a selected higher coefficient. The counterexamples do not construct global automorphic pairs or establish a minimum for global comparisons. For arbitrary same-parity sums the separate four- and five-coefficient results are sufficient bounds.

### Proof of sufficiency

`two_iff_all` handles every degree. For m ≥ 5 the two matches force x² ∈ {0, 1, 4}, or x² = 2 and m ∈ {8, 9, 10, 16}. This proves the full local assertion of Lemma 6.2 in the 28 December draft. The new proof uses a different set of cutoffs.

1. `match_fixed_monic` proves that every diagonal first match in degree m ≥ 5 is a root of a single monic integral polynomial of degree m. A doubling identity yields the auxiliary equation `auxTwo`. For t = x² away from 0, 1, 4 choose a conjugate z with |z(z − 1)| ≥ 1.
2. In five cases, remove the known factors from the auxiliary equation. This leaves a monic cubic or quadratic in the signed leading coefficient of the interpolant. The leading term dominates from odd degree 67 and even degree 258. See `large_aux` and `Obstructions.even_ne`, `Obstructions.odd_ne`.
3. Direct factorizations and low-degree Bézout identities cover 5 through 16. The four generated files `FiniteOdd` and `FiniteEvenA/B/C` contain 145 further integer certificates covering 17, 19, …, 65 and 18, 20, …, 256. Lean proves the exactness of the radix check and verifies both the coefficient bounds and the equality by kernel reduction. The formal proof does not depend on a Python result or an external arithmetic oracle.

### Sharpness and the new infinite progression

At m = 12j + 5 the factorization `six_trace` and the asymmetric bound `even_trace_bounds` force a single match to have x² ∈ {0, 1, 4}. For all other degrees above ten, `odd_spurious`, `even_left_spurious` and `even_right_spurious` construct real roots of the discrepancy away from the allowed values. The proof uses the intermediate value theorem with polynomial sign computations in odd degree and specified angles in even degree.

The [four-page note](notes/Sharp-local-comparison.pdf) gives the argument and its cofinite consequences. Its [LaTeX source](notes/Sharp-local-comparison.tex) is included. The [full proof in Section 6](../sharp_local.tex) is part of the main manuscript. The note and manuscript locate the witnesses in the smaller range 0 < x² < 2 with x² ≠ 1.

### Family consequences

* `first_forces_ordinary_iff` shows that a linear match forces an ordinary diagonal place in exactly degrees 5–7 and the progression 5 modulo 12. Degrees 8, 9 and 10 admit the extra order-four case.
* `linear_all` assumes alignment and first-trace agreement with the explicit candidate outside finitely many places in one of these forcing degrees. It produces agreement at all positive powers in both orientations for **every** degree outside one common finite exceptional set.
* `finite_support` works in every degree m ≥ 5. From alignment and a single trace match with the candidate at almost all places it bounds the union of possible squared traces for both forms, off a finite set, by ⌈m/2⌉ + 2 algebraic integers in [0, 4].
* `Certificate.linear_candidate` recovers the first-trace hypothesis from the first Euler coefficient of an arbitrary proposed family under analytic extraction. `Certificate.linear_lifts` gives the conditional all-degree implication if matching candidates supply lifts. No finite sample of primes is asserted to suffice.


## Hypotheses and scope

The local results take determinant-one pairs as data. Existence for each real trace is proved in `Parameter.exists_pair`. The comparison deals with unordered spectra, so equality accounts for multiplicity. `Parameter.iff_perm` treats zero entries correctly when ranks agree.

The cofinite spectral theorem assumes aligned traces outside a finite set and a common nonzero multiplier there. It quantifies over an arbitrary place type. Without further hypotheses the set in that theorem concerns the explicit candidate only.

The abstract interface `Bridge.Inputs` is needed for each putative higher-lift set A. It includes the following assumptions.

1. A contains only degrees m ≥ 5.
2. Each degree in A gives `Bridge.Evidence`. For m = 2k + e this includes positive diagonal linear means through degree k + 2, quadrature through degree 4, compatibility with cofinite vanishing, and convergence of one rank pairing to r ≤ m + 1. Saturation of the bound must produce some parity-compatible row agreeing at all positive powers at almost every diagonal place.
3. A matching nonnegative integral row of the right parity and rank at almost every place suffices for membership in A.

Lean proves saturation, the higher moments and rigidity of the diagonal polynomial. The existence of such analytic means and the automorphic interpretation of the rows require independent arguments. `Masses.force` separately derives sign rigidity, two masses of 1/5, and the moment extension from specified initial moments, a separation principle, positivity, the cube and fourth identities and pairing data.

For a proposed family, `Certificate.extraction` requires first-trace agreement at almost all places to supply parity-compatible coefficients with the data in `Certificate.Data`. Those data include rank and constituent pairing limits, atom masses and the low moments. If saturation holds the row must represent the proposed family. Lean proves saturation and uniquely recovers the actual coefficients of this row. The automorphic extraction step remains an assumption.

The project does not construct the global twist in §2, the transfers or Rankin–Selberg input. It does not formalize the critical-line or real-zero arguments in §§7–8 or prove that the four-degree case occurs. A full expert review and a priority assessment are pending.

## Reproduce the checks

Install the toolchain named in `lean-toolchain` using elan. The committed manifest pins Mathlib v4.24.0 and its dependencies. Run these commands in the extracted project.

```sh
lake exe cache get
lake build
lake env lean Examples.lean
lake env lean Audit.lean
```

For a fresh build of every project module in a temporary directory, with warnings treated as errors and the audit checked automatically, run the following command after obtaining the Mathlib cache.

```sh
lake env python3 verify.py
```

The verification driver uses only the Python standard library. It invokes Lean on the source modules in dependency order and checks `Examples.lean`. It matches the public theorem list in `Audit.lean` against the source declarations and rejects any reported axiom outside `propext`, `Classical.choice`, and `Quot.sound`. Private proof dependencies are included transitively in the audit. `build.log` records the clean compiler run against cached dependencies. No generated project oleans are distributed.

For a separate arithmetic check, run `python3 check_identities.py`. This standard-library script reads all 145 witnesses from the Lean source. It computes the symmetric trace from the binomial formula, interpolates from the values at the nodes, and multiplies integer polynomials coefficient by coefficient. It runs independently of the Lean radix encoding and the SymPy generator. See `identities.log` for the result.

The optional generator `finite_gen.py` was run with SymPy 1.14.0. Running it from the project root regenerates the four certificate files in place.

To inspect the principal statements interactively, put the following lines in a file at the project root and open it in a Lean editor after the build.

```lean
import Isolated
open Isolated
#check Parameter.optimal_prefix
#check Parameter.tempered_witness
#check first_forces_ordinary_iff
#check linear_all
#check finite_support
#check Certificate.linear_lifts
#check Parameter.local_spectrum
#check Parameter.first_insufficient
#check Parameter.spectral_trichotomy
#check finite_test
#check Bridge.classification
#check Bridge.isolated_lift
#check Parameter.proposed
#print Bridge.Inputs
#print Certificate.extraction
#print axioms Parameter.spectral_trichotomy
```

## Tested examples and build record

`Examples.lean` checks ten examples, including the three possible outcomes for constant diagonal traces 2, √2, and √3 on the place set ℕ. In particular it constructs a spectral family with the middle set E. These are abstract families of eigenvalues. The examples also distinguish mixed indices (1,9) and (2,8) and specialize the conditional isolated-lift theorem at degree 11.

The project has 50 source modules under `Isolated/`. Both the independent direct compiler run and the Lake build passed, with warnings treated as errors. The test environment used local source copies of the dependencies pinned in the manifest, with Lake's `--packages` option pointing to those copies. The distributed project uses standard Git dependencies. The file `lake-build.log` combines the staged builds through the final Support import. See that log and the final line of `build.log` for the checks. The audit covers 247 named public theorems. There are no proof placeholders or project axioms.

To check the contents of the unpacked source archive, run `sha256sum -c SHA256SUMS` before making any changes.

## Source map

| Modules | Role |
| --- | --- |
| Basic, Power, Small | Trace recurrences, interpolation, special orders and sign inequalities |
| Probe, Local | Nonnegative polynomial tests and the result for all same-parity sums |
| Mixed, Places, Candidate | Clebsch–Gordan, cofinite criteria and paired traces |
| Fusion, Orthogonal | Nonnegative integral recurrence, parity, rank and exact character recovery |
| Hermite, Rank, Masses | Formal power series, rank saturation, sign and diagonal quadrature |
| Double, Bezout | One- and two-trace tests, degree-11 witness, and low-degree certificates |
| Integral, Conjugate, Obstructions, Factors, Normalize, ObstructionNorm, Large | Integrality, conjugate bounds and the all-degree exclusion above the cutoffs |
| FiniteBase, FiniteEval, FiniteSound, FiniteOdd, FiniteEvenA/B/C, Finite, Two | Exact integer certificates and all-degree sufficiency |
| Envelope, SingleFive, Arc, EvenLeft, EvenRight, OddSpurious | One-trace sufficiency in the progression and all complementary witnesses |
| Prefix, Optimal, Upgrade, Support | Local minimum, sharpness, cofinite implications and finite support |
| Euler, Perm | Newton identities and recovery of the eigenvalue multiset |
| Parameter, Order, Tensor, Realization | Complex pairs, ratio order and concrete lists for the nine constituents |
| Bridge, Certificate, Spectral | Conditional statements and the final eigenvalue theorems |

Claudio Mattioni proposed the original cubic comparison and directed the project. OpenAI Codex developed the mathematical arguments, Lean implementation, documentation and tests. The Lean project is a research companion to the draft.
