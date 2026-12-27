# Mixed trace comparisons through 45/64

Lean 4 companion to [Sharp trace comparisons on GL₂ with a dihedral member](../Trace-thresholds.pdf), v1.2.0. All names below are in the namespace `TraceComparison`.

Start with [Mixed.lean](TraceComparison/Mixed.lean). Its inductive predicate `Mixed.Fits` specifies the hypotheses separately for each branch. Theorem 1.1 in the paper uses arithmetic and analytic arguments to apply the model. Theorem 1.2 is outside this project. The auxiliary results `Local.classification` and `Rotated.infinite_order` in [Local.lean](TraceComparison/Local.lean) retain the earlier 7/10 cutoff. The extension of those corollaries to 45/64 appears in the paper only.

## What Lean proves

* For the explicit complex matrix pair on GL₂(F₃), the disagreement fraction is 27/48 = 9/16 for both traces and reciprocal Euler polynomials. Both representations have no invariant line. Their determinants coincide. The two strict magnitude comparisons have fractions 1/8 and 1/4.
* Twisting the dihedral matrix map by the order-eight character on a new cyclic factor gives a second explicit pair. Its traces disagree on 270 of 384 elements, or 45/64. The test uses the actual complex traces.
* For every instance of `Mixed.Fits c d`, the lower bound is 9/16. Through 45/64 the numerical spectrum consists of the family 11/16 − 3/(32n), including the limiting value 11/16, together with 9/16, 91/144, 193/288, 199/288, 89/128, 403/576 and 45/64. The open interval (403/576, 45/64) is excluded. Both endpoints occur in the model. The only parameter choices at 45/64 are linked (m,n) = (3,4) and (12,3).
* The analytic argument uses convergent weighted series, filter limits and a genuine liminf. The match proportions need not converge. The estimate `Gap.strict_generic` gives 45/64 + 1/576000 under the explicit cross-moment, character and partition hypotheses. The weaker estimate `Moments.generic` uses only the first two character moments and gives 7/10 + 1/2400.
* Given the frequencies of projective shape and matrix trace modulo three, `Transfer.untwisted` proves the weighted 9/16 limit. The twisted result uses joint frequencies with the cyclic coordinate. The frequency assumptions are on finite labels.

## Proof map

| File in TraceComparison/ | Entry points |
| --- | --- |
| Cubic.lean | `Cubic.full_image_of_cycles`, `psi3_mod_five`, `psi3_mod_seven`, `trace_rule`, `comparison_table` |
| ComplexPair.lean | `ComplexPair.D_mul`, `O_mul`, `D_no_invariant_line`, `O_no_invariant_line`, `trace_disagreement`, `euler_disagreement` |
| Twist.lean | `Twist.chi_add`, `twistedD_mul`, `slice_counts`, `disagreement_count`, `trace_disagreement` |
| Transfer.lean | `Transfer.Law`, `event`, `untwisted`, `twisted` |
| Projection.lean | `Projection.on_diagonal`, `expansion`, `quadratic_bound` |
| Moments.lean | `Moments.Mean`, `Orthogonal`, `projection`, `combine`, `generic`, `biquadratic` |
| Gap.lean | `Gap.certificate`, `squares`, `majorant`, `third`, `fourth_or_higher`, `strict_generic` |
| Projective.lean | `Projective.projective_table`, `sign_halving`, `sum_orders`, four total formulas |
| Counts.lean | `Counts.inert_values`, `sign_coefficients`, `sign_eq`, three upper bounds |
| Sign.lean | `Sign.classification`, `equality`, `secondSharp`, `rotatedEquality` for unrestricted integer parameters |
| Spectrum.lean | `Sign.spectrum_iff`, `finite_witness`, `first_four` |
| Endpoint.lean | `Sign.extended_table`, `through_endpoint`, `at_endpoint` |
| Mixed.lean | `Mixed.Fits`, `reduction`, `sharp`, `equality`, `endpoint`, `gap`, `classification`, `original_cutoff` |
| Local.lean | `Local.Input`, `Local.classification`, `Rotated.bound`, `Rotated.sharp` |
| Magnitudes.lean | `Magnitudes.weighted_markov`, `finite_bounds`, `infinite_bounds`, `finite_equality` |

## Arithmetic boundary

The general result is a conditional reduction. No Lean definition of an automorphic representation is required to state `Mixed.Fits`. In particular, its constructors do **not** prove that every automorphic pair admits one of the modeled presentations. That application requires the following additional work.

1. For the generic case, establish the weighted cross-moment limits and rotation distribution from the Rankin–Selberg argument, base change and symmetric powers. Identify the two samples with the actual sets of places and prove the mass partition, including the biquadratic change of presentation.
2. For the finite projective cases, identify the joint image and character fibres, prove how the sign pairing and determinant test apply, and justify the model frequencies by Chebotarev or character equidistribution. The sign model uses a linked cubic only if 3 divides m. The code uses n = 0 for infinite determinant order.
3. For the examples, relate the coefficient tests on the quartic to the Galois action on the 3-torsion of y² = x³ − x − 1. Establish the joint law with the extra twist, and connect the Artin representations to newforms. Finite model witnesses do not by themselves establish arithmetic realization at primes.
4. The two-dihedral classifications in §§7–10 of the paper and the full arithmetic–modular correspondence for the original cubic are outside this project.

## Reproduce

Use Lean and Lake through elan, Git, a POSIX shell and Python 3. The toolchain pins Lean 4.24.0. The dependency manifest pins mathlib v4.24.0 at f897ebcf72cd16f89ab4577d0c826cd14afaafc7 and its upstream dependencies. Run from this directory.

```sh
./check.sh
```

The first run needs network access and enough space for the toolchain and mathlib. The script downloads the relevant dependency cache, runs `lake build`, compiles `Audit.lean` and checks every printed axiom list. The checker accepts only `propext`, `Classical.choice` and `Quot.sound`. With dependencies already available, use `SKIP_CACHE=1 ./check.sh`. For a quick read of the saved reports, `python3 check_audit.py` validates the bundled transcript without running Lean.

The archived clean build used Lake's `--packages` option to point to local copies of the pinned dependencies. No project build products were carried into that copy. The files `build.log` and `axioms.txt` record that build and its audit. The release check verified the unchanged Lean sources and revalidated the archived transcript. The ordinary network bootstrap with Git was not exercised. The source archive omits third-party code and compiled objects. The parent directory’s SHA256SUMS covers these files.

All 223 public theorem declarations were audited. The proofs use no project axioms, proof holes or native decision procedures. The formal hypotheses described above are explicit parameters. Auditing axioms cannot establish the truth of an arithmetic hypothesis.
