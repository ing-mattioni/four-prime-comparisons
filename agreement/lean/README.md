# Finite certificates and local trace identities

Companion to [Hecke Eigenvalue Agreement and an Icosahedral Companion Theorem on GL₂](../Hecke-agreement.pdf), v1.3.0. The four files are standalone Lean 4.24.0 developments. They import only Init or Std. No Mathlib checkout is required.

```sh
sh check.sh
```

The script selects the directory containing [lean-toolchain](lean-toolchain), prints the version, checks every file with warnings treated as errors and prints the axiom dependencies of the 47 public theorems. With elan, the pinned toolchain must be installed or available for download. With a standalone installation, put the matching Lean binary on PATH. The [recorded run](axioms.txt) used Linux x86-64. Sixteen public theorems use no axioms. The other 31 use only standard Lean axioms (propositional extensionality, classical choice and quotient soundness). No proof uses an admission or native decision procedure.

| File | Main statements | Scope |
| --- | --- | --- |
| [Trace.lean](Trace.lean) | `Hecke.Trace.originalMajorant`, `empiricalBound`, `agreementBound` | Section 3.3. Leading principal minors and weighted sums of squares, the majorant on the diagonal and off it, and an inequality for any positive linear mean. The bound 10000 times the agreement mean ≤ 4917 uses an explicit moment table. The empirical inequality permits use of the actual moments before taking limits. |
| [Quadrant.lean](Quadrant.lean) | `Quadrant.mean`, `entryCount`, `nonnegative` | Section 4. Starting from the polynomial and interval endpoints, kernel reduction checks all 1,400 transformed integer coefficients and the moment evaluation 324. The interpretation of the substitutions on the real quadrant is in the paper. |
| [Companion.lean](Companion.lean) | `Companion.exterior_square`, `local_classification`, `local_converse` | Sections 9.2–9.4. Formal fifth-power identities, twice the exterior-square factorization, and the two directions of the local classification. The classification uses the displayed trace identities and a zero-product hypothesis. |
| [Characters.lean](Characters.lean) | `Icosahedral.orthogonality`, `agreement`, `distribution`, `powerClosure` | Section 9.4. The nine trace pairs and class sizes are inputs. Exact arithmetic in ℤ[φ] checks all 81 inner products, 72/120 trace agreement, the five joint masses, moments, parities and closure under every nonnegative power. |

These proofs do not establish the analytic prime averages, the Galois realizations, the existence of automorphic lifts or the global companion theorem. See the [reading guide](../README.md) for the corresponding arguments and references.
