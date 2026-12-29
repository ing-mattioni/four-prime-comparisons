# The external proof and its application to the cubic field

The base project proves that every zero of the Mellin completion transfers to a zero in the **open** strip of the cubic Dedekind zeta function. [Full.lean](Full.lean) supplies the remaining theorem and applies it to the actual field.

| Lean result in Level23 | Meaning |
| --- | --- |
| `cubic_ERH` | Dedekind ERH specialized to the field defined by the cubic |
| `cubicZeta_critical_line` | Every zero of its continuation in the open critical strip has real part 1/2 |
| `completedL_critical_line` | Every zero of the completed eta series has real part 1/2 |
| `Artin.completed_critical_line` | Same conclusion with the two real Artin gamma factors |
| `etaL_zero_classification` | Every zero of the entire eta series is a simple zero at a nonpositive integer or lies on the critical line |

The proof of ERH is due to the authors of [openai/math, family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). The [challenge file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean#L95-L111) specifies the statement. Only the **solution** export provides proof terms. The two definitions in [CriticalLine.lean](../Level23/CriticalLine.lean) quantify over holomorphic continuations away from the pole. In particular no argument uses the default value of a divergent series in Lean.

## Reproduce

From the parent `level23` directory, first build and audit the base as described in [the main README](../README.md). Then run

```sh
python3 -B verify_erh.py
```

This step requires the official Lean 4.35.0 tools including `leanc`, `LeanExport` and `leanchecker`, Mathlib as pinned, Python 3.9+, `zstd` and `curl`. Allow several gigabytes of temporary space and time for two kernel passes. The export is about 174 MiB compressed and 1.31 GiB decompressed. The checker uses a fresh directory. It can also take a local copy of the compressed solution and retain the generated files in a previously nonexistent directory.

```sh
python3 -B verify_erh.py --export /path/to/solution.ndjson.zst --work /path/to/new-directory
```

The [MIT verification record](https://math.mit.edu/~drew/erh/#ExtendedRiemannHypothesis) links the [solution export](https://math.mit.edu/~drew/erh/exports/ExtendedRiemannHypothesis.solution.ndjson.zst). The pinned SHA-256 of the **decompressed** data is

```text
496f3f5c8d6c1e6eabbbbdccc66b1eeece90d519477a00db25fe74515adb46ea
```

## What is checked

The upstream sources use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Rebuilding that source tree is a separate task. This procedure ports the elaborated proof to Lean 4.35.0 with the project's own Mathlib.

1. [ReadAll.lean](ReadAll.lean) parses 137,358 entries with Lean's export reader. The temporary file `full.bin` stores expressions and is never imported as a module.
2. [ERHCompat.lean](ERHCompat.lean) recovers the signatures of two product-measure inequalities and one valuation lemma. Each is a Lean proof from the current library.
3. [Replay.lean](Replay.lean) starts with this adapter module and its Mathlib imports. It follows dependencies of `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, reuses host declarations when possible and gives the other declarations a prefix `ERH34`. The selection uses signatures and a short list of version differences. The old decidability recursor maps to `Decidable.falseTrueCases`. Every new declaration goes through the Lean kernel with checking enabled. In particular the adapters are checked at the exported types. The code rejects new axioms, unsafe declarations and partial definitions. The selected closure has 22,447 names. The kernel accepts 21,826 declaration submissions, which count an inductive family together with its generated constructors and recursors. It writes the resulting module only after successful replay.
4. [Full.lean](Full.lean) applies the ported theorem directly. Lean checks the match with our definition of ERH by definitional equality. The [six reports](audit.txt) cover that theorem and five applications. The checker rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
5. The official `leanchecker` replays the generated declarations from their imports. This is a second pass with the same kernel. It shares the usual trust in Lean and the imports. The procedure does not compare the proofs byte for byte with their earlier versions or certify the entire upstream repository.

The ZIP contains these scripts, the three adapter proofs and all level-23 sources. The public external proof terms and compiled dependencies are obtained separately. Independent human review is pending.
