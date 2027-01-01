# Verification record for v1.30.0

This release formalizes an explicit cubic family and proves reductions in arbitrary rank. [The theorem map](../RELEASE-MAP.md) distinguishes the two. The statements of [signed130 and subquotient130](../level23/bridge130/SignedFamily.lean) have no general automorphy hypothesis. The final proof terms use the checked class field theory route. [The general criterion](../level23/Level23/Rec130Conclusion.lean) requires a realization functor and [TraceMatch](../level23/Level23/Rec130Blocks.lean). Neither checking a file hash nor printing axioms can discharge such premises.

## What to inspect

| Evidence | What it covers |
|---|---|
| [Core module list](core.txt) | 689 files in `level23/Level23` and the separate `lineaB118.Extraction` module |
| [Core audit](core-audit.txt) · [search](index.html) · [CSV](declarations.csv) | 7,675 occurrences of named declarations across these 690 modules, including generated names. There are 7,661 distinct names. |
| [Combined kernel replay](kernel.txt) | 12,214 distinct constants including helpers. Fourteen recurring theorem declarations were compared structurally, including their proof terms, and merged. |
| [Final local extension](extension.txt) | 46 modules under the final aggregator. 386 named declarations and a kernel replay of 577 constants. These are included in the core counts. |
| [Final family applications](family.txt) | Four named declarations in RankFamily and SignedFamily. These require the external route and are outside the 690-module index. |
| [Numerical test summary](../NUMBERS.txt) | 18 historical programs. The [paper](../publication130/paper/examples.txt) and [guide](../publication130/guida/esempiguida.txt) have separate supplementary tests. |

### Why these counts differ

A module can contain definitions, generated theorems, private declarations and implementation details. [CoreAudit.lean](CoreAudit.lean) checks the axioms of safe theorems, definitions and opaque declarations before filtering private and internal names for display. It allows only `propext`, `Classical.choice` and `Quot.sound`. The table's occurrence count includes 5,711 theorem rows and 1,964 definition rows. No count in this table is a count of new mathematical theorems.

[KernelCheck.lean](KernelCheck.lean) reads public and private module data, gathers the imported library dependencies, checks that the listed project declarations are absent from the initial environment and replays the combined batch with Lean's kernel. It rejects local axioms and checks for direct placeholder dependencies. As in Lean's standard replay, unsafe and partial implementations are excluded. The sole exclusion here is `OMA.Mo131814.etaWork._unsafe_rec`, a compiler-generated recursive implementation. The safe [etaWork definition](../level23/Level23/Eta.lean) and its equations are covered. The replay shares Lean's kernel and the imported library environment. It is not an independent proof checker implementation.

## Repeating the additional controls

Use the [main reproduction guide](../REPRODUCE.md) first. Once the local build is available, the following verifies the audit and combined kernel report against the stored results. It also checks that the module list matches the files on disk. Run it beside `level23`.

~~~bash
python3 -B verification/check_core.py
~~~

For just the named-declaration audit, use `--audit-only`. The combined verification works on compiled artifacts. Source-to-artifact verification additionally requires a fresh build. The separate [direct compiler driver](build_core.py) reproduces the local compilation method used for the publication check. In a separate extraction with the pinned Mathlib package and compiled dependencies already provisioned, run the following from the root of the archive.

~~~bash
python3 -B reproduce.py check
(cd level23 && python3 -B ../verification/build_core.py 4)
python3 -B verification/check_core.py
~~~

The compiler driver requires an empty local output directory and compiles 690 mathematical modules plus 12 aggregators, including the original base. The legacy sources can produce linter or deprecation warnings. The ordinary driver also runs the stage-specific checks and handles the external steps. To regenerate just the HTML and CSV from a completed audit, use `python3 -B verification/build_index.py`.

## External proofs and boundaries

The external export checks use the pinned host libraries and compatibility declarations. The logs distinguish the number of constants read from the export, the selected closure, and declarations replayed. Reusing declarations already present in the host and reconstructing inductive declarations affect these counts. The checks concern the required theorems within that environment.

- [HeckeArtin](../level23/research/ReplayHA.lean) provides the requisite class field theory and separate analytic applications. The [class field adapter](../level23/private23/ClassTransfer.lean) discharges the intermediate transfer hypothesis used in the cubic construction.
- The [ERH application](../level23/erh/README.md) concerns zeros of the earlier level-23 example. It is separate from the construction of the weight-one family.
- The [OpenAI Math 389 inventory](../level23/bridge130/Check126.md) is a source comparison. No result from this inventory is used to discharge an automorphy premise. The project makes no claim to a proof of the general motivic correspondence.

Independent human review remains pending.

## Publication build

A fresh extraction of the frozen sources was built in an empty project output directory, using the existing pinned Lean and Mathlib installation. [The compilation record](source-build.txt) covers all 702 local modules and aggregators. The [compiler transcript](core-build.txt) contains 113 warning markers, including deprecation and linter messages in the historical sources. The named-declaration audit and the combined kernel replay on this fresh build matched the stored reports. See also the [earlier 222 axiom reports and numerical checks](earlier.txt) and the [short summary](SUMMARY.txt).

The offline integrity command also accepted the two pinned compressed files. Two negative tests on scratch copies confirmed that it rejected both a changed export manifest and an altered `SignedFamily.lean` file.

An additional pass had already rebuilt the 46 final modules and the two final applications on previously compiled dependencies, with warnings treated as errors for those modules. The initial combined replay used the existing local build of the frozen modules. Both runs gave the same kernel report. The counts overlap. Separate checks were run in stages. This record does not claim a single uninterrupted invocation of the convenience driver or a fresh build of Mathlib itself.

Both original compressed exports were decompressed and verified using the versioned adapters. [HeckeArtin](ha.txt) and the [historical ERH application](erh.txt) used the provisioned library and the previously checked project base. The [fresh linkage record](links.txt) uses the newly replayed HeckeArtin and compatibility objects, rebuilds the seven class field modules against the fresh project and runs the six family verification groups. It includes the concluding LeanChecker passes. Scratch directory names in the logs have been shortened to HA, ERH and BUILD.
