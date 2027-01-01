# Rebuilding the v1.30.0 Lean proofs

Start with a fresh extraction. Run the following commands **beside** the `level23/` directory, where [reproduce.py](reproduce.py) lives. The commands work with either source distribution. Keep the historical manifests and files unchanged, including the PDFs and the Lake package version. [lakefile.toml](level23/lakefile.toml) still says 1.9.0 because the original base is part of the evidence. The extension chain ends in [bridge130](level23/bridge130/README.md).

## Choose a check

| Command | Scope |
|---|---|
| `python3 -B reproduce.py check` | Offline integrity check of all twelve source manifests and their 917 listed files, plus the compressed exports when supplied. |
| `python3 -B reproduce.py numbers` | Integrity and all 18 numerical programs, without Lean or downloads. |
| `python3 -B reproduce.py local` | Base, eleven native extension groups, numerical checks, axiom audits and the kernel replays provided by those groups. The final family applications need the next step. |
| `python3 -B reproduce.py family` | Everything in `local` plus HeckeArtin, the class field theory modules and all six groups of family applications through `SignedFamily`. |
| `python3 -B reproduce.py all` | Everything in `family` plus the separate historical ERH verification and its level-23 applications. |

Each mode stops at the first failed command. For a full rebuild on Linux, open Bash in the extracted directory and save a log outside the sources.

```bash
set -eo pipefail
python3 -B reproduce.py check
python3 -B reproduce.py all --jobs 2 2>&1 | tee ../rebuild-v1.30.0.log
```

If you have already passed `local` in the same extraction, run `python3 -B reproduce.py external` for the HeckeArtin and family stages only, then `python3 -B reproduce.py erh` for the ERH stage alone. These two entry points require the existing local build. They assume that the local objects are trusted. A fresh extraction and `all` avoid that assumption about prior project builds.

## Environment

- Use Python 3.10 or later with its standard library, UTF-8 and assertions enabled. Use a case-sensitive filesystem. No Python packages or TeX installation are needed for the proof checks.
- For Lean, install Git and [Elan](https://lean-lang.org/install/) or the official Lean 4.35.0 release with Lake on the executable search path. The [toolchain](level23/lean-toolchain) and [manifest](level23/lake-manifest.json) pin Lean and the package revisions, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Avoid `lake update`. The first run needs network access to the pinned dependencies and the Mathlib cache unless they have been provisioned locally. `--no-cache` omits the explicit `lake exe cache get` step. Lake may still fetch dependencies.
- For the external stages, install `zstd`, the native C build tools and the full Lean distribution, including `leanc`, the `LeanExport` library and `leanchecker`. The scripts compile and run small native programs. Use an executable scratch filesystem. Set `TMPDIR` to a large writable volume if needed. Allow several GB of temporary space for each replay, in addition to the toolchain, Mathlib and project build products. The default uses temporary directories and releases the family scratch space before the separate ERH run. With `--work /path/to/new-directory` the external objects are kept for inspection. Use a fresh path for each run.
- The driver defaults to two concurrent extension builds. Lower this to `--jobs 1` under memory pressure. Lake, the export programs and the kernel checks have their own concurrency settings. Do not start simultaneous rebuilds in one source tree.

## What runs, in order

1. **Integrity.** The driver checks a pinned digest of the ordered list of manifest hashes, then each path and digest in those manifests. This checks the listed files. Use the distribution's separate checksum list for the archives, driver, paper and other release materials. A digest only identifies bytes relative to a trusted reference.
2. **Base.** In `level23/`, the driver selects the pinned Lean environment, requests the Mathlib cache, runs `lake build` and then [verify_release.py](level23/verify_release.py). The latter checks 222 axiom reports and seven numerical programs. The earlier base is only the first stage of a complete rebuild.
3. **Local extensions.** The driver runs `verify.py` in each directory below, except for `private23`, which uses `verify_native.py`. Each command is started from `level23/`, for example `python3 -B bridge130/verify.py --jobs 2`. The corresponding `modules.txt` lists the mathematical modules. The counts omit the top-level aggregators.

| Versions | Directory | Modules |
|---|---|---:|
| 1.10–1.12 | [research](level23/research/modules.txt) | 40 |
| 1.13 | [private23](level23/private23/modules.txt) | 51 |
| 1.14–1.16 | [unitary23](level23/unitary23/modules.txt) | 102 |
| 1.17 | [principal23](level23/principal23/modules.txt) | 50 |
| 1.18 | [hzero23](level23/hzero23/modules.txt) | 26 |
| 1.19 | [family119](level23/family119/modules.txt) | 91 |
| 1.20 | [uniform120](level23/uniform120/modules.txt) | 54 |
| 1.21 | [geometric121](level23/geometric121/modules.txt) | 36 |
| 1.22 | [splitting122](level23/splitting122/modules.txt) | 63 |
| 1.23–1.25 | [atlas125](level23/atlas125/modules.txt) | 57 |
| 1.26–1.30 | [bridge130](level23/bridge130/modules.txt) | 46 |

4. **HeckeArtin and class field theory.** [private23/verify_cft.py](level23/private23/verify_cft.py) calls [research/verify_ha.py](level23/research/verify_ha.py) in a new directory. That procedure reads the proof export, reconstructs the needed declarations with the host Mathlib and proved compatibility lemmas, checks ten axiom reports and invokes `leanchecker`. The caller builds and checks the [seven class field theory modules](level23/private23/cft.txt) in the same directory.
5. **Family applications.** The driver invokes `verify_external.py` in `family119`, `uniform120`, `geometric121`, `splitting122`, `atlas125` and `bridge130`. It retains the successive objects required as inputs. The last three groups each use the class field theory, family, uniform and geometric directories. They do not require one another's external outputs. These checks cover [RankFamily](level23/bridge130/RankFamily.lean) and [SignedFamily](level23/bridge130/SignedFamily.lean), which the local aggregator alone does not import.
6. **Independent historical branch.** [verify_erh.py](level23/verify_erh.py) builds a separate replay of the Extended Riemann Hypothesis export, then checks [the theorem and five level-23 applications](level23/erh/README.md). This branch is unnecessary for the cubic Artin–Tate result.

## External proof terms

The two solution exports originate in [OpenAI Math, family 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) and are distributed through the [MIT verification record](https://math.mit.edu/~drew/erh/). If the directory `exports/` is absent, the external verifiers use `curl` to fetch the required files from MIT. Alternatively, place the pinned files beside one another and pass `--exports /path/to/exports`. A supplied directory must contain the files needed for the selected run. The driver also verifies both files whenever their joint `SHA256SUMS` manifest is present.

The driver pins the compressed copies supplied locally. In both paths the original verification scripts check the following SHA-256 values **after decompression**, before interpreting proof terms.

| Solution export | Decompressed SHA-256 |
|---|---|
| [HeckeArtin](https://math.mit.edu/~drew/erh/exports/HeckeArtin.solution.ndjson.zst) | `65330f4a561f611b2ae694fea647bb7bf1b84dab7fa06468d1b3395bf4acb100` |
| [ExtendedRiemannHypothesis](https://math.mit.edu/~drew/erh/exports/ExtendedRiemannHypothesis.solution.ndjson.zst) | `496f3f5c8d6c1e6eabbbbdccc66b1eeece90d519477a00db25fe74515adb46ea` |

## Interpreting the outcome

A successful `all` run ends with `Requested v1.30.0 checks passed (all).` Check the preceding log against the frozen records. In the last extension the [local audit](level23/bridge130/audit.txt) records 386 named declarations across 46 modules. The [kernel replay](level23/bridge130/replay.txt) covers 577 distinct constants including helpers. The [external audit](level23/bridge130/audit_external.txt) reports four further named declarations in two modules. The replay overlaps the local audit. Adding their counts would double-count declarations.

The permitted axioms in the reports are `propext`, `Classical.choice` and `Quot.sound`. An explicit premise is part of a theorem's type. Such a premise does not appear in an axiom report. In particular the [arbitrary-rank reduction](level23/bridge130/Rank127.md) retains its input hypotheses. Replaying a theorem with the standard Lean kernel shares the original kernel's trust assumptions. The two export replays check selected dependency closures in the pinned host environment. They do not verify all upstream sources.

The [OpenAI Math 389 inventory](level23/bridge130/Check126.md) and [gln source study](level23/lineaB118/README.md) are separate, optional source comparisons. Their instructions and reference results are archived. The local v1.18 checks include a projected, conditional argument using explicit premises. No mode of this driver claims a native verification of either external project. Numerical tests provide additional evidence for examples and conventions. They cannot establish a universal theorem.
