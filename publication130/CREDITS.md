# Contributions and source terms

Claudio Mattioni proposed the original comparison for the cubic of discriminant −23 after reading [John Baez](https://johncarlosbaez.wordpress.com/2026/12/25/post-millennium-problem-1/), chose the research direction and directed the project. OpenAI Codex developed the additional arguments, Lean formalizations, verification software, examples and exposition using the credited material. Codex is identified as the AI tool. Independent human mathematical review is pending.

## Attribution retained in the code

- [Earlier notice](../level23/NOTICE), [license text](../level23/LICENSE) and [project credits](../level23/README.md). The [Left to Solve contributions](https://github.com/lefttosolve2/open-math-agents/tree/a74eded11052131fba9681aeb9f07fbc0541e908) adapted in the level-23 project retain their original attribution. The [theta source](../level23/Level23/Theta.lean) credits @romechenko, @Pirat91 and @chenyangsu. The [eta source](../level23/Level23/Eta.lean) credits @evnsnclr. The [cubic source](../level23/Level23/Cubic.lean) credits @Kay0k1 and @xor2k.
- The [boundary argument](../level23/Level23/CubicBoundary.lean) adapts work of Michael Stoll and David Loeffler. The ERH definitions preserve attribution to the Formal Conjectures authors. The new [combined replay](../verification/KernelCheck.lean) builds on the project's batch checker adapted from LeanChecker by Kim Morrison. The original source headers and applicable Apache 2.0 notices are retained.
- Lean 4, Mathlib and the other upstream libraries are used at their pinned versions. Their original terms apply. Details are in the [Lake manifest](../level23/lake-manifest.json).
- Two proof exports from [OpenAI Math 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) are sourced through [Andrew V. Sutherland's MIT archive](https://math.mit.edu/~drew/erh/). For the exact checksums and the distinct roles of the exports see [reproduction instructions](../REPRODUCE.md). The public source archive links to the upstream exports. The [study of Math 389](../level23/bridge130/Check126.md) and [gln notes](../level23/lineaB118/README.md) are separate comparisons.
- Mathematical context and source records are listed in the [preprint](paper/Artin-Tate-v1.30.0.pdf) and the [earlier level-23 paper](../level23/paper/Cubic-level-23.pdf).

## Reuse

Preserve the applicable licenses, copyright notices and credits for adapted material. The existing notices govern the files to which they apply. This document does not grant additional rights in the new manuscripts or third-party exports. Cite the exact version and distinguish the project results from the upstream results.
