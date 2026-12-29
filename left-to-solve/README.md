# Standalone Lean contributions to the Left to Solve Wiki

Both files were compiled independently on 29 December 2026 with Lean 4.24.0 and warnings treated as errors. The Wiki returned new records for both. Its initial status is **unverified**, since it does not run Lean on upload. The submitted source was read back and matched against each file.

| Record | Scope |
| --- | --- |
| [Companion](https://lefttoask.com/contribute/44263adeb5efe6686532) · 14 declarations | Three trace identities over a commutative ring without zero divisors imply a finite classification. Includes the converse and the degree-six identities. |
| [Fusion](https://lefttoask.com/contribute/dc921732a12620de758d) · 32 declarations | The nine affine E₈ multiplicities have an explicit increment after 60 steps. They are nonnegative, respect parity and give rank m + 1 and the expected character on the specified trace table. |

Run these commands from the root of the repository with the dependencies in the isolated project installed.

    cd isolated/lean
    lake exe cache get
    lake env lean -DwarningAsError=true ../../left-to-solve/Companion.lean
    lake env lean -DwarningAsError=true ../../left-to-solve/Fusion.lean

These standalone files share names with the original project and should be checked separately. Do not import them alongside the originals.

## Provenance

Both copies derive from release v1.4.0 at commit 968666c1fbac878a79976cb931b1d63e6145198a. Companion omits the diagnostic print commands from [the original](../agreement/lean/Companion.lean). Fusion inlines [Basic](../isolated/lean/Isolated/Basic.lean), closes the noncomputable section and renames the evaluation function in [Fusion](../isolated/lean/Isolated/Fusion.lean) to characterValue. These edits preserve the mathematical statements. Claudio Mattioni proposed the original cubic comparison and directed the project. OpenAI Codex developed the proofs, code and checks. The results are local algebra. They imply no new case of global reciprocity on their own.
