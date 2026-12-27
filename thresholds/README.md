# Sharp trace comparisons on GL(2) with a dihedral member

**Research draft · v1.2.0 · 27 December 2026**

[17-page paper](Trace-thresholds.pdf) · [LaTeX source](Trace-thresholds.tex) · [Lean theorem guide](lean/README.md) · [Python transcript](checks.txt)

### Reading guide

Theorem 1.1 concerns a mixed pair of unitary cuspidal representations over a number field, exactly one dihedral. The proposed lower bound for trace disagreement is 9/16. For the classification through 45/64, §3 uses a cubic majorant to separate the generic case from the endpoint by at least 1/576000. Section 4 enumerates the sign-field cases and places the last two values at 403/576 and 45/64.

For an example, start at §6. The two representations on GL₂(𝔽₃) have equal traces at 21 of 48 elements. Twisting the dihedral one by a character of order eight gives 114 matches among 384 elements. The corresponding disagreement fractions are 9/16 and 45/64. Section 6.1 uses the character modulo 73 to realize the second count arithmetically.

Sections 7–10 give the proof of Theorem 1.2, including the spectrum below 1/3 for arbitrary distinct pairs and below 2/5 for pairs unrelated by twisting. The earlier [v1.1.0 paper](https://github.com/ing-mattioni/four-prime-comparisons/blob/v1.1.0/spectrum/Trace-disagreement.pdf) treats the range strictly below 1/4 and has a separate realization theorem.

## Scope of verification

The [Lean project](lean/README.md) proves the model classification, a weighted estimate under moment hypotheses, and the two finite matrix counts. The transfer to primes assumes frequency laws. The arithmetic reduction, the analytic inputs and Theorem 1.2 rely on the written arguments. The Python programs test finite steps. The draft uses established arithmetic–modular correspondences.

Claudio Mattioni proposed the original cubic comparison and directed this project. OpenAI Codex developed the mathematical arguments, exposition, code and checks. Independent expert review is pending. No claim of priority is made.

## Reproduce the checks

Run these commands from this directory before rebuilding the paper. The checksum list covers the unmodified contents of the standalone package, excluding the list itself.

```sh
sha256sum -c SHA256SUMS
sh run_checks.sh
python3 lean/check_audit.py
```

The last command checks the archived axiom reports against the Lean sources. For a fresh build with Lean 4.24.0, Git and network access, run `sh lean/check.sh`. See [the build notes](lean/README.md#reproduce) for dependency details.

For individual checks, use a normal Python 3.10 or later interpreter, with assertions enabled. No third-party Python packages or network access are needed.

    python3 check_mixed.py
    python3 check_cubic.py
    python3 check_dihedral.py
    python3 check_models.py

The file checks.txt contains the output, including section headers. The supplied run_checks.sh repeats these commands and compares the output with that file.

- check_mixed.py constructs projective data for A4 and S4, checks the linear and cubic majorants by polynomial identities, counts the split cases, and tests the density lists using exact fractions.
- check_cubic.py checks the quaternion lift by all 2,304 products in GL(2,3). It compares the two characters on every group element, verifies the division polynomial factorizations at 5 and 7, and checks point counts and factor degrees at 300 good primes. It tests the order-eight character modulo 73 and compares its twisted traces in the power basis of the eighth cyclotomic field on all 384 elements.
- check_dihedral.py tests the finite ranges in the two-induction proof. The unbounded cases use formulas in the text, with affine identities checked at two points.
- check_models.py independently constructs finite relative character images, compares the normalized trace sums modulo cyclotomic polynomials, and then checks their kernel and density formulas. Moduli range from 2 through 16 and include 18, 20, 24 and 30. Subgroups can repeat between moduli. The 6,803 subgroup instances include degenerate or equal inductions, which are filtered before testing the theorems.

## Build the paper

Use pdfLaTeX with the packages listed in research.sty, including mathpazo and microtype. Run `sh build.sh` here to replace the bundled PDF with a local build. Build metadata and fonts may vary by installation. The manual equivalent is

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Trace-thresholds.tex
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Trace-thresholds.tex
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Trace-thresholds.tex

The references are embedded. The executable checks and document build are independent of one another.

## Prior results and review priorities

Walji's Theorem 3(i) gives 2/7 for mixed traces. Wong's Theorem 1.4(ii) treats phases. Tsang's Theorem 5.1(iii) already supplies 1/8 for the dihedral-larger direction in the extremal octahedral subtype. The new claims to examine first are the sharp mixed bound and equality criterion, the conditional mean square with no prime-power moment truncation, the joint sign and determinant count, and the exhaustion of the two-induction spectra. The paper includes bibliographic links.

The curve used for the sharp example has equation y² = x³ − x − 1. Its mod-3 representation drives the example. The splitting field of the original polynomial is the mod-2 division field and is distinct.
