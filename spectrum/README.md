# Trace disagreement and simultaneous prime tests

Research drafts for independent review · 27 December 2026

Claudio Mattioni set the research direction, beginning with the cubic x³ − x − 1 and finite arithmetic–modular comparisons. OpenAI Codex developed the mathematical arguments, manuscripts, programs and checks in this package. The results are proposed for review. Priority and correctness have yet to be established independently.

## Reading guide

1. **Trace-disagreement.pdf** (8 pages). Theorem 1.1 classifies lower Dirichlet densities of trace disagreement strictly below 1/4 for distinct unitary cuspidal representations of GL(2) over a number field. The proposed list is (n−1)/(4n) for n ≥ 2. Only 2/9 survives for pairs unrelated by twisting. Section 4 realizes finite lists with one conductor and central character, even with a prescribed quadratic inducing extension. Section 5 treats restricted ramification. The numerical examples by themselves follow from earlier work. The proposed contributions concern exhaustion, rigidity and simultaneous realization.
2. **Prime-test-densities.pdf** (20 pages). This paper studies normalized holomorphic weight-one cusp newforms with arbitrary level supported on a fixed finite set S of rational primes. It counts tuples that fail to distinguish some pair. For each fixed tuple length, the prime cutoff tends to infinity first. Sections 1–9 treat exact matches. Section 10 gives a concrete test for powers of 23. Section 11 allows r disagreements and obtains eventual pole order 1 + r|S| when S contains both 2 and an odd prime. The pole argument is independent of the companion classification.

For the motivating cubic, start at Section 10. The comparison uses exact complex Fourier coefficients at good primes, with distinct Galois conjugates counted separately. The results assume established arithmetic–modular correspondences. They do not prove a new case of reciprocity. The package contains no Lean proof.

## Try the prime test

Use Python 3.10 or later with assertions enabled. All ten programs use only the standard library. The recorded run used Python 3.12.16.

```sh
python3 distance23.py --errors 1
python3 distance23.py --errors 1 --blind
python3 distance23.py 47 71 139 487 541
python3 distance23.py --order 1587 3 5 41 71 73
```

The first command finds 2, 3, 13. Each prime already separates the whole family by itself. With one corrupted coefficient the other two still identify the form uniquely. The second command insists that every prime alone fail even to identify the cubic form η(z)η(23z). It returns 47, 71, 139, 487, 541. The third command verifies that this list has minimum distance three. The last illustrates a target with inducing character of order 1587 after the scalar twist has been removed.

A list corrects e arbitrary errors in the uniqueness sense when every relevant pair differs in at least 2e+1 positions. The program calculates distances and designs lists. It does not reconstruct a form from a damaged vector. The parameter r in Section 11 bounds the number of differences between a pair. To count failure of correction for e errors take r = 2e.

## Reproduce the checks

Run in the extracted directory, before rebuilding the PDFs.

```sh
sha256sum -c SHA256SUMS
sh check.sh > fresh.txt
diff -u checks.txt fresh.txt
```

On systems without GNU sha256sum use `shasum -a 256 -c SHA256SUMS`. The shell script fixes the Python hash seed. The last line of a successful run says “All finite checks passed.” An empty diff also confirms that the output matches the recorded run.

| Program | Scope |
| --- | --- |
| check_realization.py | Residue characters at 577 and 1153 and two class group examples |
| check_spectrum.py | Joint images through order 96, small disagreement sets and overlaps |
| check_fields.py | Local unit indices for the seven quadratic fields supported on 2 and 3 |
| check_marginal.py | Finite probabilities and transformed tails for individual obstructions |
| check_joint.py | A two-field model with separate and shared quadratic obstructions |
| check_23.py | Quintic discriminant exclusion and the eta-product comparison through 2000 |
| check_cubic.py | Agreement masks in two finite quotients of the 23-power family |
| check_distance.py | Exact probability thresholds by binomial tails and dynamic programming |
| distance23.py | Prime coordinates, distance calculations and optimal lists |
| check_outliers.py | Direct small-group comparisons for the formulas allowing disagreements |

The checks test finite instances and algebraic identities. They cannot establish the infinite classifications, analytic continuation or noncancellation of the leading terms. Especially useful review targets are the common inducing field argument in the first paper and the separation of overlaps and pole coefficients in Sections 6–8 and 11 of the second.

## Build the manuscripts

The two .tex files, research.sty and build.sh are included. Run `sh build.sh` with pdfLaTeX and a TeX Live installation containing the AMS packages, mathpazo, microtype, booktabs, geometry, fancyhdr, xcolor and hyperref. The script runs three passes per paper and writes intermediates under build/. It replaces the two PDFs in the current directory. PDF metadata can change between builds, so use the manifest on the original extracted files.
