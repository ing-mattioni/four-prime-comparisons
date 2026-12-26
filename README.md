# Four-prime comparisons at levels 23 and 25

**Research drafts · 26 December 2026 · [ing-mattioni](https://github.com/ing-mattioni)**

Can four Frobenius calculations determine a global Galois representation? These three papers study two examples. The level-23 papers describe the 2-adic image of the Jacobian of the modular curve and the arithmetic factor for collision primes. The level-25 paper identifies a geometric realization of a weight-four modular form.

The proofs are open for independent review. The computations are reproducible in standard Python. Peer review, priority checks and formal verification remain open.

## Papers

| Paper | Main result | Files |
| --- | --- | --- |
| The 2-adic image of J₀(23) and the collision factor 23/9 | An explicit mod-4 description of the image, a formula for the Hecke trace and the local limit **23/9** | [PDF](J0-23-image.pdf) · [LaTeX](J0-23-image.tex) |
| The joint arithmetic factor for collision primes of J₀(23) | Common division fields and a bound of **4.025838 to 4.025848** for the arithmetic factor | [PDF](J0-23-joint-factors.pdf) · [LaTeX](J0-23-joint-factors.tex) |
| Four primes at level 25 and a pair of elliptic pencils | A four-prime comparison with the weight-four modular form **25.4.a.a** | [PDF](Four-primes-level-25.pdf) · [LaTeX](Four-primes-level-25.tex) |

At level 23, the proof uses the splitting field of X³ − X − 1 and the primes 3, 5, 7 and 13. Formula (4) and Corollary 3.3 give the link between quadratic residue tests and Hecke traces. The joint calculation concerns divisibility densities. The prime-counting asymptotic for exact collisions remains open.

At level 25, the residual cubic has discriminant −200. Theorem 2.1 gives a four-prime test for representations unramified outside 2 and 5 under the stated determinant and odd-trace conditions. Theorem 3.1 applies it to the two elliptic pencils. The geometric and modular traces at 3, 7, 11 and 13 are −7, −6, −43 and 28, respectively.

## Reproduce the finite calculations

Use Python 3.10 or later with the standard library, from this directory. Run without optimization so assertions are active.

    python3 run_checks.py
    python3 run_checks.py --full

The quick mode uses reduced bounds for the secondary computations. The full command reproduces the transcript in [checks-full.txt](checks-full.txt). It compares all 68 good primes below 350 for the two pencils and all 9,590 good primes up to 100,000 for the cubics and theta expansion at level 23. It also computes an outward-rounded interval for the arithmetic product using every prime up to one million.

| File | What it checks |
| --- | --- |
| [criterion25.py](criterion25.py) | Cubic discriminant, residue rows, trace decomposition, sign coboundary |
| [trace25.py](trace25.py) | Two elliptic character sums, boundary correction, eta products, Hecke matrix and coefficients |
| [kummer23check.py](kummer23check.py) | Residue embeddings and Kummer rank, including the annihilator of the two rows at 13 |
| [image23check.py](image23check.py) | Hecke traces, matrix layers, counts through modulus 8, determinant classes, counts by an independent method in the identity class through modulus 32 |
| [trace23.py](trace23.py) | The two coordinates modulo 4 compared with Euler pentagonal and theta expansions |
| [check11.py](check11.py) | Split prime 11, determinant and transvection arithmetic, layer spans and counting |
| [joint23check.py](joint23check.py) | Orders at 23, ramified arithmetic at 5 and joint factors with rational interval bounds |

On systems with GNU Coreutils, run `sha256sum -c SHA256SUMS` from the repository root to verify the published files.

The programs verify the computations appearing in the arguments. They cannot certify mathematical inputs such as Eichler–Shimura, the cohomology comparison and specialization, residual-image theorems, class field theory, or the proofs of the infinite lifting and density statements. The new results have not been formalized in Lean.

## Rebuild the papers

With a standard TeX Live installation including pdfLaTeX, mathpazo, amsmath, microtype, hyperref and fancyhdr, run the following command in this directory.

    sh build.sh Four-primes-level-25 J0-23-image J0-23-joint-factors

The new PDFs are written to output/pdf. The included PDF copies are in this directory. The common style is research.sty. The included sources geometry25.tex, geometry25.bibitems.tex, refs23.tex, eleven.tex and eleven.refs are required by the three main files.

## Review and provenance

The first reference for the 2-adic question is [Jesús Vilela Jato, Collision primes of J0(23), §6(1)](https://hexagonmath.org/pdf/2611.00935v1). The [pinned repository](https://github.com/Dojo-1/J0-23-collision-primes/tree/b827908b5d8c9c3036d4a96b91747bf8fbc6c49f) credits R14c with the three-cycle congruence and R14d with the 3-adic result. Both are prior work. The level-25 paper discusses [Kapustka, Theorem 2.7](https://arxiv.org/abs/0802.3763), whose hypotheses exclude the unmatched I6 fibre considered here. This exclusion alone does not establish priority.

For independent review the most useful places to start are the Kummer formula (4), the scalar-residue Haar count, the common-field analysis at 11 and 23, and the geometric specialization and Gysin arguments at level 25. The project was directed by [ing-mattioni](https://github.com/ing-mattioni). OpenAI Codex developed the mathematical arguments, code, exposition and computational checks. Independent mathematical review is welcome.
