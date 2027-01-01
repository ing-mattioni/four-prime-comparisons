# Artin–Tate reciprocity for a family of cubics in Lean

**Research preprint and Lean software • v1.30.0**

[English preprint](publication130/paper/Artin-Tate-v1.30.0.pdf) · [Guida italiana](publication130/guida/Guida-v1.30.0.pdf) · [Results and hypotheses](RELEASE-MAP.md) · [Rebuild](REPRODUCE.md) · [Verification record](verification/REPORT.md) · [Searchable declarations](verification/index.html)

Two cubics can have the same number of roots modulo 11 and different Frobenius traces. For the parameters 115 and 127 the two traces are 0 and 2. A quadratic residue test distinguishes them. This example motivates a comparison at every finite prime, including primes dividing the index of the cubic order.

## Main results

For every positive odd integer $m$, let $L_m$ be the splitting field of $x^3-x-m$. Its Galois group is isomorphic to $S_3$. The conductor of the plane representation is the absolute value of the squarefree part of $4-27m^2$.

- [Theta series](level23/family119/FamilyReciprocity.lean) and [automorphic representation](level23/uniform120/AutomorphicFamily.lean). A normalized weight-one cusp form produces an irreducible unitary representation with both orders of the normalized principal series at every finite place.
- [Signed twists and graded subquotients](level23/bridge130/SignedFamily.lean). Each simple regular object for the product of this finite group with the multiplicative group has a unique integer exponent and one of three types. A simple subquotient of the model with degrees 0 through $r$ determines its unique degree in that range and its finite action. The local comparison uses arithmetic Frobenius on inertia invariants at every $p$ distinct from the chosen auxiliary prime.
- [Arbitrary rank](level23/Level23/Rank127Theorem.lean) and [dense characters](level23/Level23/Rec130Conclusion.lean). The general theorems are reductions. Constructing the required partners and establishing the realization and comparison hypotheses for general motives remain open in this project.

The cubic construction uses class field theory via a replayed [HeckeArtin export](level23/research/ReplayHA.lean) from OpenAI Math 384. The earlier theorem on zeros at level 23 uses another export. [OpenAI Math 389](level23/bridge130/Check126.md) is the subject of a separate source inventory. Neither the general strong Artin conjecture nor the general motivic correspondence is claimed as a result of this release.

## How to read and test this package

Open the [declaration index](verification/index.html) locally after extraction. For an offline integrity check and the historical numerical tests, run the commands below beside the `level23` directory.

~~~bash
python3 -B reproduce.py check
python3 -B reproduce.py numbers
~~~

For the family proof, use `python3 -B reproduce.py family` with the [specified prerequisites](REPRODUCE.md). The `all` mode also runs the earlier verification involving zeros. The toolchain is Lean 4.35.0. Mathlib and the compressed proof exports are fetched separately or can be supplied from a prepared cache. Running only the default Lake target would omit the extensions and the separate family theorems.

The 12 historical manifests freeze the earlier development byte for byte. Historical headings, working-directory names such as `private23`, provisional statements about unfinished work, and the original Lake version 1.9.0 describe their individual stages. The [release map](RELEASE-MAP.md) gives the cumulative results through 1.30.0. The diagnostics from attempts to import unrelated external projects are retained as records of scope.

## Credit and citation

Claudio Mattioni proposed the original cubic comparison and directed the project. OpenAI Codex developed the mathematical arguments, Lean proofs, checks and text with the credited inputs. Independent mathematical review is pending. No priority claim is made.

[Contributors and rights](publication130/CREDITS.md) · [Citation file](CITATION.cff) · [BibTeX](publication130/citation.bib) · [Editable sources and PDF build](publication130/README.md)
