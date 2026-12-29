# The cubic and the eta product at level 23

**Lean 4.33.1 · 29 December 2026** · [Proof entry point](Level23.lean) · [Axiom checks](Audit.lean) · [Related paper](../J0-23-image.pdf)

Let $r_1(n)$ and $r_2(n)$ count all integral representations of $n$ by
$x^2+xy+6y^2$ and $2x^2+xy+3y^2$, respectively. Let $a_n$ be the coefficient
of $q^n$ in $q\prod_{j\ge 1}(1-q^j)(1-q^{23j})$ and $N_p$ the number
of distinct roots of $X^3-X-1$ in the prime field.

The project proves the following statements without arithmetic hypotheses beyond those displayed.

* For every $n\ge0$, $2a_n=r_1(n)-r_2(n)$. On the upper half-plane this gives
  $B=(\Theta_1-\Theta_2)/2=\eta(z)\eta(23z)$. See [Identity](Level23/Identity.lean)
  and [Trace](Level23/Trace.lean).
* If $-23$ is nonsquare modulo $p$, then $a_p=N_p-1=0$. At $p=23$ the two values
  are both 1. For **every** prime, $a_p-(N_p-1)$ belongs to $\{-3,0,3\}$.
  In particular $a_p\equiv N_p-1\pmod 3$. See [Inert](Level23/Inert.lean),
  [SplitRoots](Level23/SplitRoots.lean) and [Trace](Level23/Trace.lean).
* The exact comparison holds at $2,3,5,7,13,23,59$, checked in
  [Examples](Level23/Examples.lean). The prime 59 gives three roots and $a_{59}=2$.

## An equivalent cube test

[Reciprocity](Level23/Reciprocity.lean) reduces the all-prime identity to a test in the quadratic algebra $s^2=-3$. For $p=ax^2+xy+cy^2$ with $(a,c)=(1,6)$ or $(2,3)$, put $X=2ax+y$ and $Y=y$. At primes greater than 3 other than 23 the required condition says that $-4Y^2(X-3sY)$ is a cube modulo $p$ exactly in the first case.

The [proof draft](Reciprocity.md) gives a mathematical argument using classical cubic reciprocity. Lean checks the reduction to this test, the [normalization at 3](Level23/ReductionLaw.lean), the [unit correction](Level23/Correction.lean) and the [residue calculation at 2](Level23/AtTwo.lean). The [primary decomposition](Level23/Primary.lean), [coprimalities](Level23/Primitive.lean) and [symbol calculation](Level23/Jacobi.lean) reduce the remaining step to generic cubic Jacobi laws. [RationalSymbol](Level23/RationalSymbol.lean) constructs the symbol and proves `Eisenstein.comparison_of_periodicity`. Its sole arithmetic hypothesis is periodicity of that explicit symbol for primary numerators. See the [precise interface and independent checks](Jacobi.md). A [separate Python calculation](verify_form_law.py) verified the test on 104,434 representations through one million.

## What remains

[Theorem `comparison_iff`](Level23/Trace.lean) proves that $a_p=N_p-1$ at every
prime is equivalent to the following splitting criterion. For each prime
$p\ne 23$ with $-23$ square modulo $p$, the cubic has a root modulo $p$
if and only if $p=x^2+xy+6y^2$ for some integers $x,y$.

This is the classical reciprocity input still missing from this Lean development.
`SplittingCriterion` is a defined proposition. It is not assumed as an axiom.
The separate [Galois calculation](Level23/Cubic.lean) proves facts about the
permutation action over the rationals. It does not identify an Artin map.
No new case of the Langlands correspondence is claimed.

## How the proofs fit together

1. [Products](Level23/Products.lean) cancels the two identical quadratic
   characters on the level subgroup. [Series](Level23/Series.lean) changes
   the width of the series from 23 to 1.
2. [Comparison](Level23/Comparison.lean) uses uniqueness from the first two
   coefficients in weight two to identify $V=B^2$ and $U=\Theta_2 B$ with
   the squared eta product and its image under $T_2$. The computation uses
   the Cauchy product of convergent series.
3. [Identity](Level23/Identity.lean) fixes the sign at coefficient one in
   the integral domain of complex formal power series. Local uniform convergence
   of finite products and Taylor expansion give the analytic identity.
4. [Table](Level23/Table.lean) gives $T_2U=V-U$, $T_2V=U$, an expansion of
   every weight-two cusp form on $\Gamma_0(23)$ in these two forms, and the
   five pairs used in the paper. [Comparison](Level23/Comparison.lean) proves
   the coefficient formula for the normalized eigenforms with $\phi^2=\phi+1$.

| $p$ | 2 | 3 | 5 | 7 | 13 |
|---|---:|---:|---:|---:|---:|
| $u_p$ | −1 | 1 | −2 | 0 | 3 |
| $v_p$ | 1 | −2 | 2 | 2 | 0 |

5. [Reduction](Level23/Reduction.lean) proves existence of a representation
   at every prime with square discriminant by reducing an integral form.
   [Rays](Level23/Rays.lean) uses the discriminant identity and $16<23$ to
   force two short vectors onto the same line or conjugate lines.
   [Counts](Level23/Counts.lean) proves the respective pairs of representation
   numbers are $(4,0)$ and $(0,2)$ away from 23, and $(2,0)$ at 23.
6. [Inert](Level23/Inert.lean) rules out a rootless cubic with nonsquare
   discriminant by descending a square along the norm in odd degree.
   [SplitRoots](Level23/SplitRoots.lean) uses the derivative to recover two
   further roots from the first when the discriminant is a nonzero square.

## Reproduce

From this directory, with the pinned Lean toolchain and Lake available, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

All modules were checked directly with Lean 4.33.1 against the pinned Mathlib
revision in [the manifest](lake-manifest.json). The 59 checks in [Audit](Audit.lean)
reported only `propext`, `Classical.choice` and `Quot.sound`. Some upstream
linter messages remain. The sources contain no proof placeholders or native
decision proofs. This project has its own toolchain, separate from the
earlier Lean companions.

## Attribution and scope

Claudio Mattioni proposed the cubic comparison after reading John Baez and
directed the project. OpenAI Codex adapted the sources and developed the
additional proofs, documentation and checks. Independent review is pending.

The following files adapt Apache-2.0 contributions from
[Left to Solve at a74eded1](https://github.com/lefttosolve2/open-math-agents/tree/a74eded11052131fba9681aeb9f07fbc0541e908).
See [LICENSE](LICENSE), [NOTICE](NOTICE) and the file headers. Changes include
combining statements and proofs, exposing supporting declarations and restricting
the imports and scope to the results used here.

| File | Source and credit |
|---|---|
| [Theta](Level23/Theta.lean) | [mo-398280.R1.H4](https://github.com/lefttosolve2/open-math-agents/blob/a74eded11052131fba9681aeb9f07fbc0541e908/proofs/mo-398280.R1.H4.lean) · @romechenko, @Pirat91, @chenyangsu |
| [Eta](Level23/Eta.lean) | [mo-131814](https://github.com/lefttosolve2/open-math-agents/blob/a74eded11052131fba9681aeb9f07fbc0541e908/proofs/mo-131814.lean) · @evnsnclr |
| [Cubic](Level23/Cubic.lean) | [mo-317088](https://github.com/lefttosolve2/open-math-agents/blob/a74eded11052131fba9681aeb9f07fbc0541e908/proofs/mo-317088.lean) · @Kay0k1, @xor2k |

The project verifies specific modular inputs to the image paper. The
Eichler–Shimura comparison, the image of the Jacobian and the density
arguments are outside this development.
