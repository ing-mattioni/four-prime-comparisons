# The cubic and the eta product at level 23

**Lean 4.33.1 · 29 December 2026** · [Proof entry point](Level23.lean) · [Axiom checks](Audit.lean) · [Related image paper](https://github.com/ing-mattioni/four-prime-comparisons/blob/77a5920a4b5be12e6ccb83ab0bcd9d2f43a5bcd8/J0-23-image.pdf)

[Read the dedicated preprint](paper/Cubic-level-23.pdf) · [Paper source and reproduction guide](paper/) · [Finite check through one million](paper/checks.txt)

Let $r_1(n)$ and $r_2(n)$ count all integral representations of $n$ by
$x^2+xy+6y^2$ and $2x^2+xy+3y^2$, respectively. Let $a_n$ be the coefficient
of $q^n$ in $q\prod_{j\ge 1}(1-q^j)(1-q^{23j})$ and $N_p$ the number
of distinct roots of $X^3-X-1$ in the prime field.

## The all-prime theorem

[Level23.all_primes](Level23/AllPrimes.lean) proves, for **every prime** $p$,

$$
a_p=N_p-1.
$$

The only hypothesis is primality. [Level23.eta_series](Level23/Euler.lean) proves that the same integral coefficients give a convergent Fourier series for $\eta(z)\eta(23z)$ on the upper half-plane. The analytic comparison uses $B=(\Theta_1-\Theta_2)/2$ and proves $2a_n=r_1(n)-r_2(n)$ for every $n\ge0$. See [Identity](Level23/Identity.lean) and [Trace](Level23/Trace.lean).

[Level23.euler_eq](Level23/Euler.lean) identifies $1-a_pX+\chi_{23}(p)X^2$ with the cubic's local denominator defined by splitting type. Here $\chi_{23}$ is the quadratic character modulo 23 from the weight-one transformation law. The proof identifies its value away from 23 by quadratic reciprocity and checks 2 separately.

| Prime and distinct roots | $a_p$ | $\chi_{23}(p)$ | Denominator |
|---|---:|---:|---|
| $p\ne23$, three roots | $2$ | $1$ | $(1-X)^2$ |
| $p\ne23$, one root | $0$ | $-1$ | $1-X^2$ |
| $p\ne23$, no roots | $-1$ | $1$ | $1+X+X^2$ |
| $p=23$, two roots | $1$ | $0$ | $1-X$ |

[Examples](Level23/Examples.lean) includes $p=59$, where three roots give $a_{59}=2$. The [splitting theorem](Level23/Euler.lean) also recovers the classical criterion. For $p\ne23$ with $-23$ square modulo $p$, the cubic has a root precisely when $p=x^2+xy+6y^2$ for some integers $x,y$.

## The arithmetic step

[Reciprocity](Level23/Reciprocity.lean) reduces the identity to a test in the quadratic algebra $s^2=-3$. For $p=ax^2+xy+cy^2$ with $(a,c)=(1,6)$ or $(2,3)$, put $X=2ax+y$ and $Y=y$. At primes greater than 3 other than 23, $-4Y^2(X-3sY)$ is a cube modulo $p$ exactly in the first case.

The [mathematical argument](Reciprocity.md) explains the [normalization at 3](Level23/ReductionLaw.lean), [unit correction](Level23/Correction.lean) and [residue calculation at 2](Level23/AtTwo.lean). [Primary](Level23/Primary.lean), [Primitive](Level23/Primitive.lean) and [Jacobi](Level23/Jacobi.lean) reduce the transfer between cube tests to cubic Jacobi laws. [RationalSymbol](Level23/RationalSymbol.lean) constructs the symbol. [AllPrimes](Level23/AllPrimes.lean) proves its periodicity for primary numerators and rational denominators using Gauss and Jacobi sums and descent on the norm. This supplies every input to the intermediate reductions. See [the reciprocity proof](Jacobi.md) and [finite checks](verify_form_law.py).

The correspondence is classical. The formalized polynomial on the arithmetic side uses the root counts and a separate definition at 23. The [Galois calculation](Level23/Cubic.lean) studies the permutation action over the rationals. A construction of local Artin representations and a general Langlands correspondence are outside the scope of the proof.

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
revision in [the manifest](lake-manifest.json). The 76 checks in [Audit](Audit.lean)
reported only `propext`, `Classical.choice` and `Quot.sound`. See the [audit output](audit.txt). Some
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
