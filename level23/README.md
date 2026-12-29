# The cubic and the eta product at level 23

**v1.7.0 · Lean 4.35.0 · 29 December 2026** · [Proof entry point](Level23.lean) · [Axiom checks](Audit.lean) · [Related image paper](https://github.com/ing-mattioni/four-prime-comparisons/blob/77a5920a4b5be12e6ccb83ab0bcd9d2f43a5bcd8/J0-23-image.pdf)

[Read the dedicated preprint](paper/Cubic-level-23.pdf) · [Paper source and reproduction guide](paper/) · [Prime checks](paper/checks.txt) · [All indices through one million](paper/indices.txt)

Let $r_1(n)$ and $r_2(n)$ count all integral representations of $n$ by
$x^2+xy+6y^2$ and $2x^2+xy+3y^2$, respectively. Let $a_n$ be the coefficient
of $q^n$ in $q\prod_{j\ge 1}(1-q^j)(1-q^{23j})$ and $N_p$ the number
of distinct roots of $X^3-X-1$ in the prime field.

## Ideals, the divisor bound and the Dedekind zeta function

Let $E=\mathbb Q[\alpha]$ with $\alpha^3=\alpha+1$, and put
$A(n)=\#\{I\subseteq\mathcal O_E:\ I\text{ is an ideal},\ N(I)=n\}$.
This field has degree three. Its splitting field, used in the Artin construction,
has degree six. Sections 12–14 of the preprint prove

$$
 A(n)=\sum_{d\mid n}a_d,\qquad |a_n|\le\tau(n)\qquad(n\ge1),
$$

$$
 \zeta_E(s)=\zeta(s)\sum_{n\ge1}a_n n^{-s}\qquad(\Re s>1).
$$

| Statement in namespace `Level23` | What Lean verifies |
|---|---|
| [CubicField.powers_basis, CubicField.discr_F](Level23/CubicField.lean) | The integral basis $1,\alpha,\alpha^2$ and field discriminant $-23$ |
| [norm_factors](Level23/NormFactors.lean), [cubic_factors](Level23/FactorDegrees.lean) | Kummer–Dedekind at every prime and the product over distinct irreducible factors |
| [IdealSieve.remove_all](Level23/IdealSieve.lean) | A local power series identity for norm counts in any number field |
| [ideal_count](Level23/IdealCount.lean) | The cardinality of the actual set of integral ideals of each positive norm |
| [divisor_bound, divisor_bound_eq_iff](Level23/DivisorBound.lean) | Equality holds exactly when every prime factor of the index has three distinct roots. Every power of 59 attains the bound. |
| [eta_LSeriesSummable](Level23/ZetaConvolution.lean) | Absolute convergence by comparison with the square of the Riemann zeta function |
| [dedekind_zeta_hasSum, dedekind_zeta_factorization](Level23/DedekindZeta.lean) | The sum of the series and an identity for Mathlib's `NumberField.dedekindZeta` |
| [dedekind_zeta_from_roots](Level23/DedekindZeta.lean) | The same factorization with all Fourier coefficients replaced by the prime-field formula |

For a prime $p$ and $p\nmid m$, remove ideals divisible by a prime ideal
$P$ over $p$ from the series $\sum_{k\ge0} A(p^km)T^k$. Each removal
multiplies the series by $1-T^{f_P}$, where $f_P$ is the residue degree.
Removing every such $P$ leaves the constant $A(m)$. The product of these
factors equals $(1-T)P_p(T)$, with $P_p$ the cubic Euler denominator.
The formal inverse in [AllPositive](Level23/AllPositive.lean) now gives

$$
 A(p^{k+1}m)-A(p^km)=A(m)a_{p^{k+1}}.
$$

At 23 the reduction is $(X-3)(X-10)^2$. The two distinct primes above 23
each contribute $1-T$, so [ideal_count_23](Level23/DedekindZeta.lean)
gives $A(23^k)=k+1$. The argument uses no analytic continuation.

## All positive coefficients

Write $n=\prod p^{k_p}$. The theorem [all_positive](Level23/AllPositive.lean) gives

$$
a_n=\prod_{p\mid n}L(N_p,k_p) \qquad(n\ge1).
$$

The empty product gives $a_1=1$. The local values start at exponent zero.

| Distinct roots $N_p$ | $L(N_p,k)$ |
|---|---|
| 3 | $k+1$ |
| 2 (only at 23) | $1$ |
| 1 | $1$ for even $k$, $0$ for odd $k$ |
| 0 | $1,-1,0$ periodically according to $k\bmod 3$ |

For example, the polynomial has no root modulo 2 and three roots modulo 59.
Hence $a_4=0$, $a_8=1$, $a_{59^2}=3$ and $a_{8\cdot23\cdot59^2}=3$.
Counting roots modulo composite integers and subtracting one would give
the wrong answer already at 4.

[HeckeOne](Level23/HeckeOne.lean) uses the weight-one slash action with the
quadratic character. [HeckeSeries](Level23/HeckeSeries.lean) computes the
Fourier coefficients of this transform. Multiplication by the theta
half-difference $B$ gives a weight-two cusp form, so two coefficients
identify $B T_p B=a_pB^2$. Cancelling the nonzero formal series $B$
in [HeckeIdentity](Level23/HeckeIdentity.lean) proves

$$
a_{pn}+\chi_{23}(p)\,\mathbf1_{p\mid n}a_{n/p}=a_pa_n.
$$

The second term is interpreted as zero when $p$ does not divide $n$.
[CoefficientCore](Level23/CoefficientCore.lean) and
[Multiplicativity](Level23/Multiplicativity.lean) derive coprime
multiplicativity, the recurrence and its closed solutions.
The theorem `local_series` also proves the formal inverse identity
$D_p(X)\sum_{k\ge0}a_{p^k}X^k=1$ for the cubic denominator.
The theorem `unique_coefficients` gives uniqueness among normalized
multiplicative sequences with these inverses. The analytic conclusion
`eta_series_from_roots` uses just the root-count formula as the coefficients
of a convergent expansion on the upper half-plane.

## Artin comparison at every finite prime

[Artin](Level23/Artin.lean) works on the finite Galois group of the splitting
field over $\mathbb Q$. Its representation $\rho$ is the complex standard
representation of $S_3$ on the plane of coordinate sum zero.
[Standard](Level23/Standard.lean) constructs the matrices and proves
irreducibility. [Absolute](Level23/Absolute.lean) pulls this representation
back to the absolute Galois group of $\mathbb Q$ by continuous surjective
restriction. [ArtinPlaces](Level23/ArtinPlaces.lean) proves that the image
has order six. [IntegralRoots](Level23/IntegralRoots.lean) labels the
integral roots equivariantly and calculates the square of the Vandermonde
product. Away from 23 they remain distinct in the residue field, so inertia
acts trivially and the fixed points of arithmetic Frobenius count roots in
the prime field.

At 23 the integral square root of $-23$ forces nontrivial inertia.
The reduction has one singleton fibre and one pair. Thus inertia acts by
a transposition and any Frobenius lift acts trivially on the fixed line.
This yields $1-X$, including the loss of one dimension.

For **every** prime ideal $Q$ above $p$ and **every** arithmetic Frobenius
lift $g$, `Artin.local_factor` exhibits coordinates on $V^{I_Q}$ and computes

$$
\det(1-X\rho(g)\mid V^{I_Q})=1-a_pX+\chi_{23}(p)X^2.
$$

The definition `LocalFactor` requires the coordinate map to be injective,
to have image exactly the fixed vectors, and to intertwine the exhibited
matrix with $\rho(g)$. The theorem `Artin.correspondence` also supplies
existence of a place and lift and the formal inverse identity. This is a
finite-prime comparison for this particular representation. It does not
address analytic continuation, archimedean factors or general Langlands
reciprocity. Sections 8–11 of the [preprint](paper/Cubic-level-23.pdf) give the extension beyond the original prime comparison. Sections 12–14 treat the cubic field and its zeta function.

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

The correspondence is classical. The formalized polynomial on the arithmetic side uses the root counts and a separate definition at 23. The [Galois calculation](Level23/Cubic.lean) studies the permutation action over the rationals. The extension above uses this action to compute the local Artin factors.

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
python3 verify_release.py
```

[The release checker](verify_release.py) uses Python 3.9+ with its standard library.
It checks the SHA-256 manifest, runs `lake env lean Audit.lean`, compares the
reports with the recorded output, and executes the six numerical scripts.
Run the checker before making changes, including regenerating the PDF.

The numerical comparison in [indices.txt](paper/indices.txt) checks all positive
indices through one million using Euler's pentagonal expansion and prime-field
polynomial gcds. A direct divisor sieve verifies the bound and its equality
criterion, with 14,477 instances of equality. This test is independent of Lean.

The [ideal check](paper/check_ideals.py) counts ideals in the integral power
basis by testing Hermite lattices for stability under multiplication by $\alpha$.
It compares the results with divisor sums computed from a direct expansion of
the finite eta product. The [recorded output](paper/ideals.txt) covers norms
1 through 200 and 529. No discrepancy was found.

All modules were checked directly with Lean 4.35.0 against the pinned Mathlib
revision in [the manifest](lake-manifest.json). The 148 checks in [Audit](Audit.lean)
reported only `propext`, `Classical.choice` and `Quot.sound`. See the [audit output](audit.txt). Some
linter messages remain. The sources contain no proof placeholders or native
decision proofs. This project has its own toolchain, separate from the
earlier Lean companions.

The verification here used the official Lean 4.35.0 binary. The Azure cache
endpoint returned HTTP 403. The Mathlib build files came from the
[4.35.0 repack](https://github.com/catap/mathlib-cache/releases/tag/v4.35.0)
of the community cache (archive SHA-256
`e5078c528860baf823ea28d5ab8405d34eb1c353b79d049b44968246da41623b`).
The commands above use the standard Mathlib cache instead. No external
compiled files are distributed with these sources.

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
