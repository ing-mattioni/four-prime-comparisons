# Cubic Jacobi periodicity in Lean

Theorem [`comparison_of_periodicity`](Level23/RationalSymbol.lean) reduces the full level-23 comparison to one hypothesis, `Periodicity`. If $3\mid b$, $3\nmid a$, $N=a^2-ab+b^2$ and $n,m$ are coprime to $3N$, the required implication is

$$N\mid n-m\quad\Longrightarrow\quad j(n,a,b)=j(m,a,b).$$

Here $j$ is an explicit Lean definition, independent of the cubic polynomial, the two forms and the eta function. The [general interface](Level23/Jacobi.lean) is implemented by `lawsOfPeriodicity`. All its local and multiplicative properties are proved. Theorem [`Eisenstein.periodicity`](Level23/AllPrimes.lean) proves this implication. Applying the resulting laws gives `Eisenstein.transfer` and then `Level23.all_primes`.

Write $z=a+b\omega$, with $\omega^2+\omega+1=0$. On coprime arguments the desired value is the exponent in $\mathbb Z/3$ of $(z/n)_3$, for the **whole rational denominator** $n$. The Lean implementation assigns zero at each bad prime factor individually. The reciprocity and cube tests require coprimality.

## Construction

1. **[Rational primes](Level23/PrimeSymbol.lean).** For $q\ne3$ prime and $z$ invertible modulo $q$, let $w=z/\bar z$. If $q\equiv1\pmod3$, read $\omega^j=w^{(q-1)/3}$ in the quadratic algebra. In its two coordinates the conjugation exchanges factors and inverts the two embeddings of $\omega$. Thus one recovers the sum of the two prime-ideal exponents. If $q\equiv2\pmod3$, read $\omega^j=w^{-(q+1)/3}$. Conjugation is Frobenius, giving exactly $z^{(q^2-1)/3}$. This works at 2 in the integral basis. The basis $(1,\sqrt{-3})$ is unsuitable there.
2. **[Products](Level23/RationalSymbol.lean).** Sum prime exponents with multiplicity over $|n|$. A rational unit or $s=1+2\omega$ contributes zero since $w$ is respectively $1$ or $-1$. The exponent of $\omega$ is $(n^2-1)/3$ modulo 3 by multiplication, since $3\mid q^2-1$ for each prime factor. This supplies the elementary character fields.
3. **[Local cube test](Level23/Local.lean).** Let $x,y$ be the two evaluations in an algebraic closure, $z^3=xy$ in the prime field and $D=q-1$ or $q+1$ according to whether Frobenius fixes or exchanges the evaluations. If $(x/y)^{D/3}=1$, choose $r^3=x/y$. Then $r^D=1$. The pair $x/(zr),yr/z$ cubes to $x,y$ and has the same Frobenius symmetry. Its two coordinates in the basis $(1,\sqrt{-3})$ descend to the prime field. Conversely, the ratio of the two evaluations of a cube root has $D$th power 1. This covers $q>3$. The [separate check at 2](Level23/PrimeLaws.lean) uses the integral basis.

## Proof of periodicity

**Descent on the norm.** Take a prime $q$ dividing $N(z)$. If $q$ divides $b$, it also divides $a$ and we remove a rational factor, which contributes zero. Otherwise [PrimeReduction](Level23/PrimeReduction.lean) reduces a form of discriminant $-3$ and extracts a primary divisor of norm $q$. Both factors are primary in the sense used here. Multiplicativity and [induction on the norm](Level23/Composite.lean) reduce the problem to a primary numerator of prime norm.

**A numerator supplied by a character.** Such a prime norm satisfies $q\equiv1\pmod3$. Take a character $\chi$ of order three on $\mathbb F_q$ with values in $\mathbb Z[\omega]$. [JacobiSum](Level23/JacobiSum.lean) constructs the coordinates $J(\chi,\chi)=u+v\omega$, proves $3\mid v$ and $3\nmid u$, and computes $N(J)=q$. The norm calculation uses the product of the Jacobi sum with its conjugate over the complex numbers.

**The prime denominator calculation.** For $p\ne3,q$ reduce in an algebraic closure of $\mathbb F_p$ and let $G,H$ be the Gauss sums for $\chi,\chi^2$ with the same primitive additive character. Their quotient satisfies $J/\bar J=(G/H)^3$. Frobenius fixes the two multiplicative characters if $p\equiv1\pmod3$ and interchanges them otherwise. With $D=p-1$ or $p+1$ respectively, [Gauss](Level23/Gauss.lean) obtains

$$
(J/\bar J)^{D/3}=\chi(p)^p.
$$

The local exponent uses the image of $\omega^p$ as its base. Comparing exponents in the three-element group gives $\omega^{j(p,u,v)}=\chi(p)$ in the integral ring. [PrimeReciprocity](Level23/PrimeReciprocity.lean) extends this identity to signed rational integers coprime to $3q$ by multiplication and $\chi(-1)=1$. Thus the exponent for $J$ depends only on the denominator modulo $q$.

**All primary numerators.** If $N(a+b\omega)=q=N(u+v\omega)$, the identity

$$
(bu-av)(b(u-v)+av)=b^2N(u+v\omega)-v^2N(a+b\omega)
$$

shows that $q$ divides one factor. Integral division then gives a quotient of norm one by $J$ or $\bar J$. Its second coordinate is divisible by three, so the quotient is $\pm1$. Conjugation negates the exponent. This transfers periodicity to the given numerator and completes the descent in [AllPrimes](Level23/AllPrimes.lean). The proof needs only rational denominators.

## Compatibility experiment

The [Tau Ceti theorem](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/NumberField/Cyclotomic/Three/CubicReciprocity.lean) is for a primary prime against an integer. Its import closure at that revision contained 73 Tau Ceti files. A first local trial against this project's Lean 4.33.1 and Mathlib, adjusting four moved Mathlib import paths, compiled 36 files. Seventeen failed and twenty more depended on failures. For example, the pinned Mathlib lacks the name `Ideal.absNorm_eq_natCard` used in the residue-field calculation. This tests compatibility only. No Tau Ceti file was vendored and the prime theorem is not a dependency of the project.

## Finite evidence

Run `python3 verify_jacobi.py`. The script uses the prime formulas above, with no reciprocity shortcut. It checks periodicity on 32,068 admissible pairs with $|a|\le10$, $|b|\le9$, $|n|\le300$. It also computes the symbols for every normalized representation in the existing form enumeration through $10^6$, excluding the separately treated prime 101. The five observed pairs of $s$-adic depth and unit exponent have the following counts.

| Depth | Exponent 0 | Exponent 1 | Exponent 2 |
|---|---:|---:|---:|
| 2 | 0 | 34,772 | 34,882 |
| 3 | 11,704 | 11,444 | 11,628 |

All 104,430 comparisons passed. These checks do not establish universal periodicity.

Claudio Mattioni proposed the cubic comparison and directed the project. OpenAI Codex developed the argument, formalization and finite checks. Independent review is pending.
