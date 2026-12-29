# The remaining cubic Jacobi input

Theorem [`comparison_of_periodicity`](Level23/RationalSymbol.lean) reduces the full level-23 comparison to one hypothesis, `Periodicity`. If $3\mid b$, $3\nmid a$, $N=a^2-ab+b^2$ and $n,m$ are coprime to $3N$, the required implication is

$$N\mid n-m\quad\Longrightarrow\quad j(n,a,b)=j(m,a,b).$$

Here $j$ is an explicit Lean definition, independent of the cubic polynomial, the two forms and the eta function. The [general interface](Level23/Jacobi.lean) is implemented by `lawsOfPeriodicity`. All its local and multiplicative properties are proved. The remaining implication is a consequence of classical cubic reciprocity, still unproved in this development.

Write $z=a+b\omega$, with $\omega^2+\omega+1=0$. On coprime arguments the desired value is the exponent in $\mathbb Z/3$ of $(z/n)_3$, for the **whole rational denominator** $n$. The Lean implementation assigns zero at each bad prime factor individually. The reciprocity and cube tests require coprimality.

## Construction and proof status

1. **[Rational primes](Level23/PrimeSymbol.lean).** For $q\ne3$ prime and $z$ invertible modulo $q$, let $w=z/\bar z$. If $q\equiv1\pmod3$, read $\omega^j=w^{(q-1)/3}$ in the quadratic algebra. In its two coordinates the conjugation exchanges factors and inverts the two embeddings of $\omega$. Thus one recovers the sum of the two prime-ideal exponents. If $q\equiv2\pmod3$, read $\omega^j=w^{-(q+1)/3}$. Conjugation is Frobenius, giving exactly $z^{(q^2-1)/3}$. This works at 2 in the integral basis. The basis $(1,\sqrt{-3})$ is unsuitable there.
2. **[Products](Level23/RationalSymbol.lean).** Sum prime exponents with multiplicity over $|n|$. A rational unit or $s=1+2\omega$ contributes zero since $w$ is respectively $1$ or $-1$. The exponent of $\omega$ is $(n^2-1)/3$ modulo 3 by multiplication, since $3\mid q^2-1$ for each prime factor. This supplies the elementary character fields.
3. **[Local cube test](Level23/Local.lean).** Let $x,y$ be the two evaluations in an algebraic closure, $z^3=xy$ in the prime field and $D=q-1$ or $q+1$ according to whether Frobenius fixes or exchanges the evaluations. If $(x/y)^{D/3}=1$, choose $r^3=x/y$. Then $r^D=1$. The pair $x/(zr),yr/z$ cubes to $x,y$ and has the same Frobenius symmetry. Its two coordinates in the basis $(1,\sqrt{-3})$ descend to the prime field. Conversely, the ratio of the two evaluations of a cube root has $D$th power 1. This covers $q>3$. The [separate check at 2](Level23/PrimeLaws.lean) uses the integral basis.
4. **Periodicity.** For primary $z$, cubic reciprocity gives $(z/n)_3=(n/z)_3$. If $n\equiv m\pmod{N(z)}$, then $n\equiv m\pmod z$ since $N(z)=z\bar z$. Apply reciprocity back. This proves the field `period` on paper. It does not require the converse implication.

## Compatibility experiment

The [Tau Ceti theorem](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/NumberField/Cyclotomic/Three/CubicReciprocity.lean) is for a primary prime against an integer. Its import closure at that revision contained 73 Tau Ceti files. A first local trial against this project's Lean 4.33.1 and Mathlib, adjusting four moved Mathlib import paths, compiled 36 files. Seventeen failed and twenty more depended on failures. For example, the pinned Mathlib lacks the name `Ideal.absNorm_eq_natCard` used in the residue-field calculation. This tests compatibility only. No Tau Ceti file was vendored and the prime theorem is not a dependency of the project. Extending it to composite primary elements and identifying its characters with the coordinates above remain necessary on that route.

## Finite evidence

Run `python3 verify_jacobi.py`. The script uses the prime formulas above, with no reciprocity shortcut. It checks periodicity on 32,068 admissible pairs with $|a|\le10$, $|b|\le9$, $|n|\le300$. It also computes the symbols for every normalized representation in the existing form enumeration through $10^6$, excluding the separately treated prime 101. The five observed pairs of $s$-adic depth and unit exponent have the following counts.

| Depth | Exponent 0 | Exponent 1 | Exponent 2 |
|---|---:|---:|---:|
| 2 | 0 | 34,772 | 34,882 |
| 3 | 11,704 | 11,444 | 11,628 |

All 104,430 comparisons passed. These checks do not establish universal periodicity.

Claudio Mattioni proposed the cubic comparison and directed the project. OpenAI Codex developed the argument, formalization and finite checks. Independent review is pending.
