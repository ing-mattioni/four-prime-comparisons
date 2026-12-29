# The remaining cubic Jacobi input

The target in [Jacobi](Level23/Jacobi.lean) is a conditional theorem. To apply it without hypotheses, one must construct a value of [`Level23.Eisenstein.Laws`](Level23/Jacobi.lean). Neither the cubic polynomial nor the forms of discriminant −23 occur in those fields. They concern general cubic characters of Eisenstein integers.

Write $z=a+b\omega$, with $\omega^2+\omega+1=0$. The intended value of $j(n,a,b)$ is the exponent in $\mathbb Z/3$ of $(z/n)_3$, for the **whole rational denominator** $n$. On arguments not coprime to $n$ assign zero as a placeholder exponent. The scale and $s$ identities preserve nonunits and the rotation identity requires a unit. The product rule requires both coprimalities.

## How to realize the fields

1. **Rational primes.** For $q\ne3$ prime and $z$ invertible modulo $q$, let $w=z/\bar z$. If $q\equiv1\pmod3$, read $\omega^j=w^{(q-1)/3}$ in the quadratic algebra. In its two coordinates the conjugation exchanges factors and inverts the two embeddings of $\omega$. Thus one recovers the sum of the two prime-ideal exponents. If $q\equiv2\pmod3$, read $\omega^j=w^{-(q+1)/3}$. Conjugation is Frobenius, giving exactly $z^{(q^2-1)/3}$. This works at 2 in the integral basis. The basis $(1,\sqrt{-3})$ is unsuitable there.
2. **Products.** Sum prime exponents with multiplicity over $|n|$. A rational unit or $s=1+2\omega$ contributes zero since $w$ is respectively $1$ or $-1$. The exponent of $\omega$ is $(n^2-1)/3$ modulo 3 by multiplication, since $3\mid q^2-1$ for each prime factor. This supplies the elementary character fields.
3. **Local test.** At a split prime the two evaluations of $z$ have product a cube by hypothesis. If their quotient is a cube then each is a cube, since 2 is invertible modulo 3. At an inert prime use the finite-field Euler criterion. The separate field at 2 just says that the only nonzero cube in $\mathbb F_4$ is 1.
4. **Periodicity.** For primary $z$, cubic reciprocity gives $(z/n)_3=(n/z)_3$. If $n\equiv m\pmod{N(z)}$, then $n\equiv m\pmod z$ since $N(z)=z\bar z$. Apply reciprocity back. This proves the field `period` on paper. It does not require the converse implication.

## Compatibility experiment

The [Tau Ceti theorem](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/NumberField/Cyclotomic/Three/CubicReciprocity.lean) is for a primary prime against an integer. Its import closure at that revision contained 73 Tau Ceti files. A first local trial against this project's Lean 4.33.1 and Mathlib, adjusting four moved Mathlib import paths, compiled 36 files. Seventeen failed and twenty more depended on failures. For example, the pinned Mathlib lacks the name `Ideal.absNorm_eq_natCard` used in the residue-field calculation. This tests compatibility only. No Tau Ceti file was vendored and the prime theorem is not a dependency of the project. Extending it to composite primary elements and identifying its characters with the coordinates above remain necessary on that route.

## Finite evidence

Run `python3 verify_jacobi.py`. The script uses the prime formulas above, with no reciprocity shortcut. It checks periodicity on 32,068 admissible pairs with $|a|\le10$, $|b|\le9$, $|n|\le300$. It also computes the symbols for every normalized representation in the existing form enumeration through $10^6$, excluding the separately treated prime 101. The five observed pairs of $s$-adic depth and unit exponent have the following counts.

| Depth | Exponent 0 | Exponent 1 | Exponent 2 |
|---|---:|---:|---:|
| 2 | 0 | 34,772 | 34,882 |
| 3 | 11,704 | 11,444 | 11,628 |

All 104,430 comparisons passed. These checks do not construct the required Lean instance.

Claudio Mattioni proposed the cubic comparison and directed the project. OpenAI Codex developed the argument, formalization and finite checks. Independent review is pending.
