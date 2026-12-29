# From the two binary forms to cubic reciprocity

**Proof draft, 29 December 2026.** Lean checks the argument from the general cubic Jacobi laws listed in [Jacobi](Level23/Jacobi.lean). All of these laws except the periodicity consequence of cubic reciprocity have been proved for the explicit symbol in [RationalSymbol](Level23/RationalSymbol.lean). Independent review is pending. The correspondence itself is classical.

## 1. The checked interface

Set $Q_1=x^2+xy+6y^2$, $Q_2=2x^2+xy+3y^2$. For a prime $p>3$ other than 23 write $R_p=\mathbb F_p[s]/(s^2+3)$. For a representation $Q_a(x,y)=p$ with $a=1,2$ set

$$
 X=2ax+y,\qquad Y=y,\qquad X^2+23Y^2=4ap .
$$

Then $p\nmid Y$ since otherwise $p$ divides both coordinates. Write

$$
 B=X-3sY,\qquad A=-4Y^2 B .
$$

The result [form_test](Level23/CubeTest.lean) is that $X_{\rm var}^3-X_{\rm var}-1$ has a root modulo $p$ exactly when $A$ is a cube in $R_p$. The ring may be a product of fields. The Lean proof treats both cases in coordinates, using $s^2=-3$. See [Cardano](Level23/Cardano.lean) for the factor $108+12sX/Y$, which differs from $A$ by the cube $(s/Y)^3$.

The [reciprocity_iff](Level23/Reciprocity.lean) theorem reduces the full prime comparison to the following assertion for every such $p$ and every representation.

- For $Q_1$, $A$ is a cube.
- For $Q_2$, $A$ is not a cube.

Lean handles $2,3,23$ separately. It also proves the existence and counts of representations at split primes, their disjointness and the complete nonsquare-discriminant case.

## 2. Normalization of the representation

At $p=101$, $Q_1(1,4)=101$ and $20^3-20-1=79\cdot101$. Disjointness and the checked equivalence above suffice. Assume henceforth $p\ne101$.

For $Q_1$ the coordinate $y$ is even, since odd $y$ would give an even value modulo 2. Divide $X,Y$ by 2. For $Q_2$, $Y$ and $X$ are both odd and we keep them unchanged. Continue to write $X,Y$ for the resulting coordinates. This normalization scales $A$ by a cube. Now

$$
 X^2+23Y^2=kp,\qquad
 k=1\ \text{or}\ 8,\qquad \gcd(X,Y)=1.
$$

Indeed a common prime divisor would have its square dividing $kp$, and both coordinates are odd when $k=8$. In the first case $X,Y$ have opposite parity.

We may arrange $3\nmid Y$ without using a supplementary reciprocity law at 3. If $3\mid Y$, replace $X+Y\sqrt{-23}$ by its product with

$$
 (3+2\sqrt{-23})^3=-801-130\sqrt{-23}.
$$

Now $X'=-801X+2990Y$, $Y'=-130X-801Y$ and $3\nmid Y'$. The parities are unchanged. Replace $k$ by $101^3k$. A new common prime divisor could only be 101, as the multiplier has norm $101^3$. Modulo 101 the original element is invertible by its norm, and the multiplier is nonzero, proving primitivity. In particular $p\nmid Y'$ and $101\nmid Y'$ by the norm equation. Modulo $p$, the ratio $X/Y$ is unchanged because $X'Y-XY'=130(X^2+23Y^2)$. Thus $A$ changes by the cube $(Y'/Y)^3$. In either normalization $k$ is a cube, $k^2\equiv1\bmod9$, and $X,Y$ are coprime.

## 3. Symbols

In $E=\mathbb Z[\omega]$, $\omega^2+\omega+1=0$, take $s=1+2\omega$. Reduction modulo $p$ gives $R_p$. Use the multiplicative cubic Jacobi symbol $(b/c)_3$ for coprime arguments, with $3\nmid N(c)$. On a prime factor $\pi$ of the denominator it is the cube root of unity congruent to $b^{(N\pi-1)/3}$ modulo $\pi$. We use the [classical cubic reciprocity law, Theorem 4](https://www.math.canterbury.ac.nz/~j.booher/expos/cubic_rec_promys.pdf) in its multiplicative form. For coprime numerators and denominators congruent to rational units modulo 3, interchanging them preserves the symbol. In our uses one argument is rational, and the other has norm coprime to that rational argument. Factor into primary primes and ignore signs, which are cubes. The only possible units congruent to rational units modulo 3 are the signs.

For a rational denominator $n$ prime to 3, rational units modulo $n$ have symbol 1 by conjugation. The same holds for $s$ because $s^2=-3$. Also

$$
 (\omega/n)_3=\omega^{(n^2-1)/3}.
$$

Indeed the exponents add modulo 3 over the prime factors, since each prime norm is $1\bmod3$.

Here $NB=kp+4Y^2$, and $NA\equiv (4Y^2)^3\bmod p$. Thus $A$ is a cube modulo $p$ exactly when $(A/p)_3=1$. For inert $p$ in $E$ this is the finite-field test. For $p=\pi\bar\pi$ the two symbols agree since conjugation inverts a cube root of unity and $A\bar A$ is a cube modulo $p$. Their product is then trivial exactly when both are trivial. Consequently it suffices to decide whether $(B/p)_3=1$.

## 4. Reciprocity and the correction at 3

Put $e=0$ in the opposite-parity case and $e=1$ in the odd-odd case. Let $d$ be the exponent of $s$ in $B$. As $3\nmid Y$ and $s^2=-3$, the valuations of $X$ and $3sY$ are respectively even and 3. In general $d=0,2,3$ according as $3\nmid X$, $3\parallel X$, or $9\mid X$. In the normalized case $3\mid X$, because $X^2-Y^2$ is nonzero modulo 3 while $Y^2=1$ there. Thus only depths 2 and 3 occur. Write

$$
 \delta=\frac{B}{2^e s^d}=\omega^u\gamma,\qquad
 \gamma\equiv\pm1\bmod 3 .
$$

Indeed $B=(X-3Y)-6Y\omega$ has the asserted exact 2-part, and the six units of $E$ exhaust the six invertible classes modulo 3. We can choose $u=0$ if $3\nmid X$, since $B\equiv X\bmod3$ then. The norm of $\gamma$ is coprime to $2Yp$. For odd primes dividing $Y$ this uses primitivity, for 2 the exact 2-part, and for $p$ the formula for $NB$. As $kp\equiv-4Y^2\bmod\gamma$, we also have coprimality with $k$.

The factors $2,s$ have trivial symbol over $p$. Apply reciprocity twice, using that $k$ and $-1$ are cubes.

$$
\begin{aligned}
 (B/p)_3
 &= (\omega/p)_3^u(p/\gamma)_3\\
 &= (\omega/p)_3^u(2Y/\gamma)_3^2\\
 &= \omega^{u(p^2+1-8Y^2)/3}(\delta/(2Y))_3^2 .
\end{aligned}
$$

The prefactor is 1. If $3\mid X$ the norm equation gives $p^2\equiv 7Y^4\bmod9$, since $k^2\equiv1\bmod9$. For $Y^2=1,4,7\bmod9$ we have $7Y^4+1-8Y^2\equiv0\bmod9$. Otherwise $u=0$.

## 5. The test at 2

We have $(\delta/Y)_3=1$ since $B\equiv X\bmod Y$ and the removed factors have trivial symbol over $Y$. When $e=1$, $Y$ is odd, so division by 2 here is legitimate. In $E/(2)=\mathbb F_4$ the symbol is trivial exactly for residue 1. Since $s\equiv 1\bmod2$, the residue of $\delta$ is that of $B/2^e$.

- For $Q_1$ this residue is 1 by opposite parity.
- For $Q_2$, $B/2=(X-3Y)/2-3Y\omega$ has odd $\omega$-coefficient. Its residue is either $\omega$ or $\omega^2$.

Thus $(B/p)_3=(\delta/2)_3^2$ gives exactly the two required answers. This concludes the mathematical argument conditional only on the classical inputs above.

## What remains to formalize

[Normalize](Level23/Normalize.lean) and [ReductionLaw](Level23/ReductionLaw.lean) check the reduction through Section 2. In Lean the multiplier is recorded separately as $m=1$ or $101$, so the norm equation reads $X^2+23Y^2=km^3p$ with $k=1$ or $8$. The theorem `via_reduced_law` has the remaining normalized statement as an explicit hypothesis. [Correction](Level23/Correction.lean) verifies the divisibility by 9 in Section 4 when 3 divides $X$.

[AtTwo](Level23/AtTwo.lean) checks the last residue calculation by expanding cubes in the basis $(1,\omega)$ modulo 2. The proposition `Level23.Transfer` compares the two cube tests. [Primary](Level23/Primary.lean) constructs the integral coordinates after removing the 2-part and the exact power of $s$, and rotates them to a primary associate. [Primitive](Level23/Primitive.lean) verifies the coprimalities and the congruence modulo its norm. [Jacobi](Level23/Jacobi.lean) derives `Transfer` and hence the all-prime identity **conditional on** `Level23.Eisenstein.Laws`. The implementation in [RationalSymbol](Level23/RationalSymbol.lean) supplies all fields except `period`. Its theorem `comparison_of_periodicity` takes just the proposition `Periodicity` as input. See [the field-by-field account](Jacobi.md).

One potential source for the classical law is [Tau Ceti's prime-against-integer theorem](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/NumberField/Cyclotomic/Three/CubicReciprocity.lean). It is not imported here. Connecting that proof requires compatible toolchains, a bridge between the two descriptions of the quadratic algebra, extension to primary composite arguments, and the local calculations above.

## Independent finite check

Run `python3 verify_form_law.py` in this directory. The script enumerates all representations in the stated range by completing the square. Dividing $A$ by $(2Y)^3$ gives a norm-one element $w=(-X+3sY)/(2Y)$. In the split case the norm-one group consists of $(z,z^{-1})$ and has order $p-1$. In the inert case it is cyclic of order $p+1$ and the norm of any cube root of $w$ must be 1, since $3\nmid p-1$. Thus in both cases the cube test on this group of order $n$ is $w^{n/3}=1$. This computation is separate from Lean and uses no cubic root counts.

Through $10^6$ the check covered 78,495 primes greater than 3 other than 23. Of these 13,032 were principal, 26,153 secondary and 39,310 inert. All 104,434 representations passed. This finite check does not imply the universal statement.

The additional script `python3 verify_move.py` checks the transformation on all 104,430 representations outside the exceptional prime 101. It uses the change of variables 52,068 times, verifies primitivity and the correction at 3 and checks that the predicted residue at 2 gives the same answer as the original cube test.

Claudio Mattioni proposed the cubic comparison and directed the project. OpenAI Codex developed the proof draft, software and checks.
