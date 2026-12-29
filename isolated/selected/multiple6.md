# The quadratic Euler coefficient in degrees divisible by six

Let $m=6q$ with $q\ge 1$. Use the aligned local parameters and prescribed
candidate in the main paper. Write the Euler polynomial as
$\prod_i(1-\alpha_i X)$, so that its quadratic coefficient is
$e_2=\sum_{i<j}\alpha_i\alpha_j$.

**Proposition.** Uniformly over aligned pairs with real normalized traces,
agreement of the quadratic coefficients alone forces full Euler polynomial
equality precisely in the following cases.

| Parity of $q$ | Successful range | First failure in this parity |
| --- | --- | --- |
| Odd | $1\le q\le 63$ | $m=390$ |
| Even | $2\le q\le 68$ | $m=420$ |

Every other $q$ admits a tempered diagonal counterexample with squared
trace strictly between zero and one. For example, the test fails at
$m=390$ and succeeds again at $m=396$. This is a local statement about
the prescribed candidate.

## Reduction to one polynomial

The local obstruction theorem in the main paper settles all off-diagonal
pairs. On the diagonal put $x=a+a^{-1}\in\mathbb R$ and $t=x^2$.
For a positive multiple of six, full equality holds exactly at
$t\in\{0,1,4\}$ by that theorem.

Let $P_j(t)$ be the trace of the true symmetric power of degree $2j$.
The eigenvalues $a^{2i}$ for $-j\le i\le j$ give

$$
P_0=1,\qquad P_1=t-1,\qquad P_{j+1}=(t-2)P_j-P_{j-1}.
$$

Put $\delta=q\bmod 2\in\{0,1\}$. The diagonal candidate trace has degree
at most two in $t$, since its weights are drawn from $0,\pm 2,\pm 4$.
Its values at $0,1,4$ are $(-1)^q,1,6q+1$ respectively. Interpolation gives

$$
T(t)=1+\frac q2 t(t-1)-\frac{\delta}{2}(t-1)(t-4).
$$

Squaring the eigenvalues replaces $t$ by $g(t)=(t-2)^2$. By Newton's
identity, for either trace polynomial $F$ the quadratic coefficient is

$$
E(F)(t)=\frac{F(t)^2-F(g(t))}{2}.
$$

Define $D_q=E(P_{3q})-E(T)$. Its three known roots allow the exact division

$$
H_q(t)=\frac{D_q(t)}{t(t-1)(t-4)}.
$$

The polynomial $D_q$ is monic integral of degree $6q-1$. Indeed $P_j$
is monic of degree $j$, with next coefficient $-(2j-1)$ for $j\ge 1$.
The leading terms in $P_j^2-P_j\circ g$ cancel and the next coefficient
is $2$. Integrality follows by reducing the numerator of $E(F)$ modulo
two. The candidate term has degree at most four.

## Successful degrees

The accompanying script certifies $H_q(t)>0$ for every real $t\ge 0$
in the 66 cases in the table. The calculation uses integer polynomial
arithmetic throughout. Here are the details for reproducing the certificate.

First compute $H_q$ by the recurrence, Newton's identity and division,
checking the three remainders. Every coefficient of $H_q(4+4y)$ is
strictly positive. This covers $t\ge 4$.

For a closed interval $[u,v]$ and $n=\deg H_q=6q-4$, form

$$
R_{u,v}(y)=(1+y)^n H_q\left(\frac{u+vy}{1+y}\right).
$$

These coefficients are the Bernstein coefficients multiplied by the
positive binomial weights. Strict positivity of every coefficient proves
positivity on $[u,v]$. The constant and leading coefficients give the two
endpoint values. Start with $[0,4]$. When the coefficient test is
inconclusive, bisect the interval. Writing $R=R_{u,v}$, the two child
polynomials, each scaled by $2^n$, are

$$
(2+y)^n R\left(\frac{y}{2+y}\right),\qquad R(1+2y).
$$

In the script, reversing the coefficient vector, translating by one and
reversing again implements $p\mapsto(1+y)^n p(y/(1+y))$. The other
operations are translations and scalings. This also constructs the
initial vector from $p(y)=H_q(4y)$. The procedure terminates with
890 certified subintervals across the 66 cases, at most 19 per case and
maximum bisection depth seven. This proves that $D_q$ vanishes on the
nonnegative axis precisely at the three full equality points.

## Counterexamples in all other degrees

For $0<t<4$, put $t=4\cos^2\theta$ with $0<\theta<\pi/2$. Inserting
$P_{3q}(t)=\sin((6q+1)\theta)/\sin\theta$ into Newton's identity gives

$$
E(P_{3q})(t)=
\frac{\sin((6q+1)\theta)\sin(6q\theta)}{\sin\theta\,\sin(2\theta)}.
$$

At $t=1$ the angle is $\pi/3$ and $d\theta/dt=-1/(2\sqrt3)$.
The derivative of the last display with respect to $t$ is $-2q$ there.
Since $g(1)=1$ and $g'(1)=-2$, the candidate derivative is
$2T'(1)=q+3\delta$. Hence

$$
D_q(1)=0,\qquad D'_q(1)=-3(q+\delta)<0.
$$

Thus $D_q$ is positive just to the left of one. A single negative value at
$0<t<1$ gives a root strictly between that value of $t$ and one.

For the infinite range take $t=3/4$. The product-to-sum identity bounds
the true coefficient by

$$
E(P_{3q})(3/4)
\le \frac{1+\cos\theta}{2\sin\theta\,\sin(2\theta)}
=\frac{1}{\sqrt3-3/4}<\frac{21}{20}.
$$

Direct substitution gives

$$
E(T)(3/4)=
\begin{cases}
3q(3q-214)/2048 & q\ \text{even},\\
3(q-65)(3q+7)/2048 & q\ \text{odd}.
\end{cases}
$$

The first expression exceeds $21/20$ at $q=76$, the second at $q=69$,
and each increases thereafter. For the five remaining cases the script
checks the sign of the integer $256^{6q-1}D_q(b/256)$.

| $q$ | $65$ | $67$ | $70$ | $72$ | $74$ |
| --- | --- | --- | --- | --- | --- |
| $b$ | $176$ | $172$ | $188$ | $178$ | $174$ |
| Sign | $-$ | $-$ | $-$ | $-$ | $-$ |

The intermediate value theorem now gives the required root $t_*$. Taking
$a=e^{i\theta_*}$ with $2\cos\theta_*=\sqrt{t_*}$ on both sides gives the
tempered diagonal example. Its trace is an algebraic integer since
$D_q(x^2)$ is monic integral.

## Reproduction

Run the following command in this directory with Python 3 and assertions
enabled. Only the standard library is needed.


```sh
python3 multiple6.py
```
