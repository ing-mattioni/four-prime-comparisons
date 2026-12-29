# Do infinitely many symmetric powers defeat every single coefficient test?

Let $a$ be a nonzero complex number with $a+a^{-1}$ real. Write $D=(a,a^{-1})$ and let $S_m$ be the multiset of $a^{m-2i}$ for $0\le i\le m$. A tensor product lists all pairwise products with multiplicities. Number the following blocks from 0 to 8, where the first is a singleton.

$$
(1),\ D,\ S_2,\ S_3,\ S_4,\ D\otimes S_2,\ D\otimes D,\ D,\ S_2.
$$

Let $M$ be the adjacency matrix of the path $0,1,\ldots,7$ with one extra edge joining 5 to 8. Put $v_0=e_0$, $v_1=e_1$ and $v_{m+2}=Mv_{m+1}-v_m$, with coordinate vectors $e_i$. Take $(v_m)_i$ copies of block $i$ to obtain $C_m$. These multiplicities are nonnegative and the total size is $m+1$. For a multiset $L$, write $P_L(X)=\prod_{u\in L}(1-uX)$.

**Are there infinitely many integers $m\ge5$ such that for every $1\le j\le m$ there exists an admissible $a$, allowed to depend on $j$, with**

$$
 [X^j]P_{S_m}=[X^j]P_{C_m}\quad\text{and}\quad P_{S_m}\ne P_{C_m}\,?
$$

## Motivation and status

The [December 28 local note](../lean/notes/Sharp-local-comparison.pdf) leaves open the use of a selected higher Euler coefficient. Its two-coefficient bound means that simultaneous agreement for indices 1 and 2 always forces equality. Only the diagonal is needed here, since the paired off-diagonal case always gives equality. Our [December 29 follow-up](Single-coefficient.pdf) classifies index 2, proves that degree 16 defeats every index and asks the infinitude question above. Of degrees 5 through 42, only 16 does so by [exact real-root isolation](checks.txt). Each fixed degree is decidable by integer polynomial arithmetic. The unresolved issue is the behavior as the degree grows.

Proposed within the ing-mattioni project directed by Claudio Mattioni. Question, calculations and exposition developed with OpenAI Codex. Priority is unconfirmed.
