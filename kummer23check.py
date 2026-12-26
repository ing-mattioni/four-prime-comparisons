#!/usr/bin/env python3
"""Kummer computation for H, the splitting field of X^3-X-1.

No external packages. Columns are (-1, 2, gamma, delta, t1, t2, d1, d2):
t1,t2,t3 are the ordered roots, d_i = 3*t_i^2-1, delta is the alternating
product of root differences and gamma = (3+delta)/2. A bit is 1 iff the
indicated element is nonsquare in the residue field. The script enumerates
all residue embeddings, groups them into primes using Frobenius, and
computes the kernel of the two evaluations at primes above 13.
"""

from itertools import permutations, product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


class Field:
    """F_p[T]/(T^d - sum(relation[i]*T^i)), d in {2,3}."""

    def __init__(self, p, degree):
        self.p = p
        self.d = degree
        self.q = p**degree
        if degree == 3:
            self.relation = (1, 1, 0)
        else:
            # 2 and 3 are nonsquares mod 5 and 7 respectively.
            self.relation = ({5: 2, 7: 3}[p], 0)
        # In these degrees no linear factor is equivalent to irreducibility.
        check(all((x**degree - sum(a*x**i for i, a in enumerate(self.relation)))
                  % p for x in range(p)), "irreducible modulus")
        self.zero = self.constant(0)
        self.one = self.constant(1)

    def constant(self, n):
        return (n % self.p,) + (0,) * (self.d - 1)

    def add(self, x, y):
        return tuple((a + b) % self.p for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple((a - b) % self.p for a, b in zip(x, y))

    def mul(self, x, y):
        z = [0] * (2 * self.d - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i + j] += a * b
        for k in range(len(z) - 1, self.d - 1, -1):
            for j, b in enumerate(self.relation):
                z[k - self.d + j] += b * z[k]
        return tuple(a % self.p for a in z[:self.d])

    def power(self, x, n):
        t = self.one
        while n:
            if n % 2:
                t = self.mul(t, x)
            x = self.mul(x, x)
            n //= 2
        return t

    def bit(self, x):
        s = self.power(x, (self.q - 1) // 2)
        check(s in (self.one, self.constant(-1)), "nonzero residue")
        return int(s != self.one)

    def roots(self):
        return [x for x in product(range(self.p), repeat=self.d)
                if self.sub(self.power(x, 3), x) == self.one]


def characters(f, roots):
    x, y, z = roots
    mul, sub, add, c = f.mul, f.sub, f.add, f.constant
    delta = mul(mul(sub(x, y), sub(y, z)), sub(x, z))
    check(mul(delta, delta) == c(-23), "discriminant")
    gamma = mul(add(c(3), delta), c((f.p + 1) // 2))
    check(mul(gamma, sub(c(3), gamma)) == c(8), "norm of gamma")
    d1, d2, d3 = [sub(mul(c(3), mul(t, t)), f.one) for t in roots]
    check(mul(mul(x, y), z) == f.one, "root norm")
    check(mul(mul(d1, d2), d3) == c(23), "derivative norm")
    return tuple(map(f.bit, (c(-1), c(2), gamma, delta, x, y, d1, d2)))


def rows(p, degree):
    f = Field(p, degree)
    roots = f.roots()
    check(len(roots) == 3, "splitting field")
    embeddings = set(permutations(roots))
    result = []
    while embeddings:
        start = min(embeddings)
        row = characters(f, start)
        roots = start
        for _ in range(degree):
            check(roots in embeddings, "Frobenius orbit size")
            embeddings.remove(roots)
            check(characters(f, roots) == row, "consistent conjugate residues")
            roots = tuple(f.power(t, p) for t in roots)
        check(roots == start, "Frobenius period")
        result.append(row)
    return sorted(result)


def bits(x):
    return "".join(map(str, x))


def kernel(matrix):
    """Exhaustively find all vectors orthogonal to the given binary rows."""
    return {v for v in product(range(2), repeat=8)
            if all(sum(x*y for x, y in zip(v, r)) % 2 == 0 for r in matrix)}


if __name__ == "__main__":
    print("Columns: -1  2  gamma  delta  theta1  theta2  d1  d2")
    blocks = {}
    for p, degree in ((3, 3), (13, 3), (5, 2), (7, 2)):
        blocks[p] = rows(p, degree)
        print(f"p={p:2}, degree {degree}:", " ".join(map(bits, blocks[p])))
    matrix = sum(blocks.values(), [])
    check(len(matrix) == 10 and len(kernel(matrix)) == 1, "rank 8")
    print("All 10 rows have rank 8 over F_2.")
    subset = sum((blocks[p][:2] for p in (3, 13, 5, 7)), [])
    check(len(kernel(subset)) == 1, "first two rows at each prime")
    print("First two rows at each prime already have rank 8.")
    annihilator = kernel(blocks[13])
    check(annihilator == {v for v in product(range(2), repeat=8)
                         if v[1] == v[2] == 0}, "annihilator at 13")
    print("Annihilator at 13: span(-1, delta, theta1, theta2, d1, d2).")
