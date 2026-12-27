#!/usr/bin/env python3
"""Exact finite illustrations of Sections 4 and 5. Python 3.10+, no dependencies."""

from collections import Counter
from fractions import Fraction
from itertools import count, islice, product
from math import gcd, isqrt, lcm


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def split_residues(r, t):
    """Check the order-t residue character x -> x^((r-1)/t) at a split prime."""
    root = next(x for x in range(1, r) if (x*x + 2) % r == 0)
    # a+b*sqrt(-2) -> (a+b*root,a-b*root) is invertible modulo r.
    assert (2*root) % r and (r-1) % (2*t) == 0
    values = Counter(pow(x, (r-1)//t, r) for x in range(1, r))
    assert pow(-1, (r-1)//t, r) == 1
    assert len(values) == t and set(values.values()) == {(r-1)//t}
    assert all(pow(x, t, r) == 1 for x in values)
    # A_r is the ratio of the two characters. Identify the cyclic image
    # with t-th roots of unity, using additive exponents modulo t.
    lists = ([pow(g, i, r) for i in range(t)] for g in values)
    roots = next(v for v in lists if len(set(v)) == t)
    assert set(roots) == set(values)
    ratios = Counter()
    for x, y in product(range(t), repeat=2):
        a = (x-y) % t
        ratios[a] += 1
        assert roots[a]*roots[y] % r == roots[x]
        # Its quadratic power comes from the residue norm (product).
        assert pow(roots[a], t//2, r) == pow(roots[x]*roots[y], t//2, r)
    assert set(ratios.values()) == {t} and len(ratios) == t
    return tuple(ratios)


def density(pairs, t):
    # Both traces are z + z^(-1), so equality means equal or opposite
    # exponents. At inert primes both vanish. All split rows are uniform.
    bad = sum(x != y and (x+y) % t != 0 for x, y in pairs)
    return Fraction(bad, 2*len(pairs))


def realization():
    orders = {2: 2, 3: 6, 4: 4, 9: 18}
    step = 8*lcm(*orders.values())
    p, q = islice((r for r in count(1+step, step) if prime(r)), 2)
    assert (p, q) == (577, 1153)
    print(f"First primes 1 mod {step}: {p}, {q}. Common level {8*p*p*q*q}.")
    for n, m in orders.items():
        t = 2*m
        rows = list(product(split_residues(p, t), split_residues(q, t)))
        # Inertia at the conjugate prime negates the exponent. The two
        # coefficient pairs describe theta and theta*eta, respectively.
        c, d = (1, 1+m) if n % 2 == 0 else (1+m, 1+m)
        assert all(t//gcd(t, k) == t for k in (1, c, d))
        pairs, joint = [], set()
        for x, y in rows:
            a, b = (x+y) % t, (c*x+d*y) % t
            lam = (2*a) % t
            eta = (m*y if n % 2 == 0 else (m//2)*lam) % t
            assert (b-a) % t == eta and 2*eta % t == 0
            pairs.append((a, b))
            joint.add((lam, eta))
        assert len({u for u, _ in joint}) == m
        assert len(joint) == (2*m if n % 2 == 0 else m)
        prob = density(pairs, t)
        assert prob == Fraction(n-1, 4*n)
        print(f"n={n}: inertia order {t}, {len(rows)} split rows, disagreement {prob}")
        if n == 9:
            cubics = [((12*(x+y)) % t, (12*(x-y)) % t) for x, y in rows]
            assert t//gcd(t, 12) == 3 and len(set(cubics)) == 9
            assert density(cubics, t) == Fraction(2, 9)
            print("Independent cubic pair: inertia order 3, disagreement 2/9")


def reduced_forms(p):
    """Reduced positive definite forms of fundamental discriminant -p."""
    assert prime(p) and p % 4 == 3
    for a in range(1, isqrt(p//3)+1):
        for b in range(-a+1, a+1):
            c, rem = divmod(b*b+p, 4*a)
            if not rem and (a < c or (a == c and b >= 0)):
                yield a, b, c


def prime_levels():
    assert [(a,b) for a,b,c in reduced_forms(23)] == [(1,1), (2,-1), (2,1)]
    p = 4027
    assert len(list(reduced_forms(p))) == 9
    for x, r in [(69, 13), (125, 17)]:
        # (x+sqrt(-p))/2 = (x-1)/2 + w, w=(1+sqrt(-p))/2.
        # The coefficient of w is 1, so no rational prime divides it.
        assert x % 2 and prime(r) and x*x+p == 4*r**3 and p % r
    # No prime ideal in question or product with either conjugate can
    # be principal. Nonrational norms are >= p/4, rational norms squares.
    for norm in (13, 17, 13*17):
        assert 4*norm < p and isqrt(norm)**2 != norm
    print("Class groups: -23 has order 3, -4027 has two independent classes of order 3.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    realization()
    prime_levels()
