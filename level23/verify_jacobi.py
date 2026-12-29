"""Finite audit of the cubic Jacobi reduction in the basis (1, omega).

For a prime q != 3 put w = z/conjugate(z). The product of the two
split symbols is w^((q-1)/3). In the inert field conjugation is
Frobenius, so z^((q^2-1)/3) = w^(-(q+1)/3). Read the exponent of omega.
No factoring of ideals, reciprocity, or root-count computation is used.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
import sys
import verify_form_law as forms


def norm(z):
    a, b = z
    return a*a-a*b+b*b


def mul(z, w, q):
    a, b = z
    c, d = w
    return (a*c-b*d) % q, (a*d+b*c-b*d) % q


def prime_symbol(z, q):
    assert q > 1 and q % 3 and norm(z) % q
    a, b = z
    inv = pow(norm(z), -1, q)
    w = mul(z, (a*inv, b*inv), q)
    if q % 3 == 2:
        w = ((w[0]-w[1]) % q, -w[1] % q)
    e = (q+1)//3
    r = (1, 0)
    while e:
        if e & 1:
            r = mul(r, w, q)
        w = mul(w, w, q)
        e //= 2
    return [(1, 0), (0, 1), (q-1, q-1)].index(r)


@lru_cache(maxsize=4096)
def factors(n):
    assert n > 0 and n % 3
    out = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            out.append(d)
        d += 1 if d == 2 else 2
    if n > 1:
        out.append(n)
    return tuple(out)


def symbol(z, n):
    return sum(prime_symbol(z, q) for q in factors(abs(n))) % 3


def check_period():
    count = 0
    for c in range(-10, 11):
        for d in range(-9, 10, 3):
            if c % 3 == 0:
                continue
            z = (c, d)
            N = norm(z)
            seen = {}
            for n in range(-300, 301):
                if gcd(n, 3*N) != 1:
                    continue
                j = symbol(z, n)
                assert seen.setdefault(n % N, j) == j
                count += 1
    print("Primary numerator and denominator pairs:", count)


cases = Counter()


def audit(X, Y, p):
    expected = forms.cube_test(X, Y, p)
    if p == 101:
        return expected
    f = 2 if (X*X+23*Y*Y) == 8*p else 1
    if f == 1:
        assert X % 2 == Y % 2 == 0
        X, Y = X//2, Y//2
    m = 1
    if Y % 3 == 0:
        X, Y = -801*X+2990*Y, -130*X-801*Y
        m = 101
    assert X*X+23*Y*Y == (f*m)**3*p
    a, b = (X-3*Y)//f, -6*Y//f
    # Divide by s successively, independently of the formulas in strip_exists.
    depth = 0
    while (a+b) % 3 == 0:
        a, b = (2*b-a)//3, (b-2*a)//3
        depth += 1
    assert depth in (0, 2, 3)
    delta = (a, b)
    u = 0
    while b % 3:
        a, b = b-a, -a
        u += 1
        assert u <= 2
    gamma = (a, b)
    N = norm(gamma)
    assert a % 3 and gcd(N, 6*Y*p*f*m) == 1
    assert (2*Y)**2 % N == (-(f*m))**3*p % N
    assert prime_symbol(gamma, p) == 2*symbol(gamma, 2*Y) % 3
    assert u*(p*p+1-8*Y*Y) % 9 == 0
    assert symbol(delta, Y) == 0
    jp = prime_symbol(delta, p)
    assert jp == 2*prime_symbol(delta, 2) % 3
    assert (jp == 0) == expected
    cases[depth, u] += 1
    return expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_period()
    forms.verify(int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000, audit)
    print("Cases by (depth, rotation):", sorted(cases.items()))
    print("Representations outside p=101:", sum(cases.values()))
