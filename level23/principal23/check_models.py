"""Exact compact averages for the level-23 principal series, independent of Lean."""
from collections import Counter
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "unitary23"))
from radial import check, eta_coefficients, primes, roots, SQUARES

BOUND = 10000
DEPTH = 24
# Powers of z = exp(pi i / 3), represented in the integral basis 1, z.
POW = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
# Exponents of the two Satake roots for the three unramified splitting types.
TYPES = {0: (2, 4), 1: (0, 3), 3: (0, 0)}


def histogram(p, n):
    """Primitive rows modulo p^n, up to multiplication by a unit.

    In the charts (x,1) and (1,py), m is the common p-adic valuation of
    the bottom row after right multiplication by diag(p^n,1).
    """
    yield 0, p**n
    for m in range(1, n):
        yield m, (p-1)*p**(n-m-1)
    yield n, 1


def direct_histogram(p, n):
    hist = Counter()
    q = p**n
    for x in range(q):
        hist[0] += 1
    for y in range(q//p):
        m = 1
        while m < n and y % p == 0:
            y //= p
            m += 1
        hist[m] += 1
    return hist


def unramified():
    coeff = eta_coefficients(BOUND)
    hist = Counter()
    direct = rows = 0
    for p in primes(BOUND):
        if p == 23:
            continue
        r = roots(p)
        hist[r] += 1
        a, b = TYPES[r]
        chi = 1 if p % 23 in SQUARES else -1
        check(POW[(a+b) % 6] == (chi, 0), (p, r))
        prev, cur = p+1, p*coeff[p]
        for n in range(1, DEPTH+1):
            if n > 1:
                prev, cur = cur, coeff[p]*cur - chi*prev
            counts = dict(histogram(p, n))
            check(sum(counts.values()) == p**(n-1)*(p+1), (p, n))
            if p**n <= 50000:
                check(direct_histogram(p, n) == counts, (p, n, counts))
                direct += 1
                rows += sum(counts.values())
            for i, j in [(a, b), (b, a)]:
                # The scaled integrand is p^m * alpha^(n-m) * beta^m.
                x = y = 0
                for m, size in counts.items():
                    u, v = POW[(i*(n-m)+j*m) % 6]
                    w = size*p**m
                    x += w*u
                    y += w*v
                check((x, y) == (p**(n-1)*cur, 0), (p, n, i, j, x, y))
    print("Good primes", sum(hist.values()), "bound", BOUND, "by root count", sorted(hist.items()))
    print("Unramified compact averages, both orderings", 2*DEPTH*sum(hist.values()))
    print("Unramified explicit projective quotients", direct, "rows enumerated", rows)


def primitive_rows(p, n):
    for x in range(p**(n+1)):
        yield x, 1
    for y in range(p**n):
        yield 1, p*y


def section(c, d):
    """Standard section without the factor sqrt(|det|_23)."""
    if not d:
        return 0
    q = 1
    while d % 23 == 0:
        q *= 23
        d //= 23
    if c % (23*q):
        return 0
    return q if d % 23 in SQUARES else -q


def ramified():
    p = 23
    checked = 0
    for n in range(4):
        rows = (p+1)*p**n
        t = p**n
        for swapped in [False, True]:
            norm = diagonal = weyl = 0
            for c, d in primitive_rows(p, n):
                if swapped:
                    # F'(g) = omega(det g) F(gW), W = [[0,1],[p,0]].
                    # Pairing introduces an additional factor 1/p, and
                    # the determinant of the reflection has character -1.
                    base = section(p*d, c)
                    diagonal += base*section(p*d, t*c)
                    weyl -= base*section(p*t*c, d)
                else:
                    base = section(c, d)
                    diagonal += base*section(t*c, d)
                    weyl += base*section(d, t*c)
                norm += base*base
                checked += 1
            denominator = rows*(p if swapped else 1)
            check(norm*24 == denominator, (n, swapped, "mass", norm))
            check(diagonal == norm, (n, swapped, "diagonal", diagonal, norm))
            check(weyl == 0, (n, swapped, "Weyl cell", weyl))
    print("At 23, rows with ordering", checked, "exponents 0 to 3")
    print("Both masses 1/24, scaled diagonal coefficients 1, Weyl coefficients 0")


if __name__ == "__main__":
    unramified()
    ramified()
    print("Discrepancies 0")
