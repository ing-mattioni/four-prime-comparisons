"""Supplementary exact computations for Sections 2, 4, 7, 8 and 10.
Run with standard Python 3.10+ without -O. These are illustrative finite checks.
"""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise SystemExit("Use Python without -O.")


def mul(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


def product(factors):
    out = (1,)
    for f in factors:
        out = mul(out, f)
    return out


def substitute(poly, c):
    return tuple(v * c**j for j, v in enumerate(poly))


def cycles(degrees):
    return product((1,) + (0,)*(f-1) + (-1,) for f in degrees)


def points(degrees, p, r, n):
    return sum(f for f in degrees if n % f == 0) * sum(p**(j*n) for j in range(r+1))


def newton(trace):
    b = [1]
    for n in range(1, len(trace)+1):
        a = -sum(b[n-i] * trace[i-1] for i in range(1, n+1))
        assert a % n == 0
        b.append(a//n)
    return tuple(b)


def residue_lists(budget, start=1):
    yield ()
    for d in range(start, budget+1):
        for tail in residue_lists(budget-d, d):
            yield (d,) + tail


def compute():
    p = 11
    for m, D, c, typ, mult, expected in [
        (115, -2951, -2, 2, (2,2,2), (0,732)),
        (127, -3599, 2, 1, (1,1,1,1,1,1), (72,732)),
    ]:
        assert 4-27*m*m == p*p*D
        assert all(D % (a*a) for a in range(2, isqrt(abs(D))+1))
        def f(x):
            return x**3-x-m
        lifts = tuple(sum(f(x) % p**n == 0 for x in range(p**n)) for n in (1,2,3))
        assert lifts == (2,12,1 if m == 115 else 23)
        assert all(f(c+p*y)==p*p*(-1+y+3*c*y*y+p*y**3) for y in range(p*p))
        sign = 1 if any((x*x-D) % p == 0 for x in range(p)) else -1
        assert typ == (1 if sign == 1 else 2)
        trace = 1+sign
        plane = (1, -trace, sign)
        twist = substitute(plane, Fraction(1,p))
        assert (1,-twist[1],twist[1]**2-twist[2]) == (1,Fraction(trace,p),Fraction(trace**2-sign,p*p))
        determinant = product(((1,-1),(1,-sign),plane,plane))
        assert cycles(mult) == determinant
        counts = tuple(points(mult,p,1,n) for n in range(1,13))
        assert counts[:2] == expected
        assert newton(counts) == mul(determinant,substitute(determinant,p))
        print(f"m={m}, D={D}, root counts={lifts}, trace={trace}, projective counts={counts[:2]}")
    for p, q in ((11,61),(61,11)):
        assert p*q == 27*5**2-4 and pow(p,(q-1)//2,q)==q-1
    print("Both ramified uniformizer values at level 671 are -1.")
    data = list(residue_lists(8))
    for p in (2,3,11):
        for r in range(4):
            signatures = {tuple(points(ds,p,r,n) for n in range(1,9)) for ds in data}
            assert len(signatures) == len(data)
    print(f"Distinguished {len(data)} degree multisets of total size at most 8 in each of 12 tests.")


if __name__ == "__main__":
    compute()
