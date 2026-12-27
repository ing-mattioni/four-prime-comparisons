#!/usr/bin/env python3
"""Independent finite checks for the weight-one trace spectrum (Python 3.10+).

Run python3 check_spectrum.py [maximum joint character image order].
No package dependencies or external files. All comparisons are exact.
These checks illustrate the proofs; none extrapolates from bounded data.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod
import sys


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@lru_cache(None)
def cyclotomic(n):
    """Coefficients of Phi_n, low to high, by monic long division."""
    p = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        q = cyclotomic(d)
        quotient = [0] * (len(p) - len(q) + 1)
        for i in reversed(range(len(quotient))):
            a = quotient[i] = p.pop()
            for j, b in enumerate(q[:-1]):
                p[i + j] -= a * b
        assert not any(p)
        p = quotient
    return tuple(p)


@lru_cache(None)
def powers(n):
    """Coordinates of 1, zeta_n, ..., zeta_n^(n-1) in a power basis."""
    p = cyclotomic(n)
    v = [1] + [0] * (len(p) - 2)
    result = []
    for _ in range(n):
        result.append(tuple(v))
        v = [x - y * v[-1] for x, y in zip([0] + v[:-1], p)]
    assert tuple(v) == result[0]
    return result


@lru_cache(None)
def trace_equal(n, x, y, z):
    # Divide all four eigencharacters by theta_2. Exponents are in Z/n.
    # alpha=theta_1/theta_2, beta=theta_1/bar(theta_2), delta=det_1/det_2.
    w = powers(n)
    return all(a + b == c + d for a, b, c, d in
               zip(w[x], w[(z - y) % n], w[0], w[(x - y) % n]))


def joint_images(n):
    """Enumerate involution-stable subgroups of (Q/Z)^3 of order exactly n.

    Use triangular generators u,v,w with a*u=0, b*v=r*u, c*w=s*u+t*v.
    The orders of the successive coordinate projections (z,y,x) are c,b,a.
    Choosing lifts with t,s mod c and r mod b accounts for changing a lift
    by an earlier generator. Coordinates are scaled by n=abc.
    """
    for a in divisors(n):
        for b in divisors(n // a):
            c = n // (a * b)
            for r in range(b):
                base = [(i*b*c + j*r*c, j*a*c) for i in range(a) for j in range(b)]
                for s, t in product(range(c), repeat=2):
                    # T(x,y,z)=(z-x,z-y,z). It suffices that (1,1,2)/c
                    # lies in the group since this is T(w)+w.
                    wx, wy = s*b + r*t, t*a
                    if (a*b - 2*wy) % (a*c):
                        continue
                    j = (a*b - 2*wy) // (a*c)
                    if (a*b - 2*wx - j*r*c) % (b*c):
                        continue
                    points = {((x+k*wx) % n, (y+k*wy) % n, k*a*b)
                              for x, y in base for k in range(c)}
                    assert len(points) == n
                    assert all(((z-x) % n, (z-y) % n, z) in points for x, y, z in points)
                    yield points


def support(n):
    return F(n - 1, 4*n)


def check_dihedral(bound):
    counts, small = Counter(), Counter()
    for n in range(1, bound + 1):
        seen = set()
        for points in joint_images(n):
            key = frozenset(points)
            assert key not in seen
            seen.add(key)
            counts["stable"] += 1
            L = [((x+y-z) % n, (y-x) % n, x, y, z) for x, y, z in points]
            m, m2, a, b, e = (len(set(c)) for c in zip(*L))
            if min(m, m2) == 1:
                continue
            counts["irreducible"] += 1
            p = F(sum(not trace_equal(n, x, y, z) for x, y, z in points), 2*n)
            if p == 0:
                assert a == 1 or b == 1
                continue
            same = all(u == v for u, v, *_ in L)
            inverse = all((u + v) % n == 0 for u, v, *_ in L)
            if same or inverse:
                d = a if same else b
                if m == 2:
                    kind = "V4"
                    index = len({x for u, v, x, y, z in L if u == 0})
                    assert p == support(index)
                else:
                    kind = "dihedral twist"
                    # lambda and the twisting character are independent
                    # or have exactly one order-two quotient in common.
                    assert m*d in (n, 2*n)
                    if m*d == n:
                        expected = F(d-1, 2*d) * (1 if m % 2 else F(m-1, m))
                        index = m
                    else:
                        assert m % 2 == d % 2 == 0
                        expected = (1-F(1, d)-F(1, m)+(F(2, m*d) if m % 4 == 0 else 0))/2
                        index = m // 2
                    assert p == expected
                    if p < F(1, 4):
                        assert d == 2 and m % 2 == 0 and p == support(index)
            else:
                kind = "non-twist"
                assert p >= F(2, 9)
                if p < F(1, 4):
                    assert e == 1 and a == b == 3 and n == 9
                    assert p == F(2, 9)
            counts[kind] += 1
            if p < F(1, 4):
                assert (1/(1-4*p)).denominator == 1
                small[p] += 1
    print("Joint images up to order", bound, dict(counts))
    print("Densities below 1/4 (number of images):",
          ", ".join(f"{p} ({small[p]})" for p in sorted(small)))


def character_data(orders, c):
    """A finite abelian 2-group in elementary divisors, with oddness at c."""
    A = list(product(*(range(m) for m in orders)))
    value = {x: tuple(sum(i*j*(4//m) for i, j, m in zip(x, g, orders)) % 4
                      for g in A) for x in A}
    even = {x for x in A if value[x][A.index(c)] == 0}
    zero = A[0]
    quadratics = [x for x in A if x != zero and max(value[x]) == 2]
    planes = set()
    for x, y in combinations(quadratics, 2):
        z = tuple((i+j) % m for i, j, m in zip(x, y, orders))
        U = frozenset((x, y, z))
        if not U.issubset(even):
            planes.add(U)
    return A, value, quadratics, planes


def check_first(orders, c, label):
    A, value, quadratics, planes = character_data(orders, c)
    absolute, common = set(), set()
    for U in planes:
        Z = [i for i in range(len(A)) if all(value[x][i] == 0 for x in U)]
        for x in A:
            if {value[x][i] for i in Z} != {0, 2}:
                continue
            D = frozenset(i for i in Z if value[x][i] == 2)
            absolute.add(D)
            if x in quadratics:
                common.add(D)
    n, t = len(orders), orders.count(4)
    h = 2**(n-2)
    assert len(planes) == h*(2*h-1)
    assert len(common) == len(planes)*(h-1)
    assert len(absolute) == len(common) + h*h*(2**t-1)
    assert all(8*len(D) == len(A) for D in absolute)
    assert all(16*len(D & E) <= len(A) for D, E in combinations(absolute, 2))
    print(f"S={label}: odd planes {len(planes)}, 1/8 common {len(common)}, absolute {len(absolute)}")
    return A, value, quadratics, planes, absolute


def cubic_dimension(d):
    """Minus ray class rank for K=Q(sqrt(d)), S={2,3}.

    The class numbers are prime to 3 by Minkowski (the only prime
    ideals needed for the nontrivial bounds are ramified). Modulo 9
    detects cubes of local units at 3 since (1+3O)^3=1+9O.
    At 2 only the inert case d=-3 contributes a dimension.
    """
    def mul(x, y):
        a, b = x
        u, v = y
        return ((a*u+d*b*v) % 9, (a*v+b*u) % 9)

    units = [(a, b) for a, b in product(range(9), repeat=2) if (a*a-d*b*b) % 3]
    cubes = {mul(mul(x, x), x) for x in units}
    rank = 0
    while len(cubes) * 3**rank < len(units):
        rank += 1
    assert len(cubes) * 3**rank == len(units)
    # Remove the rational line. Real units of norm +/-1 give a
    # nonzero minus class, as does a primitive cube root for d=-3.
    witness = {2: (1, 1), 3: (2, 1), 6: (5, 2), -3: (4, 5)}
    if d in witness:
        a, b = witness[d]
        assert a*a-d*b*b in (-1, 1) or d == -3
        assert (a, b) not in cubes
    return rank - 1 + (d == -3) - (d in witness)


def check_second():
    # Coordinates are the quadratic classes -1, 2, -3.  The 2-line
    # lifts to order four, and complex conjugation is (1,0,1).
    A, value, Q, planes, first = check_first((2, 4, 2), (1, 0, 1), "{2,3}")
    field = {x: prod(b for a, b in zip(x, (-1, 2, -3)) if a) for x in Q}
    dims = {x: cubic_dimension(d) for x, d in field.items()}
    assert {field[x]: k for x, k in dims.items()} == {-1:1, 2:0, -2:1, -3:2, 3:0, -6:1, 6:1}
    dims[None] = 1  # global cubic line modulo 9
    print("Cubic dimensions at S={2,3}:", {field[x]: dims[x] for x in Q})
    # Distinct signs for the conjugation action give independent 3-spaces.
    # Encode subsets of the quadratic/quartic times cubic sample by bit masks.
    r = sum(dims.values())
    rows = list(product(range(3), repeat=r))
    N = len(rows)*len(A)
    masks, start = {}, 0
    for x, k in dims.items():
        masks[x] = []
        for v in product(range(3), repeat=k):
            if not any(v) or next(a for a in v if a) != 1:
                continue
            bits = sum(1 << i for i, row in enumerate(rows)
                       if sum(a*b for a, b in zip(v, row[start:start+k])) % 3)
            masks[x].append(bits)
        start += k
    full = (1 << len(rows)) - 1

    def lift(B, mask):
        return sum(mask << (len(rows)*i) for i in B)

    F1 = [lift(B, full) for B in first]
    F2, common = [], []
    for U in planes:
        for x in [None, *U]:
            B = [i for i in range(len(A))
                 if all(value[y][i] == (0 if x is None or x == y else 2) for y in U)]
            for mask in masks[x]:
                D = lift(B, mask)
                F2.append(D)
                if x is not None:
                    common.append(D)
    assert len(set(F2)) == len(F2) == 29 and len(common) == 23
    assert all(6*D.bit_count() == N for D in F2)
    print(f"S={{2,3}}: 1/6 common {len(common)}, absolute {len(F2)}, sample size {N}")
    for label, pairs, cap in [("1/8 vs 1/8", combinations(F1, 2), F(1,16)),
                              ("1/8 vs 1/6", product(F1, F2), F(1,12)),
                              ("1/6 vs 1/6", combinations(F2, 2), F(1,8))]:
        largest = F(max((D & E).bit_count() for D, E in pairs), N)
        assert largest <= cap
        print(f"Maximum intersection {label}: {largest}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_dihedral(int(sys.argv[1]) if len(sys.argv) > 1 else 48)
    check_first((2, 4), (1, 0), "{2}")
    check_first((2, 4, 4), (1, 0, 2), "{2,5}")
    check_first((2, 4, 2, 4), (1, 0, 1, 2), "{2,3,5}")
    check_second()
    print("All checks passed.")
