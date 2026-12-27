#!/usr/bin/env python3
"""Check the mixed example from the 3-torsion of E: y^2 = x^3 - x - 1.

Only integer arithmetic is used. A complex trace (r,s) means r+s*sqrt(-2).
For the prime checks use arithmetic Frobenius on E[3]. The two complex
characters are evaluated on GL(2,3) and its quotient S4 -> S3.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt


# F_3 matrices in row-major order. The four lines are the points of P^1.
IDENTITY = (1, 0, 0, 1)
T = (1, 0, 0, 2)
LINES = ((1, 0), (0, 1), (1, 1), (1, 2))
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def matmul(g, h):
    a, b, c, d = g
    x, y, z, w = h
    return ((a*x+b*z) % 3, (a*y+b*w) % 3, (c*x+d*z) % 3, (c*y+d*w) % 3)


def det(g):
    return (g[0]*g[3]-g[1]*g[2]) % 3


def projective(g):
    a, b, c, d = g
    images = []
    for x, y in LINES:
        u, v = (a*x+b*y) % 3, (c*x+d*y) % 3
        images.append(LINES.index((1, u*v % 3) if u else (0, 1)))
    return tuple(images)


def cycles(perm):
    remaining = set(range(len(perm)))
    lengths = []
    while remaining:
        i = min(remaining)
        length = 0
        while i in remaining:
            remaining.remove(i)
            i = perm[i]
            length += 1
        lengths.append(length)
    return tuple(sorted(lengths))


def quotient(perm):
    """Action of S4 on its three partitions into two pairs."""
    return tuple(PAIRINGS.index(tuple(sorted(tuple(sorted((perm[i], perm[j])))
                                             for i, j in pairing)))
                 for pairing in PAIRINGS)


def halve(q):
    assert all(x % 2 == 0 for x in q)
    return tuple(x // 2 for x in q)


def qmul(q, r):
    """Hamilton product with all quaternion coordinates stored doubled."""
    a, b, c, d = q
    w, x, y, z = r
    return halve((a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
                  a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w))


def hurwitz_units():
    """Identify the 24 units with SL(2,3) by reducing the quaternion basis."""
    i, j = (0, 1, 2, 0), (1, 1, 1, 2)
    basis = (IDENTITY, i, j, matmul(i, j))
    units = list(product((-1, 1), repeat=4))
    units += [tuple(sign * (k == index) for k in range(4))
              for index in range(4) for sign in (-2, 2)]
    lifts = {}
    for q in units:
        # The inverse of 2 modulo 3 is 2.
        g = tuple(2*sum(x*y for x, y in zip(q, col)) % 3 for col in zip(*basis))
        assert det(g) == 1 and g not in lifts
        lifts[g] = q
    return lifts


def complex_lift(g, lifts):
    """Represent s*T^e by the quaternion q times (sqrt(-1)/sqrt(2))^e.

    The standard embedding of a+b*i+c*j+d*k has matrix
    ((a+bi,c+di),(-c+di,a-bi)), determinant norm squared, and trace 2a.
    The lift of T uses quaternion j+k with the scalar above.
    """
    if det(g) == 1:
        return lifts[g], 0
    return qmul(lifts[matmul(g, T)], (0, 0, 2, 2)), 1


def multiply_lifts(left, right):
    q, e = left
    r, f = right
    value = qmul(q, r)
    if e == f == 1:  # (sqrt(-1)/sqrt(2))^2 = -1/2
        value = halve(tuple(-x for x in value))
    return value, (e+f) % 2


def check_group():
    group = [g for g in product(range(3), repeat=4) if det(g)]
    units = hurwitz_units()
    lifts = {g: complex_lift(g, units) for g in group}
    assert len(group) == len(set(lifts.values())) == 48
    for g, h in product(group, repeat=2):
        assert multiply_lifts(lifts[g], lifts[h]) == lifts[matmul(g, h)]
    assert len({projective(g) for g in group}) == 24
    assert len({quotient(projective(g)) for g in group}) == 6

    counts = Counter()
    samples = {}
    representatives = {}
    for g in group:
        perm = projective(g)
        shape = cycles(perm)
        q, e = lifts[g]
        assert sum(x*x for x in q) == 4*(1+e)
        assert e == (4-len(shape)) % 2  # determinant is the projective sign
        assert not e or q[0] % 2 == 0
        oct_trace = (0, q[0]//2) if e else (q[0], 0)
        # Standard character of S3 = permutation character minus trivial.
        sigma = quotient(perm)
        assert e == (3-len(cycles(sigma))) % 2
        dih_trace = sum(j == image for j, image in enumerate(sigma))-1
        counts[shape, dih_trace, oct_trace] += 1
        # The mod-3 characteristic polynomial and projective cycle
        # lengths determine both complex traces in this example.
        key = ((g[0]+g[3]) % 3, det(g), shape)
        assert samples.setdefault(key, (dih_trace, oct_trace)) == (dih_trace, oct_trace)
        representative = representatives.setdefault(key, g)
        assert any(matmul(h, g) == matmul(representative, h) for h in group)

    assert len(samples) == 8
    assert sum(n*d*d for (_, d, _), n in counts.items()) == 48
    assert sum(n*(r*r+2*s*s) for (_, _, (r, s)), n in counts.items()) == 48
    assert sum(n*d*r for (_, d, (r, _)), n in counts.items()) == 0
    assert sum(n*d*s for (_, d, (_, s)), n in counts.items()) == 0
    # The elements over projective 4-cycles all have fourth power -I.
    # A subgroup projecting onto S4 must therefore contain the center.
    for g in group:
        if cycles(projective(g)) == (4,):
            square = matmul(g, g)
            assert matmul(square, square) == (2, 0, 0, 2)

    expected = {(1, 1, 1, 1): (2, 1), (1, 1, 2): (12, 12),
                (2, 2): (6, 0), (1, 3): (16, 8), (4,): (12, 0)}
    # The same example attains both strict magnitude bounds.
    d_larger = sum(n for (_, d, (r, s)), n in counts.items() if d*d > r*r+2*s*s)
    o_larger = sum(n for (_, d, (r, s)), n in counts.items() if d*d < r*r+2*s*s)
    assert (d_larger, o_larger) == (6, 12)
    print("Magnitude comparison: D larger on 6/48, O larger on 12/48.")
    print("S4 cycles    lifts   agree   disagree")
    matches = 0
    for shape, prediction in expected.items():
        total = sum(n for (c, _, _), n in counts.items() if c == shape)
        equal = sum(n for (c, d, z), n in counts.items() if c == shape and z == (d, 0))
        assert (total, equal) == prediction
        matches += equal
        label = "+".join(map(str, shape))
        print(f"{label:<10} {total:7} {equal:7} {total-equal:10}")
    assert Fraction(48-matches, 48) == Fraction(9, 16)
    print("Total           48      21         27   (27/48 = 9/16)")
    # Section 6.1. The character modulo 73 takes 5 to zeta = exp(2pi i/8).
    # In the power basis (1, zeta, zeta^2, zeta^3), sqrt(-2)=zeta+zeta^3.
    assert pow(5, 36, 73) == 72 and pow(5, 24, 73) == 8
    phase = {pow(5, i, 73): i % 8 for i in range(72)}
    assert set(phase) == set(range(1, 73))
    assert Counter(phase.values()) == {j: 9 for j in range(8)}
    assert all(phase[(5*a) % 73] == (j+1) % 8 for a, j in phase.items())
    slices = []
    for j in range(8):
        equal = 0
        for g in group:
            shape = cycles(projective(g))
            d, (r, s) = samples[((g[0]+g[3]) % 3, det(g), shape)]
            twisted = [0]*4
            twisted[j % 4] = d if j < 4 else -d
            equal += tuple(twisted) == (r, s, 0, s)
        slices.append(equal)
    assert slices == [21, 12, 12, 12, 21, 12, 12, 12]
    assert Fraction(384-sum(slices), 384) == Fraction(45, 64)
    print("Twist modulo 73, chi(5)=zeta_8. Matches per phase:", slices)
    print("Exact trace disagreement on GL(2,3) x C8: 270/384 = 45/64.")
    return samples


# Polynomials over F_p have coefficients in ascending order.
def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def remainder(f, g, p):
    f = trim([c % p for c in f])
    inv = pow(g[-1], p-2, p)
    while len(f) >= len(g):
        scale = f[-1]*inv % p
        offset = len(f)-len(g)
        for j, c in enumerate(g):
            f[offset+j] = (f[offset+j]-scale*c) % p
        trim(f)
    return f


def multiply(f, g):
    coeffs = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            coeffs[i+j] += a*b
    return coeffs


def root_count(f, p, degree):
    """Degree of gcd(f,X^(p^degree)-X), counting roots in F_(p^degree)."""
    exp = p**degree
    power, value = [0, 1], [1]
    while exp:
        if exp % 2:
            value = remainder(multiply(value, power), f, p)
        power = remainder(multiply(power, power), f, p)
        exp //= 2
    diff = value + [0, 0]
    diff[1] = (diff[1]-1) % p
    a, b = f, trim(diff)
    while b:
        a, b = b, remainder(a, b, p)
    return len(a)-1


def division_shape(p):
    # For y^2=x^3+Ax+B the 3-division polynomial is
    # 3x^4+6Ax^2+12Bx-A^2. The four roots index the four lines in E[3].
    f = [c % p for c in (-1, -12, -6, 0, 3)]
    counts = root_count(f, p, 1), root_count(f, p, 2)
    return {(4, 4): (1, 1, 1, 1), (2, 4): (1, 1, 2), (0, 4): (2, 2),
            (1, 1): (1, 3), (0, 0): (4,)}[counts]


def check_primes(samples):
    assert division_shape(5) == (4,)
    assert division_shape(7) == (1, 3)
    product7 = multiply([9, 3], [3, 0, -3, 1])
    assert [c % 7 for c in product7] == [c % 7 for c in (-1, -12, -6, 0, 3)]
    print("3-division quartic irreducible mod 5, mod 7 = 3(X+3)(X^3-3X^2+3)")
    observed = set()
    checked = 0
    for p in range(5, 2000):
        if p == 23 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        # Delta(E) = -16*23. Count affine points and add the point at infinity.
        square_counts = Counter(y*y % p for y in range(p))
        points = 1+sum(square_counts[(x*x*x-x-1) % p] for x in range(p))
        key = ((p+1-points) % 3, p % 3, division_shape(p))
        assert key in samples, (p, key)
        observed.add(key)
        checked += 1
    assert checked == 300 and observed == set(samples)
    print(f"Checked point counts and quartic factor degrees for {checked} good primes "
          "5 <= p < 2000, covering all 8 classes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so that the checks are active.")
    check_primes(check_group())
