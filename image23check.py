#!/usr/bin/env python3
"""Finite checks for the 2-adic image and collision factor of J_0(23).

Run with Python 3, no dependencies. All arithmetic is exact. The script
checks the finite computations in the argument. The identification of the
Galois representation, the ramification bound and the passage to the inverse
limit require the mathematical proof.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def theta(a, b, c, n):
    """Truncate the theta series of a*x^2+b*x*y+c*y^2 through q^n."""
    # For both forms used here, Q >= (x^2 + y^2)/2.
    check(2 * min(a, c) - abs(b) >= 1 and n >= 2, "theta search bound")
    coeffs = [0] * (n + 1)
    for x, y in product(range(-n, n + 1), repeat=2):
        m = a * x * x + b * x * y + c * y * y
        if m <= n:
            coeffs[m] += 1
    return coeffs


def convolve(x, y):
    return [sum(x[j] * y[i - j] for j in range(i + 1))
            for i in range(len(x))]


def coefficients():
    """Compute f = U + phi V with phi^2 = phi + 1, T_2 f = (phi-1) f."""
    t1 = theta(1, 1, 6, 13)
    t2 = theta(2, 1, 3, 13)
    check(all((x - y) % 2 == 0 for x, y in zip(t1, t2)), "integral B")
    b = [(x - y) // 2 for x, y in zip(t1, t2)]
    u = convolve(b, t2)
    v = convolve(b, b)

    def hecke2(c, i):
        return c[2 * i] + (2 * c[i // 2] if i % 2 == 0 else 0)

    # Sturm bound for weight 2, level 23 is 2*(23+1)/12 = 4.
    for i in range(5):
        check(hecke2(u, i) == v[i] - u[i] and hecke2(v, i) == u[i],
              f"T_2 action at q^{i}")
    check((u[1], v[1]) == (1, 0), "normalization")
    data = {p: (u[p], v[p]) for p in (2, 3, 5, 7, 13)}
    check(data == {2: (-1, 1), 3: (1, -2), 5: (-2, 2),
                   7: (0, 2), 13: (3, 0)}, "newform coefficients")
    print("a_p = u_p + phi*v_p, (u_p,v_p):", data)
    return data


# Matrices A+phi*B are concatenated tuples of row-major 2-by-2 matrices.
ZERO = (0,) * 8
I = (1, 0, 0, 1, 0, 0, 0, 0)
R = (0, -1, 1, -1, 0, 0, 0, 0)
S = (0, 1, 1, 0, 0, 0, 0, 0)
BITS = tuple(product(range(2), repeat=8))


def scale(a, x):
    return tuple(a * z for z in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def mod(x, n=2):
    return tuple(z % n for z in x)


def multiply(x, y):
    def mm(a, b):
        return (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
                a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3])

    a, b, c, d = x[:4], x[4:], y[:4], y[4:]
    bd = mm(b, d)
    return add(mm(a, c), bd) + add(add(mm(a, d), mm(b, c)), bd)


def det_phi(x):
    a, b, c, d, e, f, g, j = x
    return a * j + d * e - b * g - c * f + e * j - f * g


def scalar(u, v):
    return scale(u, I[:4]) + scale(v, I[:4])


def determinant_real(x):
    a, b, c, d, e, f, g, j = x
    return a*d-b*c+e*j-f*g


def tr_phi(x):
    return x[4] + x[7]


def span(vectors):
    result = {ZERO}
    for v in vectors:
        if v not in result:
            result |= {mod(add(x, v)) for x in result}
    return result


def phi(x):
    return multiply(scalar(0, 1), x)


R2 = multiply(R, R)
S3 = (I, R, R2, S, multiply(R, S), multiply(R2, S))
INV = {x: next(y for y in S3 if multiply(x, y) == I) for x in S3}


def conjugate(h, x):
    return mod(multiply(multiply(h, x), INV[h]))


def frobenius_digit(p, trace, h, exponent, divisor):
    """Compute (F^exponent-I)/divisor mod 2 using only F mod 2.

    Reduce F^exponent-I to a*F+b by the characteristic polynomial. Both
    coefficients must vanish modulo divisor before replacing F by h.
    """
    t = scalar(*trace)
    a, b = ZERO, I
    for _ in range(exponent):
        a, b = add(multiply(t, a), b), scale(-p, a)
    b = add(b, scale(-1, I))
    check(not any(mod(a + b, divisor)), f"Cayley-Hamilton at {p}")
    return mod(tuple(z // divisor for z in add(multiply(a, h), b)))


def layers(data):
    check({multiply(x, y) for x in S3 for y in S3} == set(S3)
          and len({mod(x) for x in S3}) == 6, "integral S3 section")
    digits = [frobenius_digit(p, data[p], h, r, 2)
              for p, h, r in [(3, R, 3), (5, S, 2), (7, S, 2), (13, R, 3)]]
    check(digits == [mod(add(R, phi(I))), add(add(I, S), phi(S)),
                     phi(S), ZERO], "Frobenius digits")
    d = span(conjugate(h, x) for h in S3 for x in digits)
    w = (S, mod(multiply(R, S)))
    check(d == span([*w, *map(phi, w), I, mod(add(R, phi(I)))])
          and len(d) == 64, "first layer span")

    def defect(x):
        return (x[0] + x[3] + x[4] + x[5] + x[6]) % 2

    allowed = {x for x in BITS if tr_phi(x) % 2 == 0}
    check(d == {x for x in allowed if defect(x) == 0}, "first layer equations")
    for h in S3:
        check(all(defect(conjugate(h, x)) == defect(x) for x in allowed),
              "invariance of defect")
        correction = mod(add(phi(R), conjugate(h, phi(R))))
        check(correction in allowed and defect(correction) == int(h in S3[3:]),
              "change of basis toggles the sign character")

    # A quadratic defect unramified outside 2,23 must be a product of the
    # characters of -1, 2 and -23. Both cubes have defect zero, so their
    # underlying Frobenius elements do as well.
    check(defect(digits[0]) == defect(digits[3]) == 0, "odd powers")
    chars = []
    for i, j, k in product(range(2), repeat=3):
        disc = (-1)**i * 2**j * (-23)**k
        if all(pow(disc, (p - 1) // 2, p) == 1 for p in (3, 13)):
            chars.append(disc)
    check(chars == [1, -23], "possible quadratic defects")

    brackets = span(mod(add(multiply(x, y), multiply(y, x)))
                    for x in d for y in d)
    check(brackets == {x for x in allowed if (x[0] + x[3]) % 2 == 0}
          and len(brackets) == 64, "bracket span = sl_2(F_4)")
    extra = frobenius_digit(13, data[13], R, 3, 4)
    check(extra == mod(R) and 13**3 % 8 == 5, "extra direction at 13")
    check(span([*brackets, extra]) == allowed and len(allowed) == 128,
          "second layer span")
    print("Layer dimensions over F_2: first 6, brackets 6, second 7")
    return d


def count_small_levels(d):
    """Exhaust mod 2, 4 and 8, including nonidentity residual classes."""
    check(all(tr_phi(h) % 2 == 0 for h in S3), "level 1")
    counts = {}
    conditioned = Counter()
    print("k=1: 6 / 6, F_2^(1) = 2")
    for h in S3:
        lifts4 = {mod(multiply(add(I, scale(2, x)), h), 4) for x in d}
        check(len(lifts4) == 64 and all(det_phi(x) % 4 == 0 for x in lifts4),
              "level 2 class")
        hist4 = Counter(tr_phi(x) % 4 for x in lifts4)
        hist8 = Counter()
        for x in lifts4:
            conditioned[4, determinant_real(x)%4, tr_phi(x)%4 == 0] += 1
            for y in BITS:
                z = add(x, scale(4, y))
                if det_phi(z) % 8 == 0:
                    hist8[tr_phi(z) % 8] += 1
                    conditioned[8, determinant_real(z)%4, tr_phi(z)%8 == 0] += 1
        check(sum(hist8.values()) == 64 * 128, "level 3 class")
        if h != I:
            check(hist4 == {0: 32, 2: 32} and
                  hist8 == {0: 2048, 2: 2048, 4: 2048, 6: 2048},
                  "nonidentity class frequencies")
        counts[h] = (hist4[0], hist8[0])
    for m,c,expected in [(4,1,Fraction(3,4)), (4,3,Fraction(5,12)),
                         (8,1,Fraction(19,48)), (8,3,Fraction(11,48))]:
        a, b = conditioned[m,c,True], conditioned[m,c,False]
        check(Fraction(a,a+b) == expected, ("determinant-conditioned",m,c,a,b))
        print(f"Pr({m}|v given p={c} mod 4) = {expected}")
    return [sum(row[i] for row in counts.values()) for i in range(2)]


def identity_count(k):
    """Count collisions in the identity class directly from determinant.

    For 1+2(A+phi B) with A=(a,b,c,d), B=(e,f,g,j), set j=-e mod m.
    The parity equation fixes d-a mod 2. The determinant equation fixes
    e*(d-a) mod m/2. Count d-a by lookup and multiply by m for free a.
    This does not use a distribution formula for the quadratic expression.
    """
    m = 2 ** (k - 1)
    q = m // 2
    total = 0
    for e in range(m):
        table = Counter((delta % 2, e * delta % q) for delta in range(m))
        for f, g in product(range(m), repeat=2):
            parity = (e + f + g) % 2
            for b, c in product(range(m), repeat=2):
                rhs = (e * e + (b + f) * g + c * f) % q
                total += table[parity, rhs]
    return m * total


def factors(d):
    direct = count_small_levels(d)
    for k in range(2, 6):
        size = 64 * 128 ** (k - 2)  # size of a single residual class
        # The five nonscalar classes have uniform even trace coordinate.
        count = identity_count(k) + 5 * size // 2 ** (k - 1)
        if k <= 3:
            check(count == direct[k - 2], f"exhaustive count at level {k}")
        value = Fraction(2**k * count, 6 * size)
        formula = Fraction(23, 9) - Fraction(2, 9 * 4 ** (k - 2))
        check(value == formula, f"factor at level {k}")
        print(f"k={k}: {count} / {6 * size}, F_2^({k}) = {value}")


if __name__ == "__main__":
    factors(layers(coefficients()))
