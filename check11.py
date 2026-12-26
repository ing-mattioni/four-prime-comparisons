#!/usr/bin/env python3
"""Finite arithmetic for the split-prime section of the J_0(23) paper.

Pure Python 3, with exact integer and rational operations. The coefficients
a_2, a_3, a_5 used here are also checked via theta series in image23check.py.
The Galois and lifting arguments are proved in the text.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


q = 11
q2 = q * q


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def rank(rows):
    """Rank over F_q by incremental elimination."""
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i] % q:
                continue
            if i not in basis:
                inv = pow(v[i], q - 2, q)
                basis[i] = [(inv * x) % q for x in v]
                break
            v = [(x - v[i] * y) % q for x, y in zip(v, basis[i])]
    return len(basis)


def arithmetic():
    first, second = 37, -36
    check(all((x*x-x-1) % q2 == 0 for x in (first, second))
          and (first-second) % q != 0, "lifts of phi")
    a3 = 1 - 2 * first
    check(a3 == -73 and (a3-4) % q == 0, "first trace at 3")
    ds = [x for x in range(q) if (a3-4-q*x*(1-3)) % q2 == 0]
    check(ds == [9] and pow(3, 5, q2) == 1, "character at 3")
    a2, a5 = second-1, 2*second-2
    check((a2*a2-8) % q == 8 and pow(8, 5, q) == q-1, "irreducible at 2")
    check((a5*a5-20) % q2 == 11, "Jordan block at 5")
    print("d(Frob_3) = 9, discriminants at 2 mod 11 and 5 mod 121 = 8, 11")


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % q2, (a*f+b*h) % q2,
            (c*e+d*g) % q2, (c*f+d*h) % q2)


def tangent_checks():
    count = 0
    # Matrices [[a,b],[c,-a]] are nilpotent iff a*a+b*c=0.
    for a, b, c in product(range(q), repeat=3):
        if not a or (a*a+b*c) % q:
            continue
        count += 1
        check(rank((a, b * pow(t, q-2, q), c*t) for t in range(1, q)) == 3,
              "diagonal conjugation span")
    check(count == 100, "number of nonzero-diagonal nilpotents")
    # Conjugating E12 by [[1,0],[t,1]] gives coordinates (-t,1,-t*t).
    check(rank((-t, 1, -t*t) for t in range(q)) == 3, "transvection span")
    for a, b, c, d in product(range(q), repeat=4):
        u = (1+q*a, 1+q*b, q*c, 1+q*d)
        v = u
        for _ in range(q-1):
            v = multiply(v, u)
        check(v == (1, q, 0, 1), "eleventh power of a transvection lift")
    print(f"Both spans have rank 3. Checked {count} nilpotents and {q**4} lifts.")


def factors():
    # For A mod q equal to diag(1,r), count all admissible B mod q.
    sizes, nonscalar = Counter(), Counter()
    for a, b, c, d in product(range(q), repeat=4):
        r = (a*d-b*c) % q
        if not r:
            continue
        sizes[r] += 1
        if (a+d-1-r) % q == 0 and (b or c or a != d):
            nonscalar[r] += 1
    check(all(sizes[r] == q*(q2-1) for r in range(1, q)), "fiber sizes")
    check(nonscalar[1] == q2-1 and
          all(nonscalar[r] == q*(q+1) for r in range(2, q)), "trace counts")
    denominator = sum(sizes.values())
    constant = Fraction(q * sum(nonscalar.values()), denominator)
    check(constant == Fraction(q*(q-2), (q-1)**2) + Fraction(1, q-1),
          "nonscalar contribution")

    # The scalar residue contributes via L_m for m=k-2. Count det(S)=det(T)
    # directly from the histogram of all traceless matrices over Z/q^m.
    for m in (0, 1, 2):
        n = q**m
        det = Counter((-a*a-b*c) % n for a, b, c in product(range(n), repeat=3))
        scaled = Fraction(n * sum(v*v for v in det.values()), n**6)
        expected = 1 + Fraction(q-1, q) * sum(Fraction(1, q**(2*j))
                                             for j in range(1, m+1))
        check(scaled == expected, f"determinant count at m={m}")
        print(f"L_{m} = {scaled} from {n**3} traceless matrices")

    # Compare both coefficients of the affine expression in z=q^(-2m).
    # L_m = 1 + (q-1)/(q*(q^2-1))*(1-z).
    tail = Fraction(q-1, q*(q2-1))
    multiplier = Fraction(q2, denominator)
    limit = constant + multiplier*(1+tail)
    check(limit == Fraction(15829, 14400), "limit")
    check(multiplier*tail == Fraction(1, 14400), "geometric correction")
    check(constant + Fraction(q, denominator) == limit-Fraction(q2, 14400),
          "level one, with scalar residue")
    for k in range(1, 5):
        print(f"F_11^({k}) = {limit - Fraction(q)**(4-2*k)/14400}")
    print("F_11 =", limit)


def common_field():
    check(pow(5, 11, 23) == 22, "23 inert")
    check(pow(3, 11, 23) == 1 and 3 % 23 != 1, "order 11 at 23")
    # The squares of powers of 3 give all determinant classes modulo signs.
    orbit = {pow(3, 2*j, 23) for j in range(11)}
    check(len(orbit) == 11 and {(-t) % 23 for t in orbit}.isdisjoint(orbit),
          "free transitive determinant action")
    print("Scalar determinant orbit modulo signs at 23 has length 11.")


if __name__ == "__main__":
    arithmetic()
    tangent_checks()
    factors()
    common_field()
