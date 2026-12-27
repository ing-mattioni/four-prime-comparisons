#!/usr/bin/env python3
"""Check the finite arithmetic for dihedral disagreement strictly below 2/5.

Use exact fractions throughout. Here q = 1 - 2d, so the two strict cutoffs
are q > 1/5 and q > 1/3. The group-theoretic bounds are inputs. The tables
enumerate necessary conditions, without assuming every tuple is realizable.
Run with Python 3, using only the standard library.
"""
from fractions import Fraction as F
from math import gcd


LIMIT = F(1, 5)
THIRD = F(1, 3)
HALF = F(1, 2)
EXTRA = F(11, 48)  # d = 37/96


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def show(label, values):
    print(label + ": " + (", ".join(map(str, sorted(values))) or "empty"))


def q_value(a, b, k=1):
    """The index k divides gcd(a,b), and the joint image has order ab/k."""
    return F(a + b - k, a * b)


def independent_reps(q):
    """Solve q=(a+b-1)/(ab), 3<=a<=b. The bound q<=2/a gives a<10."""
    check(q > LIMIT, "outside the enumeration range")
    for a in range(3, 10):
        if a * q > 1:
            b = (a - 1) / (a * q - 1)
            if b >= a and b.denominator == 1:
                yield a, int(b)


def certify(label, values, extras=()):
    """Every q in this table has an independent realization except as listed."""
    others = {q for q in values if not list(independent_reps(q))}
    check(others == set(extras), (label, others))
    show(label, values)


def no_common_field():
    # First two bounds have both rotations >2. The two remaining
    # bounds concern one or two four-group projective images.
    bounds = (
        HALF - 2 * F(1, 12) + (1 - F(5, 9)) / 4,
        HALF - 2 * F(1, 16) + (1 - F(3, 4)) / 4,
        F(1, 8) + F(1, 6) + F(1, 8),
        F(3, 8) + (1 - HALF) / 16,
    )
    check(min(bounds) == F(13, 32) > F(2, 5), "different fields")
    # With both rotation orders >2, no zeroes in one split-inert
    # pattern already gives a bound using just those two patterns.
    check(HALF - F(1, 12) > F(2, 5), "missing split-inert zeroes")


def dependent_table():
    # Delta=1, k>1. For a>=6 the independent upper bound gives
    # b < 5(a-1)/(a-5) <= 25. Smaller a are handled by the identities below.
    values = set()
    for a in range(6, 10):
        for b in range(a, 25):
            for k in range(2, gcd(a, b) + 1):
                if gcd(a, b) % k == 0:
                    q = q_value(a, b, k)
                    if q > LIMIT:
                        values.add(q)
    return values


def delta_table(t):
    # Both rotation orders exceed two. Here t=ord(Delta)>1, 3<=a<=b.
    # q <= 3/(4t)+1/8 forces t<10. Also q <= 1/(ta)+(2-1/t)/b.
    # For b>=45 this is <=1/6+3/(2*45) at t=2, <=1/9+2/45 at t>=3.
    values = set()
    for a in range(3, 45):
        for b in range(a, 45):
            for k in range(1, gcd(a, b) + 1):
                if gcd(a, b) % k:
                    continue
                h = a * b // k
                # r counts (1,-1),(-1,1) in the Delta=1 fibre. For odd t
                # all fibres are translates by scalars, preserving zeroes.
                # For even t, (-1,-1) lies in the identity fibre. Each
                # odd fibre contains s=0 or 2 simultaneous zeroes.
                r = int(a // k % 2 == 0) + int(b // k % 2 == 0)
                if t % 2 == 0 and (a % 2 or b % 2 or r == 1):
                    continue
                for s in ((r,) if t % 2 else (0, 2)):
                    zeros = ((t + 1) // 2) * r + (t // 2) * s
                    if 8 * zeros > t * h:
                        continue
                    # Count the two kernels in the identity fibre once,
                    # then add only simultaneous zeroes in the other fibres.
                    q = F(h // a + h // b - 1 + zeros - r, t * h)
                    if q > LIMIT:
                        values.add(q)
    return values


def small_orders():
    # One rotation order is 2 and the other exceeds 2. The joint order L
    # is even and >=4, or >=6 if a simultaneous zero occurs (e=1).
    # q=(e+1/n)/L >1/5 forces L<10 and n<5/(L-5e)<=5.
    values = set()
    for e in (0, 1):
        for order in range(4 + 2 * e, 10, 2):
            for n in range(1, 5):
                q = (e + F(1, n)) / order
                if q > LIMIT:
                    values.add(q)
    certify("One rotation order 2, the other larger", values)

    # Now both rotations have order >2 and a=2. Then t is even, b>=4
    # is even, and s=0. For k=2, q=1/(2t). For k=1 and t>=4,
    # q=1/(2t)+(t-1)/(2bt) implies b<5(t-1)/(2t-5)<=5.
    # The unbounded k=1,t=2 case is an identity below.
    values = set()
    for t in range(2, 10, 2):
        if F(1, 2 * t) > LIMIT:
            values.add(F(1, 2 * t))
        if t >= 4:
            b = 4
            q = F(1, 2 * t) + F(t - 1, 2 * b * t)
            if q > LIMIT:
                values.add(q)
    certify("Nontrivial Delta, a=2, bounded cases", values)


def tail_identities():
    # z denotes the inverse of the unbounded order, including z=0 for
    # infinite order. Each side is affine in z, so checking 0 and 1 is
    # a polynomial identity test, not a truncation of the order range.
    # P(z) gives the old d=(1-z)/4. I(x,y) is independent agreement
    # at reciprocal orders x,y, and L(x,y) the linked case with 4|m.
    def P(z):
        return (1 + z) / 2

    def I(x, y):
        return x + y - x * y

    def L(x, y):
        return x + y - 2 * x * y

    for z in (F(0), F(1)):
        # m=2 twists: q=P(1/n) directly. For m>=4 and j=2 use z=1/m.
        check(I(HALF, z) == P(z), "independent j=2")
        check(L(HALF, z) == HALF, "linked j=2, m divisible by 4")
        check(HALF + z == P(2 * z), "linked j=2, m=2 mod 4")
        check((1 - (F(1, 4) + z)) / 2 == F(3, 8) - z / 2,
              "linked j=4, m=2 mod 4")
        check((1 - I(THIRD, z)) / 2 == (1 - z) / 3, "independent a=3")
        # Delta=1, a=4,k=2; also linked twists with min(m,j)=4 and
        # 4|m. Here b is even and the independent second order is 3b/2.
        check(L(F(1, 4), z) == I(F(1, 4), 2 * z / 3), "a=4, k=2")
        # Two different biquadratic supports with a common inducing field,
        # and a=2,t=2,k=1, both have independent second order 3n.
        check(F(1, 4) + z / 4 == I(F(1, 4), z / 3), "second order 3n")
        # When a=3,4,5 the only other dependent index is k=a.
        for a in (3, 4, 5):
            check(F(1, a) + z - a * F(1, a) * z == F(1, a), "k=a")
    # Constant cases q=1/a>1/5, including an infinite second order.
    certify("Constant q, a>=3", {F(1, a) for a in range(3, 5)})


def twist_tables():
    # With odd/infinite m>2 we have q=1/j. With infinite j and even
    # m>=4 we have q=1/m. The surviving orders are strictly less than 5.
    reciprocal = {F(1, j) for j in range(2, 5)}
    check(reciprocal == {HALF, THIRD, F(1, 4)}, "reciprocal cases")
    show("Twists, odd or infinite m or infinite j (m>2)", reciprocal)

    # Finite independent twists j>=3 use q_value(m,j) directly.
    # Linked twists have j even. For 4|m and min(m,j)>=6 use k=2
    # with the same bound as in dependent_table().
    values = set()
    for m in range(8, 25, 4):
        for j in range(6, 25, 2):
            q = q_value(m, j, 2)
            if q > LIMIT:
                values.add(q)
    certify("Linked twists, 4|m, min(m,j)>=6", values)

    # For m=2 mod 4 and j>=6, q=1/m+1/j>1/5 forces both orders <30.
    values = set()
    for m in range(6, 30, 4):
        for j in range(6, 30, 2):
            q = F(1, m) + F(1, j)
            if q > LIMIT:
                values.add(q)
    certify("Linked twists, m=2 mod 4, j>=6", values, {EXTRA})

    # The remaining j=4, m=2 mod 4 family is q=1/4+1/m.
    # Find all its overlaps with independent q(a,b). For a=3 one
    # needs m<12. For a=4, b=3m/4 is not integral. For a>=5,
    # q>1/4 requires b<4(a-1)/(a-4)<=16.
    overlaps = set()
    for m in range(6, 12, 4):
        if list(independent_reps(F(1, 4) + F(1, m))):
            overlaps.add(m)
    for a in range(5, 10):
        for b in range(a, 16):
            q = q_value(a, b)
            if q > F(1, 4):
                m = 1 / (q - F(1, 4))
                if m.denominator == 1 and m >= 6 and m % 4 == 2:
                    overlaps.add(int(m))
    check(overlaps == {6, 10, 18}, "linked j=4 overlaps")
    show("Linked twists, j=4, m=2 mod 4, independent overlaps m", overlaps)


def below_third():
    # q>1/3 for independent pairs requires a<6. For a=3 the identity
    # d=(b-1)/(3b) holds for every b>=3. For a>=4 the strict inequality
    # gives b<3(a-1)/(a-3)<=9. The extra linked family requires m<12.
    check(EXTRA < THIRD, "exception below the q cutoff")
    values = set()
    for a in range(4, 6):
        for b in range(a, 9):
            q = q_value(a, b)
            if q > THIRD:
                values.add((1 - q) / 2)
    for m in range(6, 12, 4):
        values.add(F(3, 8) - F(1, 2 * m))
    # Direct check for linked j>=4. Both orders are >=4, so
    # 1/m+1/j>1/3 forces both <12. The j=2 identities were checked above.
    linked = set()
    for m in range(4, 12, 2):
        for j in range(4, 12, 2):
            q = F(1, m) + F(1, j) - (F(2, m * j) if m % 4 == 0 else 0)
            if q > THIRD:
                linked.add((m, j))
                check((1 - q) / 2 in values, "linked d < 1/3")
    check(linked == {(4, 4), (6, 4), (10, 4)}, "linked orders below 1/3")
    show("d<1/3, finite additions before removing repeats", values)
    # A value d<1/3 is in the a=3 family iff 1/(1-3d) is integral >=3.
    remaining = set()
    for d in values:
        b = 1 / (1 - 3 * d)
        if b.denominator != 1 or b < 3:
            remaining.add(d)
    check(remaining == {F(9, 32)}, "exception in (1/4,1/3)")
    # The a=3, b=3 and b=4 values are 2/9 and 1/4. The a=3 family
    # is strictly increasing with b; the old family never exceeds 1/4.
    check((1 - q_value(3, 3)) / 2 == F(2, 9), "b=3")
    check((1 - q_value(3, 4)) / 2 == F(1, 4), "b=4")
    check((1 - q_value(3, 5)) / 2 == F(4, 15) < min(values), "first gap")
    print("1/4 < d < 1/3: (b-1)/(3b) for b>=5, and 9/32")


if __name__ == "__main__":
    no_common_field()
    print("Finite tables in q=1-2d, with q>1/5")
    certify("Delta trivial, a>=6, k>1", dependent_table())
    for order in range(2, 10):
        certify("t=%d, a>=3" % order, delta_table(order),
                {EXTRA} if order in (2, 3) else set())
    small_orders()
    tail_identities()
    print("Only non-independent q in the non-twist tables: 11/48 (d=37/96)")
    twist_tables()
    below_third()
