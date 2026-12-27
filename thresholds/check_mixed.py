#!/usr/bin/env python3
"""Exact arithmetic for the mixed trace-disagreement theorem.

Run with ordinary Python 3, without optimization. The analytic estimates,
the determinant restriction and the central sign pairing are proved in the
paper. This checks the polynomials, the projective counts, the finite ranges
and the reduction of the resulting families of rational numbers.
"""
from fractions import Fraction as F
from itertools import permutations
from math import comb, gcd


THRESHOLD = F(45, 64)
GAP_LEFT = F(403, 576)
INERT_MATCH = {"tetrahedral": F(1, 8), "other": F(3, 16), "sign": F(1, 4)}


def required_q(kind):
    """d = 1 - absolute inert match - conditional split match / 2."""
    return 2 * (1 - THRESHOLD - INERT_MATCH[kind])


MAX_MQ = F(15, 8)
LAST_M = MAX_MQ // required_q("sign")


def kernel():
    # Polynomial identity of degree at most four, verified at five points.
    for x in range(5):
        D = 1 + x + (x-1)**2 + x*(x-2)**2
        assert D == 3 + (x-1)**3
        assert (30-7*x)*D - 60 == x*(4-x)*(7*x*x-23*x+19)
    assert 23**2 - 4*7*19 == -3  # positive leading coefficient
    # Thus 1/D <= (30-7x)/60 on [0,4], with equality only at 0 and 4.
    split_upper = F(30-7*2, 60)  # E x = 2
    assert split_upper == F(4, 15)
    assert F(1, 3) + (1-split_upper)/2 == F(7, 10)
    # When m=2, the refined estimate uses the biquadratic support.
    assert F(3, 4)*F(2, 3) + F(1, 4)*F(29, 30) == F(89, 120) > THRESHOLD
    print("Fourth-degree identity checked. Linear majorant gives 7/10, m=2 gives 89/120.")

    def H(x):
        return 3 + (x-1)**3

    def C(x):
        return F(30-7*x, 60) - F(x*(4-x)*(30+89*(x-2)), 9600)

    # The identities have degree at most six. Seven distinct rational
    # evaluations prove them identically, including at nonintegral x.
    for x in range(7):
        P = 89*x**3 - 59*x*x - 645*x + 834
        assert 9600*(C(x)*H(x)-1) == x*(4-x)**2*P
        assert 258560*(P-89*x*(x-F(7, 4))**2) == (8080*x-14681)**2 + 107279
        assert 30-H(x) == (4-x)*((x+F(1, 2))**2 + F(27, 4))
    # For 0 <= x <= 4, P >= 1/4 and 0 < H <= 30, so
    # 1/H <= C - x*(4-x)^2 / (4*30*9600).
    assert F(107279, 258560) > F(1, 4)
    remainder_den = 4*30*9600
    assert remainder_den == 1152000

    # x^k = lambda^(-k)*(1+lambda)^(2k). For m >= 4 or infinite
    # and k <= 3, only its constant term survives the Haar average.
    # A uniform fourth-root sample has these same four moments.
    xs = (4, 2, 0, 2)
    moments = [F(sum(x**k for x in xs), 4) for k in range(4)]
    assert moments == [comb(2*k, k) for k in range(4)] == [1, 2, 6, 20]
    mean_c = sum(C(x) for x in xs)/4
    mean_rem = F(sum(x*(4-x)**2 for x in xs), 4*remainder_den)
    assert (mean_c, mean_rem) == (F(25, 96), F(1, 288000))
    generic = F(1, 3) + (1-mean_c+mean_rem)/2
    assert generic == THRESHOLD + F(1, 576000)
    third = sum(F(1, H(x)) for x in (4, 1, 1))/3
    assert third == F(7, 30) and F(1, 3) + (1-third)/2 > generic
    assert F(89, 120) > generic
    print("Cubic certificate checked. Split bound 7/30 at m=3, "
          "25/96 - 1/288000 for m>=4 including infinity.")
    print("Generic disagreement at least 45/64 + 1/576000.")


def projective_data(g):
    """Parity, cubic quotient of A4, and squared trace for a permutation."""
    parity = sum(g[i] > g[j] for i in range(4) for j in range(i+1, 4)) % 2
    p = tuple(range(4))
    for order in range(1, 5):
        p = tuple(g[i] for i in p)
        if p == tuple(range(4)):
            break
    assert p == tuple(range(4))
    # The three partitions into pairs are indexed by the partner of 0.
    # On A4, permuting them acts by cyclic translation of 1,2,3.
    nu = None
    if not parity:
        image = []
        for j in (1, 2, 3):
            pair = {g[0], g[j]}
            if 0 not in pair:
                pair = set(range(4)) - pair
            image.append(sum(pair))
        nu = image[0] - 1
        assert image == [1 + (i+nu) % 3 for i in range(3)]
    return parity, nu, {1: 4, 2: 0, 3: 1, 4: 2}[order]


S4 = [projective_data(g) for g in permutations(range(4))]
A4 = [row for row in S4 if row[0] == 0]


def projective_average(group, m, linked):
    """Return A,B for q=A+B/n by direct counting, before imposing n.

    On S4 use n=1 as an upper bound. On A4 the determinant agrees on
    fraction 1/n of eligible nonzero entries. The sign pairing halves those
    entries. Simultaneous zeroes agree for every determinant.
    """
    count = zero = nonzero = 0
    for j in range(m):
        # 2 + lambda + 1/lambda is 4,0,1,2 at orders 1,2,3,4.
        # All other orders miss the possible projective squared traces.
        order = m // gcd(j, m)
        x = {1: 4, 2: 0, 3: 1, 4: 2}.get(order)
        for parity, nu, y in group:
            if linked and group is S4 and parity != j % 2:
                continue
            if linked and group is A4 and nu != j % 3:
                continue
            count += 1
            if y == x:
                if y == 0:
                    zero += 1
                else:
                    nonzero += 1
    assert count == len(group)*m // ((2 if group is S4 else 3) if linked else 1)
    return F(zero, count), F(nonzero, 2*count)


def sign_formula(m, linked):
    """A,B for the sign field. At n=infinity use q=A."""
    e, t = int(m % 2 == 0), int(m % 3 == 0)
    if linked:
        assert t
        # On primitive cubic lambda, nu=lambda^(+/- m/3) is nontrivial
        # precisely when 9 does not divide m.
        return F(3*e, 4*m), (F(1, 8) + int(m % 9 != 0))/m
    return F(e, 4*m), (F(1, 24) + F(2*t, 3))/m


def check_outside_sign_field():
    assert len(A4) == 12 and len(S4) == 24
    assert required_q("tetrahedral") == F(11, 32)
    assert required_q("other") == F(7, 32)
    assert required_q("sign") == F(3, 32)
    # The inert trace is zero at projective involutions.
    for kind, group in (("tetrahedral", A4), ("other", S4),
                        ("sign", [row for row in S4 if row[0]])):
        assert F(sum(y == 0 for _, _, y in group), 2*len(group)) == INERT_MATCH[kind]

    # For any group and m>=21, m*q <= 15/8 suffices. For S4 the
    # independent and linked numerators are <=47/48 and <=41/24.
    assert F(3, 8)+F(1, 48)+F(1, 3)+F(1, 4) == F(47, 48) < F(15, 8)
    assert F(1, 2)+F(1, 24)+F(2, 3)+F(1, 2) == F(41, 24) < F(15, 8)
    assert F(1, 4)+F(1, 24)+F(2, 3) == F(23, 24) < MAX_MQ
    assert F(3, 4)+F(1, 8)+1 == MAX_MQ
    assert LAST_M == 20 and MAX_MQ/(LAST_M+1) < required_q("sign")
    # Infinite m gives zero split agreement in the finite projective cases.
    tetra, product, linked = [], [], []
    for m in range(2, LAST_M+1):
        e, t, f = (int(m % k == 0) for k in (2, 3, 4))
        # For a tetrahedral form over F, nu is invariant and lambda is
        # inverted. Their only possible common quotient is trivial.
        tetra.append(sum(projective_average(A4, m, False)))
        assert tetra[-1]*m == F(1, 24)+F(e, 4)+F(2*t, 3)
        p = sum(projective_average(S4, m, False))
        assert p*m == F(3*e, 8)+F(1, 48)+F(t, 3)+F(f, 4)
        product.append(p)
        if e:
            h = sum(projective_average(S4, m, True))
            # At lambda=-1 the coset is odd exactly when m/2 is odd.
            # At lambda of order 4 the coset is odd when m=4 mod 8.
            assert h*m == (F(1, 2) if m % 4 == 2 else F(1, 4)) + F(1, 24) \
                + F(2*t, 3) + F(int(m % 8 == 4), 2)
            if m == 2:
                # The sign character is a self-twist here. Use the sign
                # field presentation of the same biquadratic support.
                assert h == F(13, 48)
                assert F(3, 16)+h/2 == F(1, 4)+sum(sign_formula(2, False))/2
            else:
                linked.append(h)
    assert max(tetra) == F(17, 72) < required_q("tetrahedral")
    assert max(product) == F(19, 96) < required_q("other")
    assert max(linked) == F(29, 144) < required_q("other")
    assert F(41, 192) < required_q("other")  # coarser tail bound for m>=8
    print("Split match upper bounds outside the sign field after rechoosing m=2")
    print("A4 independent 17/72, S4 independent 19/96, S4 linked 29/144.")


def check_sign_field():
    c = required_q("sign")
    solutions, isolated, families = {}, set(), {}
    endpoints = set()
    for linked in (False, True):
        for m in range(2, LAST_M+1):
            if linked and m % 3:
                continue
            a, b = sign_formula(m, linked)
            assert (a, b) == projective_average(A4, m, linked)
            assert a != c and b > 0
            if a > c:
                # Every positive n and infinity give q>c.
                solutions[linked, m] = "all"
                families[linked, m] = (F(3, 4)-a/2, b/2)
            else:
                # q>=c iff n <= b/(c-a). Infinity gives q=a<c.
                bound = b/(c-a)
                last = bound.numerator // bound.denominator
                assert a+b/(last+1) < c
                if last:
                    solutions[linked, m] = last
                    for n in range(1, last+1):
                        d = F(3, 4)-(a+b/n)/2
                        assert d <= THRESHOLD
                        if d == THRESHOLD:
                            endpoints.add((linked, m, n))
                        isolated.add(d)
    assert solutions == {(False, 2): "all", (False, 3): 2, (False, 6): 2,
                         (True, 3): 4, (True, 6): "all", (True, 12): 3}
    assert endpoints == {(True, 3, 4), (True, 12, 3)}
    print("Sign field, split q=A+B/n, with 1/infinity=0")
    for (linked, m), last in solutions.items():
        a, b = sign_formula(m, linked)
        print(f"{'linked' if linked else 'independent':11}  m={m:2}  "
              f"A={str(a):5}  B={str(b):6}  n={'all' if last == 'all' else '1..'+str(last)}")
    base, step = families[True, 6]
    assert (base, step) == (F(11, 16), F(3, 32))
    assert families[False, 2] == (base, step/9)  # subfamily n -> 9n
    in_family = lambda d: d == base or (d < base and (step/(base-d)).denominator == 1)
    extra = {d for d in isolated if not in_family(d)}
    assert extra == {F(9, 16), F(91, 144), F(193, 288), F(199, 288),
                     F(89, 128), GAP_LEFT, THRESHOLD}
    assert base < max(extra-{THRESHOLD}) == GAP_LEFT < F(7, 10) < THRESHOLD
    assert THRESHOLD - GAP_LEFT == F(1, 288)
    assert min(extra) < base-step < min(extra-{F(9, 16)})
    print("Family 11/16 - 3/(32n), n positive or infinity")
    print("Extra values", ", ".join(map(str, sorted(extra))))
    print("First two densities", min(extra), base-step)
    print("Gap (403/576, 45/64). Upper endpoint only at linked (3,4) and (12,3).")
    # Local isomorphism requires determinant equality, so n=1.
    local = {F(3, 4)-sum(sign_formula(m, linked))/2 for linked, m in solutions}
    assert local == {F(9,16), F(19,32), F(91,144), F(193,288), F(43,64), F(65,96)}
    # For phases with square of order at least 2, the optimum on [0,1/2]
    # comes from m=6 linked. Compare affine functions at both endpoints.
    for u in (F(0), F(1,2)):
        for linked, m in solutions:
            a, b = sign_formula(m, linked)
            assert a + b*u <= F(1,8) + F(3,16)*u
    print("Local-isomorphism list and rotated comparison envelope checked.")


def check_twist():
    # In the GL(2,3) example the determinants coincide before twisting.
    # For each projective element there are two lifts with opposite
    # octahedral traces and the same dihedral trace. A nonzero match
    # needs equal magnitudes and a real phase, then exactly one lift works.
    slices = []
    for j in range(8):
        matches = 0
        for parity, nu, y in S4:
            # Squared trace of the standard S3 character on the quotient.
            x = 0 if parity else (4 if nu == 0 else 1)
            if x == y == 0:
                matches += 2
            elif x == y and j in (0, 4):
                matches += 1
        slices.append(matches)
    assert slices == [21, 12, 12, 12, 21, 12, 12, 12]
    assert 8*48 - sum(slices) == 270 and F(270, 384) == THRESHOLD
    print("Order-eight twist by projective counts: 270/384 = 45/64.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so that the checks are active.")
    kernel()
    check_outside_sign_field()
    check_sign_field()
    check_twist()
