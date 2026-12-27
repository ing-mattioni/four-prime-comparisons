#!/usr/bin/env python3
"""Level 23 tower. Exact character and tuple checks on two finite quotients.

R = C_11 x C_(23^d), B = C_3 x C_(23^d), with d=1,2. A split row (x,y)
has trace chi(x)(theta(y)+theta(y)^-1). Both scalar and rotation orders
are odd, so trace equality means equal scalars and equal rotations up to
inversion. A mask records where a pair agrees. Inert rows always agree.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd


def tuple_dp(masks, weights):
    """Track *all* surviving pair masks, without taking maximal elements."""
    masks = sorted(masks)
    states = {(1 << len(masks)) - 1: 1}
    rows = [(sum(1 << j for j, m in enumerate(masks) if m >> i & 1), w)
            for i, w in enumerate(weights)]
    for k in range(1, 7):
        nxt = Counter()
        for old, count in states.items():
            for good, w in rows:
                if old & good:
                    nxt[old & good] += count*w
        states = nxt
        yield Q(sum(states.values()), sum(weights)**k)


def inclusion_exclusion(events, weights):
    ans = [Q(0)]*6
    for n in range(1, len(events)+1):
        for group in combinations(events, n):
            w = sum(w for i, w in enumerate(weights) if all(m >> i & 1 for m in group))
            p = Q(w, sum(weights))
            for k in range(1, 7):
                ans[k-1] += (-1)**(n+1)*p**k
    return ans


def check(d):
    R, B = 11*23**d, 3*23**d
    # Cyclic coordinates by CRT. Every kernel test is constant on gcd classes.
    xs = Counter(gcd(i, R) for i in range(R))
    ys = Counter(gcd(i, B) for i in range(B))
    rows = [(x, y, a*b) for x, a in xs.items() for y, b in ys.items()]
    rows.append((0, 0, R*B))  # inert
    weights = [w for x, y, w in rows]
    full = (1 << len(rows)) - 1

    def mask(test):
        return sum(1 << i for i, (x, y, w) in enumerate(rows) if test(x, y))

    # All scalar differences and all pairs t,u of nontrivial B characters
    # modulo inversion. For fixed t the scalar of the target may be arbitrary.
    scalar = {mask(lambda x, y: a*x % R == 0) for a in range(R)}
    kernels = [mask(lambda x, y: a*y % B == 0) for a in range(B)]
    reps = range(1, (B+1)//2)
    families = {}
    for t in reps:
        order = B // gcd(t, B)
        agreements = {kernels[(t-u) % B] | kernels[t+u] for u in reps}
        assert families.setdefault(order, agreements) == agreements
    families[None] = set.union(*families.values())

    s11 = mask(lambda x, y: x % 11 == 0)
    s23 = mask(lambda x, y: x % 23 == 0)
    b3 = mask(lambda x, y: y % 3 == 0)
    b23 = mask(lambda x, y: y % 23 == 0)
    for order, anti in families.items():
        if order is None or order == 3*23:
            predicted = {b3 | b23}
        elif order == 3:
            predicted = {b23}
        elif order % 3:
            predicted = {b3, b23}
        else:
            deep = mask(lambda x, y: y % (order//3) == 0)
            predicted = {b23, b3 | deep}
        for common in (False, True):
            actual = {s & a for s in ({full} if common else scalar) for a in anti}
            actual.remove(full)  # identical forms
            maximal = {m for m in actual if not any(m != n and m & n == m for n in actual)}
            events = predicted if common else predicted | {s11, s23}
            assert maximal == events, (d, order, common, maximal, events)
            failure = list(tuple_dp(actual, weights))
            assert failure == inclusion_exclusion(events, weights), (d, order, common)
            if order is None and not common:
                assert 1-failure[0] == Q(440, 1587)
    print(f"PASS d={d}, {R*len(reps)} forms, all targets and unrestricted, "
          "both determinant rules, maximal masks and densities k=1..6")


if __name__ == "__main__":
    check(1)
    check(2)
