#!/usr/bin/env python3
"""Exact finite part of the quadratic Euler test for m = 6q. See multiple6.md.

Standard library only. Coefficients are integers in ascending order.
The Bernstein tests cover closed intervals, including both endpoints.
"""

from itertools import accumulate


if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")


def add(p, r, sign=1):
    a = p + [0] * max(0, len(r) - len(p))
    for i, b in enumerate(r):
        a[i] += sign * b
    return a


def mul(p, r):
    a = [0] * (len(p) + len(r) - 1)
    for i, b in enumerate(p):
        for j, c in enumerate(r):
            a[i + j] += b * c
    return a


def twice_e2(trace):
    """Newton's identity, with the squared parameter t -> (t - 2)^2."""
    at_square = [trace[-1]]
    for c in reversed(trace[:-1]):
        at_square = mul([4, -4, 1], at_square)
        at_square[0] += c
    return add(mul(trace, trace), at_square, -1)


def discrepancy(q):
    # P_j(t) is the trace of Sym^(2j), with t the squared input trace.
    prev, p = [1], [-1, 1]
    for _ in range(1, 3 * q):
        prev, p = p, add(mul([-2, 1], p), prev, -1)
    delta = q % 2
    candidate = [1 - 2 * delta, (5 * delta - q) // 2, (q - delta) // 2]
    twice = add(twice_e2(p), twice_e2(candidate), -1)
    assert twice.pop() == 0
    assert len(twice) == 6 * q and twice[-1] == 2
    assert all(c % 2 == 0 for c in twice)
    return [c // 2 for c in twice]


def divide(p, root):
    """Exact division by t - root."""
    a = p[:]
    for i in range(len(p) - 1, 0, -1):
        a[i - 1] += root * a[i]
    assert a[0] == 0
    return a[1:]


def translate(p):
    """Return p(1+y) by Horner's rule in the factor 1+y.

    Each descending pass adding a coefficient to the one below it is
    a partial sum in reverse order. Prefix lengths decrease by one.
    """
    a = p[::-1]
    for k in range(len(a), 1, -1):
        a[:k] = accumulate(a[:k])
    return a[::-1]


def reciprocal_translate(p):
    """For n = len(p) - 1 return (1+y)^n p(y/(1+y))."""
    return translate(p[::-1])[::-1]


def cover(r, depth=0):
    """Return the number of positive leaves and maximum depth on [0,4]."""
    if min(r) > 0:
        return 1, depth
    assert depth < 10, "Incomplete Bernstein certificate"
    # Bisect the interval. Each new vector is scaled by a positive 2^n.
    n = len(r) - 1
    left = [c << (n - i) for i, c in enumerate(reciprocal_translate(r))]
    right = [c << i for i, c in enumerate(translate(r))]
    nl, dl = cover(left, depth + 1)
    nr, dr = cover(right, depth + 1)
    return nl + nr, max(dl, dr)


def certify_positive(h):
    # First test h(4+4y), then cover [0,4] by dyadic subintervals.
    scaled = [c << (2 * i) for i, c in enumerate(h)]
    assert min(translate(scaled)) > 0
    return cover(reciprocal_translate(scaled))


def scaled_value(p, a, b):
    """Return b^deg(p) p(a/b)."""
    v, power = 0, 1
    for c in reversed(p):
        v = a * v + c * power
        power *= b
    return v


def main():
    witnesses = {65: 176, 67: 172, 70: 188, 72: 178, 74: 174}
    cases = leaves = max_depth = max_leaves = 0
    for q in range(1, 76):
        limit = 63 if q % 2 else 68
        if q > limit and q not in witnesses:
            assert q >= (69 if q % 2 else 76)  # Analytic range.
            continue
        d = discrepancy(q)
        h = divide(divide(divide(d, 0), 1), 4)
        assert sum(i * c for i, c in enumerate(d)) == -3 * (q + q % 2)
        if q <= limit:
            count, depth = certify_positive(h)
            cases += 1
            leaves += count
            max_leaves = max(max_leaves, count)
            max_depth = max(max_depth, depth)
        else:
            a = witnesses[q]
            assert 0 < a < 256 and scaled_value(d, a, 256) < 0
            print(f"q={q}: D_q({a}/256) < 0")
    assert cases == 66
    print(f"{cases} positive quotients on [0,infinity), {leaves} Bernstein leaves")
    print(f"Maximum leaves per case: {max_leaves}. Maximum depth: {max_depth}.")
    print("All five rational witnesses verified.")


if __name__ == "__main__":
    main()
