#!/usr/bin/env python3
"""Exact two-field example of the separation near q (Python 3.10+, stdlib).

A row consists of beta mod 3, two inertness bits s_i, and two z_i mod 2^L.
Each row has equal weight. Run both with independent z_i and with equal
parities. Field i triggers if beta != 0 and s_i = 0. Its torsion coordinate
is s_(1-i) in C2. Thus the two pure torsion witnesses give the SAME row
event V (the four-group example). A further finite comparison C fails
unless both fields are inert. This is a probability model for the witnesses,
not a computation of any absolute Galois group.

One method counts ordered tuples via every character. The other computes
coefficients of m^k via inclusion-exclusion on normalized row events.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def check(got, expected, *context):
    if got != expected:
        raise AssertionError((context, got, expected))


def tuple_counts(rows, m, kmax):
    # All Hom(C_m x C2, Q/Z), with phase in units of 1/(2m).
    allowed = {(t, z): sum(1 << (u + m*h) for h, u in product(range(2), range(m))
                           if (2*u*z + m*h*t) % (2*m) == m)
               for t, z in product(range(2), range(m))}
    full = (1 << (2*m)) - 1
    masks = Counter()
    for b, s, z in rows:
        mask = int(s != (1, 1))  # C
        for i in range(2):
            chars = allowed[s[1-i], z[i]] if b and not s[i] else full
            mask |= chars << (1 + 2*m*i)
        masks[mask] += 1
    # Intersect witnesses along the tuple. Zero cannot recover.
    states = {(1 << (1 + 4*m)) - 1: 1}
    counts = [1]
    for _ in range(kmax):
        new = Counter()
        for old, count in states.items():
            for mask, mult in masks.items():
                if old & mask:
                    new[old & mask] += count * mult
        states = new
        counts.append(sum(states.values()))
    return counts


def spectrum(rows, L):
    def event(predicate):
        return sum(1 << n for n, row in enumerate(rows) if predicate(*row))

    C = event(lambda b, s, z: s != (1, 1))
    events = [C]
    for i in range(2):
        # The trivial character's event is contained in V.
        V = event(lambda b, s, z: not b or s[i] or s[1-i] == 1)
        if i:
            check(V, events[1], L, "duplicated V")
        events.append(V)
        # Odd powers normalize any nontrivial free character at depth j.
        for j, h in product(range(1, L + 1), range(2)):
            events.append(event(lambda b, s, z: not b or s[i] or
                                z[i] % (1 << j) == (1 - h*s[1-i]) << (j - 1)))

    terms = Counter()
    for E in events:
        # U' = U + E - U*E for indicator functions on k-tuples.
        additions = Counter({E: 1})
        for A, c in terms.items():
            additions[A & E] -= c
        terms.update(additions)
    result = Counter()
    for A, c in terms.items():
        result[Q(A.bit_count(), len(rows))] += c
    return result


def verify(shared, lmax=5, kmax=8):
    q = Q(2, 3)
    p = lambda j: q + Q(1, 3 << j)
    previous = Counter()
    for L in range(lmax + 1):
        m = 1 << L
        rows = [(b, s, z) for b, s, z in product(range(3), product(range(2), repeat=2),
                                                 product(range(m), repeat=2))
                if not shared or (z[0] - z[1]) % 2 == 0]
        coeff = spectrum(rows, L)
        for k, count in enumerate(tuple_counts(rows, m, kmax)):
            check(sum(c * mass**k for mass, c in coeff.items()),
                  Q(count, len(rows)**k), shared, L, k, "tuple probability")
        if L >= 2:
            delta = coeff.copy()
            delta.subtract(previous)  # Keep negative coefficients.
            # For C2, H(x)=2-3x. Each marginal contributes
            # 2 p_L^k - 3 p_(L+1)^k + q^k. V is already in both marginals.
            # Intersecting a new event with C costs 1/4 of row mass.
            # At distinct fields and positive depths (L,j), the joint mass
            # is 1/2 + (2^-L + 2^-j + joint_hit)/6. With shared parity,
            # joint_hit is zero if j=1 and 2^(1-L-j) otherwise. With
            # independent coordinates it is 2^(-L-j). Thus at most 31/48.
            high = {r: c for r, c in delta.items() if c and r > Q(31, 48)}
            check(high, {p(L): 4, p(L+1): -6, q: 2}, shared, L, "increment")
        previous = coeff
    print(f"PASS shared_parity={shared}, depths 0..{lmax}, lengths 0..{kmax}, "
          f"separated increments 2..{lmax}")


if __name__ == "__main__":
    verify(False)
    verify(True)
