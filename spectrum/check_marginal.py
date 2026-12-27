#!/usr/bin/env python3
"""Exact finite checks for a single (K, beta) character obstruction.

Run with Python 3.8+ and no extra packages. A tuple T lists cyclic orders.
At depth L the group is C_(2^L) x T. For n trigger rows, failure means
one character takes value -1 on every row. The first count uses only the
character table, with a bit mask for the witnesses surviving each row.
Combining equal masks counts ALL ordered tuples, including repetitions.

Independently enumerate subgroups of T and the laws of their random spans.
Compare the finite and infinite formulas, depth increments and the binomial
transform of the infinite tail. This checks identities on examples only.
It does not use a Galois oracle or test intersections of different events.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def check(actual, expected, *context):
    if actual != expected:
        raise AssertionError((context, actual, expected))


def elements(group):
    return list(product(*(range(m) for m in group)))


def log2size(size):
    d = size.bit_length() - 1
    check(1 << d, size, "power of two")
    return d


def character_counts(group, nmax):
    """Integer counts from the explicit pairing, in units of 1/exponent."""
    rows = elements(group)
    exponent = max(group)
    weights = [exponent // m for m in group]
    masks = Counter()
    for row in rows:
        a = [w * x for x, w in zip(row, weights)]
        mask = 0
        for i, chi in enumerate(rows):
            phase = sum(u * v for u, v in zip(a, chi)) % exponent
            if 2 * phase == exponent:
                mask |= 1 << i
        masks[mask] += 1
    states = {(1 << len(rows)) - 1: 1}
    counts = [1]  # No triggers means failure.
    for _ in range(nmax):
        new = Counter()
        for old, count in states.items():
            for mask, mult in masks.items():
                common = old & mask
                if common:  # The empty mask can never recover.
                    new[common] += count * mult
        states = new
        counts.append(sum(states.values()))
    return counts


def span_laws(T, nmax):
    """Enumerate all subgroups by adjoining elements, then propagate counts."""
    rows = elements(T)
    zero = frozenset([rows[0]])
    transitions = {}
    todo = [zero]
    while todo:
        B = todo.pop()
        if B in transitions:
            continue
        targets = Counter()
        for g in rows:
            bigger = frozenset(
                tuple((a + i * b) % m for a, b, m in zip(v, g, T))
                for v in B for i in range(max(T, default=1))
            )
            targets[bigger] += 1
        transitions[B] = targets
        todo.extend(targets.keys() - transitions.keys())
    laws = [{zero: 1}]
    for k in range(1, nmax):
        counts = Counter()
        for B, count in laws[-1].items():
            for bigger, mult in transitions[B].items():
                counts[bigger] += count * mult
        check(sum(counts.values()), len(rows) ** k, T, k, "span total")
        laws.append(counts)
    return list(transitions), laws


def killed(T, B, j):
    return sum(all((a << j) % m == 0 for a, m in zip(v, T)) for v in B)


def polynomials(T, groups, lmax):
    """Coefficient lists, starting with the constant term.

    F_j modifies each summand of F by |B[2^j]|/|B|. H controls the
    increments once 2^j kills T. Identify the dual of T with T.
    """
    size = prod(T)
    terms = log2size(size) + 1
    F, H = [0] * terms, [0] * terms
    Fj = [[0] * terms for _ in range(lmax + 1)]
    for B in groups:
        d = log2size(len(B))
        rank = log2size(killed(T, B, 1))
        c = Q(prod(1 - 2**i for i in range(1, rank + 1)), len(B))
        F[d] += c
        H[d] += (size // len(B)) * prod(1 - 2**i for i in range(2, rank + 2))
        for j in range(1, lmax + 1):
            Fj[j][d] += c * Q(killed(T, B, j), len(B))
    return F, H, Fj


def evaluate(coeff, x):
    return sum(c * x**i for i, c in enumerate(coeff))


def transformed_tail(H, L, b, k):
    """Sum the pole expansion exactly, grouping its constant-weight tail."""
    a = Q(b - 1, 2 * b)
    q = 1 - a
    value = weight = 0
    for j, c in enumerate(H[:-1], L + 1):
        weight += c
        value += weight * ((q + a / 2**j)**k - q**k)
    first = L + len(H)
    # Sum [(q+a/2^j)^k - q^k] over j >= first using geometric series.
    value += sum(H) * sum(comb(k, n) * q**(k - n) * a**n
                          * Q(1, 2**(first * n)) / (1 - Q(1, 2**n))
                          for n in range(1, k + 1))
    return value


def verify(T, nmax):
    size = prod(T)
    e = max(1, log2size(max(T, default=1)))
    lmax = max(3, e + 1)
    groups, laws = span_laws(T, nmax)
    F, H, Fj = polynomials(T, groups, lmax)
    check(sum(H), evaluate(F, 4), T, "H(1) = F(4)")
    check(sum(H) % 2, 1, T, "odd limiting coefficient")
    inf = [Q(1)]
    for n, law in enumerate(laws, 1):
        x = Q(1, 2**n)
        check(evaluate(F, 2 * x), Q(sum(c * len(B) for B, c in law.items()),
                                    size**n), T, n, "first moment")
        check(evaluate(H, x), Q(sum(c * len(B)**2 for B, c in law.items()),
                                size**n), T, n, "second moment")
        inf.append(1 - (1 - 2*x) * evaluate(F, 4*x) / (1 - x))
    previous = None
    transforms = 0
    for L in range(lmax + 1):
        counts = character_counts((2**L,) + T, nmax)
        p = [Q(c, (size * 2**L)**n) for n, c in enumerate(counts)]
        for n, law in enumerate(laws, 1):
            x = Q(1, 2**n)
            good = x**L * evaluate(F, 2*x) + (1 - 2*x) * sum(
                x**m * evaluate(Fj[L - m], 4*x) for m in range(L))
            check(1 - p[n], good, T, L, n, "finite formula")
            if L:
                moment = Q(sum(c * len(B) * killed(T, B, L)
                               for B, c in law.items()), size**n)
                check(p[n] - previous[n], x**L * moment, T, L, n, "increment")
            if L >= e - 1:
                check(inf[n] - p[n], x**(L + 1) * evaluate(H, x) / (1 - x),
                      T, L, n, "scaled infinite tail")
        if L >= e - 1:
            for b in (3, 5, 7):
                a = Q(b - 1, 2 * b)
                for k in range(nmax + 1):
                    direct = sum(comb(k, n) * a**n * (1 - a)**(k - n)
                                 * (inf[n] - p[n]) for n in range(k + 1))
                    check(transformed_tail(H, L, b, k), direct,
                          T, L, b, k, "pole expansion")
                    transforms += 1
        previous = p
    print(f"T={str(T):16s}  L=0..{lmax}  H(1)=F(4)={sum(H):6d}  H={H}")
    return (lmax + 1) * nmax, transforms


if __name__ == "__main__":
    examples = [(), (2,), (4,), (8,), (16,), (2, 2), (4, 2), (4, 4), (8, 2),
                (2, 2, 2), (4, 2, 2), (2, 2, 2, 2)]
    results = [verify(T, nmax=7) for T in examples]
    finite, transformed = map(sum, zip(*results))
    print(f"PASS: {finite} finite probabilities (n=1..7), "
          f"{transformed} transformed tails (k=0..7, b=3,5,7).")
