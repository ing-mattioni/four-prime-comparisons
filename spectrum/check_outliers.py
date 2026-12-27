#!/usr/bin/env python3
"""Exact checks for one dyadic obstruction with r tolerated misses.

Use Python 3.10+ and no dependencies. Groups are products of cyclic groups,
specified by their orders. For n trigger rows the finite event is existence
of a character taking value -1 on all but <=r rows. Compare a character-table
dynamic program with the coefficients obtained by inclusion-exclusion
grouped by the abstract span D. Separately count the highest coefficient
by partitions into independent cyclic subgroups of the dual of D.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod


def elements(G):
    return list(product(*map(range, G)))


def phase(G, x, y):
    """Integer numerator of the pairing in units of 1/exponent."""
    return sum(a*b*(max(G)//m) for a,b,m in zip(x,y,G)) % max(G)


def count_tuples(row_masks, width, r, upper):
    """Return successive laws of sets of surviving witnesses.

    Slot j records witnesses missed at most j times. The mask for a row
    records the witnesses satisfied on that row. Aggregate equal states.
    """
    initial = ((1 << width)-1,)*(r+1)
    law = {initial: 1}
    yield law
    for _ in range(upper):
        after = Counter()
        for state, mult in law.items():
            for hit, w in row_masks.items():
                target = tuple((v & hit) | prev for v,prev in zip(state,(0,)+state))
                if target[-1]:
                    after[target] += w*mult
        law = after
        yield law


def direct(G, r, nmax):
    rows = elements(G)
    # Equal fibers define identical tests even in the presence of outliers.
    fibers = sorted({sum(1 << i for i,x in enumerate(rows)
                         if 2*phase(G,x,c) == max(G)) for c in rows[1:]})
    masks = Counter(sum(1 << j for j,f in enumerate(fibers) if f >> i & 1)
                    for i in range(len(rows)))
    return [sum(law.values()) for law in count_tuples(masks,len(fibers),r,nmax)]


def binary_span(vectors):
    V = {0}
    for v in vectors:
        V |= {x ^ v for x in V}
    return len(V)


@lru_cache(None)
def ie_weight(residues, rank):
    """Inclusion-exclusion over all spanning subcollections of residues."""
    return sum((-1)**(j+1) for j in range(rank,len(residues)+1)
               for I in combinations(residues,j) if binary_span(I)==2**rank)


@lru_cache(None)
def span_coefficients(D, r):
    # The abstract product D also gives coordinates on its dual.
    rows = elements(D)
    bits = {c:sum((v%2) << j for j,v in enumerate(c)) for c in rows}
    ans = Counter()
    for x0 in rows[1:]:
        if any(2*v % m for v,m in zip(x0,D)):
            continue
        candidates = [c for c in rows if 2*phase(D,x0,c) == max(D)]
        # y = x - x0 is nonzero on each exceptional row.
        masks = Counter(sum(1 << j for j,c in enumerate(candidates)
                            if phase(D,y,c)==0) for y in rows[1:])
        laws = count_tuples(masks,len(candidates),r,(r*len(D))+1)
        for t, law in enumerate(laws):
            for state, mult in law.items():
                residues = frozenset(bits[c] for j,c in enumerate(candidates)
                                     if state[-1] >> j & 1)
                ans[t] += mult*ie_weight(residues,len(D))
    assert ans[r*len(D)+1] == 0
    return ans


def top_by_axes(D, r):
    """Count r exceptional rows in each independent cyclic direction.

    s is a bit mask for a nonzero involution, bit i selecting m_i/2.
    For depth h, C counts the r-tuples of nonzero elements generating a
    cyclic group of order 2^h whose unique involution equals s.
    """
    rank = len(D)
    sizes = {}
    for s in range(1,2**rank):
        max_order = min(m for i,m in enumerate(D) if s >> i & 1)
        total = 0
        for h in range(1,max_order.bit_length()):
            d = 2**(h-1)
            cyclic = prod(min(m,d) for m in D)//d
            total += cyclic*((2*d-1)**r - (d-1)**r)
        sizes[s] = total
    ways = sum(prod(sizes[s] for s in B) for B in combinations(sizes,rank)
               if binary_span(B)==2**rank)
    return (-1)**(rank+1)*factorial(rank*r)//factorial(r)**rank*ways


def subgroup_types(G):
    """Enumerate all nonzero subgroups and recover their cyclic factors."""
    rows = elements(G)
    start = frozenset([rows[0]])
    todo, seen = [start], {start}
    types = Counter()
    while todo:
        B = todo.pop()
        if B != start:
            # Dimension lost between 2^(i-1)B and 2^i B counts factors
            # with order at least 2^i.
            lengths = [1]*len(G)
            d = 1
            prev = len(B)
            while prev > 1:
                d *= 2
                new = len({tuple(d*x%m for x,m in zip(b,G)) for b in B})
                for i in range((prev//new).bit_length()-1):
                    lengths[i] *= 2
                prev = new
            D = tuple(n for n in lengths if n>1)
            assert prod(D)==len(B)
            types[D] += 1
        for g in rows[1:]:
            if g in B:
                continue
            Y = frozenset(tuple((a+i*b)%m for a,b,m in zip(x,g,G))
                          for i in range(max(G)) for x in B)
            if Y not in seen:
                seen.add(Y)
                todo.append(Y)
    return types


def verify(G, types, r):
    N = r*(len(G)+1)+1
    counts = direct(G,r,N+4)
    coeffs = Counter()
    for D, multiplicity in types.items():
        c = span_coefficients(D,r)
        top = c[r*len(D)]
        assert top == top_by_axes(D,r) and top*(-1)**(len(D)+1)>0
        for t,value in c.items():
            coeffs[prod(D), t] += value*multiplicity
    for n in range(N,len(counts)):
        computed = sum(c*comb(n,t)*Fraction(1,order**n)
                       for (order,t),c in coeffs.items())
        assert computed == Fraction(counts[n],prod(G)**n), (G,r,n,computed)
    print(f"G={G}, r={r}, n={N}..{N+4}, top for full span={coeffs[prod(G),r*len(G)]}")
    return len(counts)-N



def mixed_example():
    """For S={2,3}, check the eventual sum of the top span terms.

    The three T=C2 and one T=C4 give multiplicity 5 for B=C2 and 1
    for B=C4. The mass is indexed by j=log2|D|. These checks cover
    the marginal coefficients, before adding finite-core intersections.
    """
    for j in (4,5):
        y = 2**j
        for r in (1,2):
            c = (5*span_coefficients((y//2, 2),r)[2*r]
                   + span_coefficients((y//4, 4),r)[2*r])
            expected = 220-40*y if r == 1 else -81*y*y+528*y+1236
            assert c == expected, (j,r,c,expected)
            print(f"S={{2,3}}, j={j}, r={r}, combined top={c}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required.")
    total = 0
    for G in [(2,), (4,), (8,), (2,2), (4,2), (8,2), (4,4), (2,2,2), (4,2,2)]:
        types = subgroup_types(G)
        for r in (1,2):
            total += verify(G,types,r)
    print("Exact outlier probability checks:", total)
    mixed_example()
