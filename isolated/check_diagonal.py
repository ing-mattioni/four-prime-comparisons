#!/usr/bin/env python3
"""Check the all-degrees diagonal obstruction for binary icosahedral lifts.

Standard library only. Two independent computations: interpolation and
actual eigenvalue multisets from the affine E8 recursion. No global
automorphy or analytic claim is tested here.
"""
if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")
from fractions import Fraction as Q
from collections import Counter

# a + b phi, phi^2=1+phi, in Q(sqrt(5)).
def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def scale(c, x):
    return c*x[0], c*x[1]

def mul(x, y):
    a,b = x
    c,d = y
    return a*c+b*d, a*d+b*c+b*d

def symmetric(m, x):
    p, q = (0,0), (1,0)
    for _ in range(m):
        p,q = q,add(mul(x,q),scale(-1,p))
    return q

# At trace sqrt(2), both sides divided by (sqrt(2))^(m mod 2).
def order4(m):
    s1 = symmetric(m,(1,0))[0]
    rhs = Q(m+1,6)
    if m%2:
        rhs += Q(2,3)*s1
    else:
        rhs += Q(4,3)*s1 - Q(symmetric(m,(0,0))[0],2)
    return (1,1,1,0,-1,-1,-1,0)[m%8], rhs

def order5_even(m):
    assert m%2 == 0
    lhs = symmetric(m,(0,1))
    s0 = symmetric(m,(0,0))[0]
    s1 = symmetric(m,(1,0))[0]
    rhs = add(scale(Q(m+1,12),(1,2)),
              add(scale(Q(s1,3),(2,1)),scale(Q(s0,4),(1,-2))))
    return lhs,rhs

# For even m >= 18 and odd m >= 11 the interpolant at t=2 exceeds 1.
assert Q(19,6)-Q(4,3)-Q(1,2) > 1
assert Q(12,6)-Q(2,3) > 1
E = {m for m in range(5,18) if len(set(order4(m))) == 1}
assert E == {8,9,10,16}
print('order 4, columns: degree, actual trace, interpolated trace (normalized)')
for m in range(5,18):
    print(m,*order4(m))
# For m >= 10 even, the interpolant at t=phi^2 is >= phi+1/2.
lower = add(scale(Q(11,12),(1,2)),
            add(scale(Q(-1,3),(2,1)),scale(Q(-1,4),(-1,2))))
assert lower == (Q(1,2),1)
assert [order5_even(m)[1] for m in (6,8)] == [(1,2),(1,1)]
# Periodicity from the two-term recursion, and |S_m(phi)|<=phi.
assert [symmetric(m,(0,1)) for m in range(12)] == [
    (1,0),(0,1),(0,1),(1,0),(0,0),(-1,0),(0,-1),(0,-1),(-1,0),(0,0),(1,0),(0,1)]

# Independent exact verification. Nodes 1,D,A,C,U,M,B,D',A'.
# Weights in powers of the first eigenvalue on the diagonal.
weights = [(0,), (1,-1), (2,0,-2), (3,1,-1,-3), (4,2,0,-2,-4),
           (3,1,-1,1,-1,-3), (2,0,0,-2), (1,-1), (2,0,-2)]
edges = [(j,j+1) for j in range(7)] + [(5,8)]
ranks = tuple(map(len,weights))

def step(v):
    out = [0]*9
    for i,j in edges:
        out[i] += v[j]
        out[j] += v[i]
    return tuple(out)

def vectors(n):
    w,v = (0,)*9,(1,)+(0,)*8
    for _ in range(n):
        yield v
        v,w = tuple(x-y for x,y in zip(step(v),w)), v

def diff(m,n,v):
    # For projective order n one may work mod 2n because all weights
    # have the same parity. This also covers a lift of odd order n.
    right = Counter()
    for k,W in zip(v,weights):
        for j in W:
            right[j%(2*n)] += k
    left = Counter(j%(2*n) for j in range(-m,m+1,2))
    return tuple(right[j]-left[j] for j in range(2*n))

# 120-step induction. First two differences of v have the regular
# representation increment, which obeys the same recursion. All
# diagonal multiset differences are affine on each residue mod 120
# since 2n divides 120 for 1<=n<=5.
def regular_increment(m):
    return tuple(2*d if (W[0]-m)%2==0 else 0 for W,d in zip(weights,ranks))

V = list(vectors(245))
for m in (0,1):
    assert tuple(y-x for x,y in zip(V[m],V[m+120])) == regular_increment(m)
    assert step(regular_increment(m)) == tuple(2*d for d in regular_increment(m+1))
for m,v in enumerate(V):
    assert min(v)>=0 and sum(k*d for k,d in zip(v,ranks)) == m+1
for n in range(1,6):
    for m in range(5,125):
        d0 = diff(m,n,V[m])
        d1 = diff(m+120,n,V[m+120])
        slope = tuple(y-x for x,y in zip(d0,d1))
        if n<=3:
            assert not any(d0) and not any(slope)
        elif n==4 and m in E:
            assert not any(d0) and any(slope)
        else:
            assert any(d0)
            if any(slope):
                i = next(i for i,s in enumerate(slope) if s)
                k = Q(-d0[i],slope[i])
                assert (k<0 or k.denominator!=1 or
                        any(a+k*b for a,b in zip(d0,slope)))
# For n>=6 (including infinite n), S_m has >=6 distinct eigenvalues,
# and the local models have at most 5 (4 in odd degree).
assert [len({w for W in weights if W[0]%2==e for w in W}) for e in (0,1)] == [5,4]
print('All-degree multiset check passed. Order 4 allowed exactly for',sorted(E))
print('Orders 1,2,3 always allowed. Orders >=5 excluded in every degree >=5.')

# Joint check through bidegree (17,17). The outer automorphism exchanges
# D with D' and A with A'. Compute the tensor multiplicities recursively.
def outer(v):
    return tuple(v[k] for k in (0,7,8,3,4,5,6,1,2))

def joint(v, j):
    previous = (0,)*9
    for _ in range(j):
        v,previous = tuple(a-b for a,b in zip(outer(step(outer(v))),previous)),v
    return v

def powers(m):
    return range(-m,m+1,2)

def lp(m,j,n,r):
    # The normalized eigenvalue pairs are (a,a^-1), (a^r,a^-r).
    # All have an extra scalar b, with common determinant b^2. Keep
    # track of b symbolically, reducing only the exponent of a mod 2n.
    degree = m+j
    lhs = Counter(((x+r*y)%(2*n), degree-2*(degree//2))
                  for x in powers(m) for y in powers(j))
    nodes = ((0,0),(1,0),(2,0),(3,0),(4,0),(1,2),(1,1),(0,1),(0,2))
    rhs = Counter()
    for c,(i,k) in zip(joint(V[m],j),nodes):
        assert c>=0
        if not c:
            continue
        for x in powers(i):
            for y in powers(k):
                rhs[((x+r*y)%(2*n),i+k-2*((i+k)//2))] += c
    return lhs==rhs

allowed = set(range(5)) | E
for m in range(18):
    for j in range(18):
        diagonal = set(range(abs(m-j),m+j+1,2))
        assert lp(m,j,5,3)        # genuine order-five companion
        assert lp(m,j,4,1) == (diagonal<=allowed)
        assert lp(m,j,5,1) == (m+j<=4)
        if m*j and m+j>=5:
            assert (diagonal<=allowed) == ({m,j}=={1,9})
print('324 bidegrees passed: normalized tensors at diagonal orders 4 and 5, and paired order 5.')
