#!/usr/bin/env python3
"""Second finite proof. Use the original two trace tests, with no auxiliary G.
All polynomials are lists of coefficients in increasing order modulo p.
"""
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O.")
p = 1000003
assert all(p % j for j in range(2, isqrt(p)+1))

def clean(a):
    while a and not a[-1]:
        a.pop()
    return a

def sub(a,b):
    size = max(len(a),len(b))
    return clean([(x-y)%p for x,y in zip(a+[0]*(size-len(a)),
                                         b+[0]*(size-len(b)))])

def mult(a,b):
    out = [0]*(len(a)+len(b))
    for j,c in enumerate(b):
        for i,v in enumerate(a):
            out[i+j] += c*v
    return clean([v%p for v in out])

def evaluate(a,b):
    out = []
    for c in reversed(a):
        out = sub(mult(out,b),[-c])
    return out

def remainder(a,b):
    r = list(a)
    inverse = pow(b[-1], -1, p)
    while len(r)>=len(b):
        factor = r[-1]*inverse % p
        r[-len(b):] = [(x-factor*y)%p for x,y in zip(r[-len(b):],b)]
        clean(r)
    return r

def drop(a,c):
    # Synthetic division by t-c, with all possible repetitions.
    while len(a)>1:
        q = [a[-1]]
        for x in a[-2:0:-1]:
            q.append((x+c*q[-1])%p)
        if (a[0]+c*q[-1])%p:
            break
        a = q[::-1]
    return a

t, g = [0,1], [4,p-4,1]
q = [[1],[1]]
r = [[1],[1]]
for m in range(2,768):
    # Q_m(t) and Q_m(g(t)) by independent polynomial recursions.
    e = m%2
    for terms,var in ((q,t),(r,g)):
        terms[:] = [terms[1], sub(terms[1] if e else mult(terms[1],var),terms[0])]
    if m<5:
        continue
    nodes = [4,p-5,1] if e else [0,4,p-5,1]
    interpolant = remainder(q[1],nodes)
    f = sub(q[1],interpolant)
    h = sub(r[1],evaluate(interpolant,g))
    if e:
        # The second normalized trace includes a factor x^2-2.
        h = mult(h,[p-2,1])
    roots = [0,1,4]
    if m in (8,9,10,16):
        roots.append(2)
    for c in roots:
        f=drop(f,c)
    assert f and f[-1]==1
    while f:
        h,f = f,remainder(h,f)
    assert len(h)==1, m
print("Direct trace equations passed for 5 <= m < 768 modulo",p)

