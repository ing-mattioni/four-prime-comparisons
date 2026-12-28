#!/usr/bin/env python3
"""Exact finite checks for the two-trace lemma. Python 3.8+, no dependencies."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Use Python without -O so that all checks run.")

# Polynomials in t in ascending degree. The empty tuple represents zero.
def trim(p):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def add(*terms):
    out=[0]*max(map(len,terms))
    for p in terms:
        for i,b in enumerate(p):
            out[i]+=b
    return trim(out)

def mul(*terms):
    out=(1,)
    for p in terms:
        if not out or not p:
            return ()
        r=[0]*(len(p)+len(out)-1)
        for i,a in enumerate(out):
            for j,b in enumerate(p):
                r[i+j]+=a*b
        out=trim(r)
    return out

def compose(f,g):
    r=()
    for b in reversed(f):
        r=add((b,),mul(r,g))
    return r

def exact_div(f,g):
    assert g[-1] in (1,-1)
    out=[0]*max(0,len(f)-len(g)+1)
    r=list(f)
    for i in reversed(range(len(out))):
        out[i]=r[i+len(g)-1]*g[-1]
        for j,b in enumerate(g):
            r[i+j]-=out[i]*b
    assert not any(r)
    return trim(out)

one,t,v,w,g=(1,),(0,1),(-1,1),(4,-1),(4,-4,1)
E={8,9,10,16}
def interpolation(m,h):
    a=(1,0,-1,0)[m%4]
    b=(1,1,0,-1,-1,0)[m%6]
    if m%2:
        return add(mul((h,),v),mul((Q(b,3),),w))
    return add(mul((h,),t,v),mul((Q(b,3),),t,w),mul((Q(-a,4),),v,w))

def obstruction(I,e):
    y=mul(t if e else one,I,I)
    z=compose(I,g)
    return add(mul(w,y,y),mul((-4,),y),mul(t,g if e else one,z,z))

# Encode h by t^12. Before division the genuine t-degree is at most 9.
for m in range(12):
    e=m%2
    I=add(interpolation(m,0),mul((0,)*12+(1,),v,one if e else t))
    poly=obstruction(interpolation(m,0),e)
    # Substitution t -> g in the I(g) term must keep h fixed.
    y=mul(t if e else one,I,I)
    z=add(compose(interpolation(m,0),g),mul((0,)*12+(1,),compose(v,g),one if e else g))
    enc=add(mul(w,y,y),mul((-4,),y),mul(t,g if e else one,z,z))
    assert enc[:len(poly)]==poly and len(enc)<=58
    blocks=[exact_div(trim(enc[12*j:12*j+12]),mul(t,w,v,v)) for j in range(5)]
    assert blocks[4]==mul(t,one if e else mul(t,t),v,v)
    assert all(len(p)<=6-2*e for p in blocks)
    assert all(sum(map(abs,p))<=b for p,b in zip(blocks,[47,47,256,34]))
assert Q(16,64)+7*(Q(256,64**2)+Q(47,64**3)+Q(47,64**4))<1
print("Two-trace coefficient bounds checked in all 12 residue classes.")

def rem(f,g,p):
    r=list(f)
    inv=pow(g[-1],-1,p)
    for i in range(len(r)-len(g),-1,-1):
        a=(r[i+len(g)-1]*inv)%p
        for j,b in enumerate(g):
            r[i+j]=(r[i+j]-a*b)%p
    return trim(r)

def coprime(f,g,p):
    a,b=(trim(c%p for c in poly) for poly in (f,g))
    while b:
        a,b=b,rem(a,b,p)
    return len(a)==1

primes=(65521,)
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in primes)
qa,qb=one,one
for m in range(2,768):
    e=m%2
    qa,qb=qb,add(mul(one if e else t,qb),mul((-1,),qa))
    if m<5:
        continue
    I=interpolation(m,Q(m+1,6 if e else 12))
    assert all(a.denominator==1 for a in I)
    I=tuple(map(int,I))
    F=add(qb,mul((-1,),I))
    assert F[-1]==1
    for root in (0,1,4,2) if m in E else (0,1,4):
        while not compose(F,(root,)):
            F=exact_div(F,(-root,1))
    G=obstruction(I,e)
    assert any(coprime(F,G,p) for p in primes),m
print("Two-trace exclusion checked for 5 <= m < 768 via modular polynomial gcds.")
