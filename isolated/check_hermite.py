#!/usr/bin/env python3
"""Independent exact checks of Hermite positivity and icosahedral quadrature.

No dependencies. Each polynomial in t is represented by its low-to-high
integer coefficients. These checks cover degrees 0..120 by default. The
generating-function calculation in the text, not this test, proves all degrees.
"""
if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")
from fractions import Fraction as Q
import sys

def norm(p):
    p=list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def add(*pp):
    r=[0]*max((len(p) for p in pp),default=0)
    for p in pp:
        for i,a in enumerate(p):
            r[i]+=a
    return norm(r)

def mul(*pp):
    r=(1,)
    for p in pp:
        if not (p and r):
            return ()
        rr=[0]*(len(p)+len(r)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(r):
                rr[i+j]+=a*b
        r=norm(rr)
    return r

def at(p,t):
    v=0
    for a in reversed(p):
        v=v*t+a
    return v

def hermite(p):
    # Newton interpolant with nodes 1,4,4.
    v=at(p,1)
    w=(at(p,4)-v)//3
    d=at(tuple(j*c for j,c in enumerate(p))[1:],4)
    h=add((v,),mul((w,),t1),mul(((d-w)//3,),t1,t4))
    assert at(h,1)==v and at(h,4)==at(p,4)
    assert at(tuple(j*c for j,c in enumerate(h))[1:],4)==d
    return h

def triangle(n):
    if n<0:
        return 0
    return sum((n-3*k)//2+1 for k in range(n//3+1))

def diagonal(p):
    # Integrate at t = 0,1,4 with masses 1/4, 1/3, 1/60.
    return Q(at(p,0),4)+Q(at(p,1),3)+Q(at(p,4),60)

def off_diagonal(p):
    # Trace in Q[t]/(t^2-3t+1), times the mass 1/5 per root.
    a,b=0,0
    for c in reversed(p):
        a,b=c-b,a+3*b
    return Q(2*a+3*b,5)

def check(N):
    q=[(1,),(1,)]
    for m in range(2,N+1):
        q.append(add(mul(t if m%2==0 else (1,),q[-1]),mul((-1,),q[-2])))
    for j in range(5):
        h=(0,)*j+(1,)
        assert diagonal(h)==[Q(a,5) for a in (3,2,3,7,23)][j]
        assert diagonal(h)+off_diagonal(h)==[1,1,2,5,14][j]
    squares=[mul(t if j%2 else (1,),p,p) for j,p in enumerate(q)]
    for m,p in enumerate(q):
        k,e=divmod(m,2)
        co=[triangle(k-3-j)+(1-e)*triangle(k-4-j) for j in range(k-2)]
        if k>=3:
            assert co[0]>=1 and co[-1]==1 and min(co)>=0
        H=add(*(mul((c,),squares[j]) for j,c in enumerate(co)))
        assert p==add(hermite(p),mul(t1,t4,t4,H))
        assert not H if k<3 else len(H)==k-2
        # Regular-character comparison and error.
        rank_test=mul((5*2**e,),t,t1)
        assert diagonal(mul(rank_test,hermite(p)))==m+1
        assert mul(rank_test,p)==add(mul(rank_test,hermite(p)),
            mul((5*2**e,),t,t1,t1,t4,t4,H))
    print('Hermite interpolation, positive square identities and quadrature checked for 0 <= m <=',N)

t,t1,t4=(0,1),(-1,1),(-4,1)

if __name__=='__main__':
    check(int(sys.argv[1]) if len(sys.argv)>1 else 120)

# Degree 5 through 11 one-trace tests via recurrence and ordinary interpolation.
def divide(f,g):
    assert g[-1]==1
    r=list(f)
    q=[0]*(len(f)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i]=r[i+len(g)-1]
        for j,c in enumerate(g):
            r[i+j]-=c*q[i]
    return norm(q),norm(r)

def single_trace():
    a,b=(1,),(1,)
    factors=[(1,),(1,),(-1,1),(-2,1),(2,-3,1),(4,-4,1),(-1,7,-5,1)]
    for m in range(2,12):
        a,b=b,add(mul((1,) if m%2 else t,b),mul((-1,),a))
        if m>=5:
            d=mul((1,) if m%2 else t,t1,t4)
            q,r=divide(b,d)
            assert q==factors[m-5]
            assert at(r,1)==at(b,1) and at(r,4)==at(b,4)
            assert m%2 or at(r,0)==at(b,0)
    print("First-trace factorizations for degrees 5 through 11 passed.")

if __name__=="__main__":
    single_trace()
