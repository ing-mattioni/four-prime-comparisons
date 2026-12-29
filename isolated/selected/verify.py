"""Reproduce the individual Euler-coefficient tests using exact integer polynomials."""
from collections import Counter
from functools import lru_cache
import sys
import sympy as sp

x, t = sp.symbols("x t")
one = sp.Poly(1, x, domain=sp.ZZ)
zero = sp.Poly(0, x, domain=sp.ZZ)

def sym(m):
    return list(range(-m, m+1, 2))

def tensor(a,b):
    return [i+j for i in a for j in b]

# Restrict the nine lists of the affine E8 construction to D = D'.
a, b = sym(1), sym(2)
blocks = [sym(0), a, b, sym(3), sym(4), tensor(a,b), tensor(a,a), a,b]

def candidate(m):
    prev, cur = [0]*9, [1]+[0]*8
    for _ in range(m):
        nxt = [-n for n in prev]
        for i,j in [(i,i+1) for i in range(7)]+[(5,8)]:
            nxt[i] += cur[j]
            nxt[j] += cur[i]
        prev, cur = cur, nxt
    assert min(cur) >= 0
    out = [e for count,block in zip(cur,blocks) for e in block*count]
    assert len(out) == m+1
    return out

@lru_cache(None)
def power(k):
    """alpha^k+alpha^(-k), for alpha+alpha^(-1)=x."""
    if k==0: return 2*one
    if k==1: return sp.Poly(x, x, domain=sp.ZZ)
    return power(1)*power(k-1)-power(k-2)

def coefficients(weights):
    """Elementary symmetric functions. The Euler sign cancels in each comparison."""
    c = Counter(weights)
    assert c == Counter(-i for i in weights)
    out = [one]
    def multiply(f):
        nonlocal out
        prod = [zero]*(len(out)+len(f)-1)
        for i,g in enumerate(out):
            for j,h in enumerate(f):
                prod[i+j] += g*h
        out = prod
    for _ in range(c[0]):
        multiply([one,one])
    for k in sorted(c):
        if k>0:
            for _ in range(c[k]):
                multiply([one,power(k),one])
    assert out == out[::-1] and len(out)==len(weights)+1
    return out

def differences(m):
    """Divide out x if necessary, then substitute t=x^2."""
    f,g=coefficients(sym(m)),coefficients(candidate(m))
    for j in range(1,(m+1)//2+1):
        d=f[j]-g[j]
        assert all(i%2==(m*j)%2 for (i,),v in d.terms() if v)
        yield j,sp.Poly.from_dict({(i//2,):v for (i,),v in d.terms()}, t, domain=sp.ZZ)

def successful(m,d):
    if d.is_zero:
        return False
    for root in ([0,1,2,4] if m in (8,9,10,16) else [0,1,4]):
        while d.eval(root)==0:
            d=d.exquo(sp.Poly(t-root,t))
    # Isolate all positive real roots, including repeated ones.
    return not d.intervals(inf=0)

def certificates():
    g = sp.Poly(t**8-16*t**7+107*t**6-387*t**5+818*t**4-1018*t**3+714*t**2-254*t+37,t)
    assert dict(differences(12))[2] == sp.Poly(t*(t-4)*(t-1),t)*g
    for a0 in range(8):
        h=sum(int(v)*2**(8-i)*(a0+(a0+1)*t)**i*(1+t)**(8-i) for (i,),v in g.terms())
        h=sp.Poly(h,t)
        assert h.eval(0)>0 and min(h.all_coeffs())>=0
    assert min(g.shift(4).all_coeffs())>0
    intervals=[(1,2,4),(2,3,4),(1,2,4),(1,2,4),(5,6,2),(1,2,4),(33,34,32),(30,31,16)]
    for j,d in differences(16):
        lo,hi,den=intervals[j-1]
        l,r=sp.Rational(lo,den),sp.Rational(hi,den)
        assert d.eval(l)*d.eval(r)<0
        assert not any(l<=s<=r for s in (0,1,2,4))
    print("Degree 12 positivity and all eight degree 16 sign changes verified.")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions.")
    certificates()
    for m in range(5,1+(int(sys.argv[1]) if len(sys.argv)>1 else 24)):
        print(m,[j for j,d in differences(m) if successful(m,d)],flush=True)
