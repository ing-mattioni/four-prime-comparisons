"""Exact checks for sections 8-9. Python 3.9+, no dependencies."""
from fractions import Fraction as F
from collections import Counter
from itertools import product

if not __debug__: raise RuntimeError("Run without -O")

def T(t): return t-1
def V(t): return t**2-3*t+1
def B(t): return t**3-5*t**2+6*t-1
def c5(t): return t**2-4*t+3

# Each identity has bidegree at most (6,2). Seven times three grid points
# certify its polynomial identity by univariate interpolation in each variable.
for t,y in product(range(7),range(3)):
    assert t*c5(t)**2==1+V(t)*B(t)
    assert t*c5(t)*T(y)==(B(t)+V(t))*T(y)
    assert t*(c5(t)-T(y))**2==t*((t-2)**2-y)**2
    W=F(B(t)**2-B((t-2)**2),2)-T(y)*(B(t)-T(y))-T(y)
    H=W-T(y)-V(y)+V(t)-T(t)
    assert H==t*(t-2)*(t-3)*((t-2)**2-y)
    assert B(t)-T(t)==t*(t**2-5*t+5)
    assert (t**2-5*t+5)**2-1==(t-1)*(t-2)*(t-3)*(t-4)
print("Sixth power identities and exterior square factorization passed.")

# Residual measure of a hypothetical triple. Both recursions come from
# the quadratic satisfied by the two atoms on each nonzero part.
r=[F(2,5),F(1,5),F(1,5)]
nonconstant=[F(3,5),F(4,5)]
while len(r)<6: r.append(8*r[-1]-6*r[-2])
while len(nonconstant)<6:
    nonconstant.append(3*nonconstant[-1]-nonconstant[-2])
assert r==[F(x,5) for x in [2,1,1,2,10,68]]
assert [x+y for x,y in zip(r,nonconstant)]==[1,1,2,5,14,45]
assert r[0]-F(1,6)==F(7,30)
assert F(7,30)*4-2*F(11,300)*10==r[1]
assert F(7,60)**2>10*F(11,300)**2
assert sum(a*b for a,b in zip(r,[36,-96,76,-16,1]))/36==F(1,6)
assert r[5]-16*r[4]+76*r[3]-96*r[2]+36*r[1]==0
# Multiply by (L-1)^2 to get polynomials of degree at most three in L.
for L in map(F,range(4,8)):
    b=(L-2)/(L-1)
    tail=r[4]-(L+2*b)*r[3]+(2*b*L+b**2)*r[2]-L*b**2*r[1]
    assert tail==(-L**2+8*L-6)/(5*(L-1))
    if L==4: assert tail==F(2,3)
print("Triple moments, 2/3 tail, and tenth moment 45 passed.")

# Arithmetic in Z[(1+sqrt(5))/2]. Represent a+b*phi as a pair.
class Phi(tuple):
    def __new__(cls,a=0,b=0): return tuple.__new__(cls,(a,b))
    def __neg__(self): return Phi(-self[0],-self[1])
    def __add__(self,w):
        a,b=self
        c,d=asphi(w)
        return Phi(a+c,b+d)
    __radd__=__add__
    def __sub__(self,w): return self+(-w)
    def __rsub__(self,w): return (-self)+w
    def __mul__(self,w):
        a,b=self
        c,d=asphi(w)
        return Phi(a*c+b*d,a*d+b*c+b*d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        u=Phi(1)
        for _ in range(n): u=u*self
        return u
def asphi(a): return a if isinstance(a,Phi) else Phi(a)
def sym(n,x):
    a,b=Phi(1),x
    for _ in range(n): a,b=b,x*b-a
    return a
def powers(x,n):
    a,b=Phi(2),x
    for _ in range(n): a,b=b,x*b-a
    return a

phi=Phi(0,1)
p=Phi
classes=[(p(2),p(2)),(p(-2),p(-2)),(p(),p()),(p(1),p(1)),(p(-1),p(-1)),
         (phi,1-phi),(-phi,phi-1),(1-phi,phi),(phi-1,-phi)]
sizes=[1,1,30,20,20,12,12,12,12]
assert len(set(classes))==9 and sum(sizes)==120
for x,y in classes:
    t,u=x*x,y*y
    assert V(t)==V(u)
    assert sym(3,x)==sym(3,y)
    assert sym(5,x)==x*T(u)
    assert sym(6,x)==T(u)+x*y
    assert B(t)==T(u)+x*y
    assert x*T(u)==y*T(t)
    for k in range(1,61):
        assert (powers(x,k),powers(y,k)) in classes
def row(x,y):
    return [p(1),sym(2,x),sym(2,y),sym(4,x),x*y,x,y,sym(3,x),sym(5,x)]
rows=[row(x,y) for x,y in classes]
assert sum(x*x for x in rows[0])==p(120)
def inner(a,b):
    return sum(x*y*k for x,y,k in zip(a,b,sizes))
chars=list(zip(*rows))
for i,j in product(range(9),repeat=2):
    assert inner(chars[i],chars[j])==p(120*(i==j))
counts=Counter()
for (x,y),k in zip(classes,sizes): counts[x*x,y*y]+=k
hi,lo=phi**2,(1-phi)**2
assert counts=={(p(4),p(4)):2,(p(),p()):30,(p(1),p(1)):40,
                (hi,lo):24,(lo,hi):24}
assert sum(k for (x,y),k in zip(classes,sizes) if x==y)==72
for j in range(6):
    assert sum(t**j*k for (t,u),k in counts.items())==p(120*[1,1,2,5,14,42][j])
assert sum(t**3*u*k for (t,u),k in counts.items())==p(120*6)
print("Nine binary icosahedral character rows, all 81 inner products and power maps passed.")
# Additional regression, independent of the all-degree finite group argument.
for n in range(61):
    for side in [0,1]:
        vals=[sym(n,xy[side]) for xy in classes]
        coeff=[inner(vals,c) for c in chars]
        for j,(a,b) in enumerate(coeff):
            assert b==0 and a>=0 and a%120==0
            assert not a or (j>=5)==bool(n%2)
        assert [sum((v[0]//120)*c for v,c in zip(coeff,R)) for R in rows]==vals
print("Both symmetric-power decompositions through degree 60 passed.")
print("All companion checks passed.")
