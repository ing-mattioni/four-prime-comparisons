#!/usr/bin/env python3
"""Character, power and local L-factor checks with exact arithmetic."""
from collections import Counter
from itertools import product

if not __debug__: raise RuntimeError("Run without -O")

def T(t): return t-1
def V(t): return t**2-3*t+1
def B(t): return t**3-5*t**2+6*t-1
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
    return [p(1),sym(2,x),sym(2,y),sym(4,x),x*y,x,y,sym(3,x),x*sym(2,y)]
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
def seven(one,A,Ap,U,B,C2,CM,M2):
    return [A*U-(A+Ap+U+B), Ap*U-(A+Ap+U+B),
            U*B-(A+Ap+2*U+B), U*U-(one+A+Ap+2*U+2*B),
            C2-(one+A+Ap+U+B), CM-(A+Ap+2*U+2*B),
            M2-(one+2*A+2*Ap+3*U+2*B)]

for (x,z), R in zip(classes,rows):
    one,A,Ap,U,W,D,Dp,C,M=R
    assert seven(one,A,Ap,U,W,C*C,C*M,M*M)==[p()]*7
    assert one+3*A+3*Ap+5*U+4*W==(5*x*x*(x*x-1) if x==z else p())
    assert 2*D+2*Dp+4*C+6*M==(10*x*(x*x-1) if x==z else p())
    assert sym(8,x)==U+W and sym(9,x)==C+M
    assert sym(10,x)==A+Ap+U and sym(16,x)==Ap+2*U+W
    assert U*U-sym(4,powers(x,2))==2*(sym(6,x)+A)
    assert C*C+sym(3,powers(x,2))==2*(sym(6,x)+A)
    assert A*U==sym(6,x)+U+A
# Check U x U by polynomial identity on the diagonal (degree four).
for t in range(5):
    assert V(t)**2-(1+2*T(t)+2*V(t)+2*t)==t*(t-1)**2*(t-4)
# Order four: at both signs of sqrt(2), odd traces are handled by products.
t=2
A=Ap=t-1
U=V(t)
W=t
C2,CM,M2=t*(t-2)**2,t*(t-2)*(t-1),t*(t-1)**2
assert seven(1,A,Ap,U,W,C2,CM,M2)==[-4]*7
assert B(t)-Ap-W==-4
assert U**2-V((t-2)**2)==2*(B(t)+A)
assert C2+(t-2)*((t-2)**2-2)==2*(B(t)+A)
assert A*U==B(t)+U+A
print("Rank tests, four lift formulas, seven quotients and square identities passed.")
