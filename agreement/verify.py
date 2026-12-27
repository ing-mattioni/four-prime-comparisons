"""Exact checks for the two polynomial inequalities. Python 3.9+, standard library.
Run normally, without -O. No sampling or optimization is part of the proof.
"""
from fractions import Fraction as F
from math import comb
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions")

Q = [
 [2548,-217,-3051,-74,-1286,719],
 [-217,1336,235,-463,-1094,-52],
 [-3051,235,3800,181,1063,-908],
 [-74,-463,181,218,178,-51],
 [-1286,-1094,1063,178,3464,-211],
 [719,-52,-908,-51,-211,218]]
B = [[925,-317,-906],[-317,110,311],[-906,311,888]]
C = [[48,-217,102],[-217,984,-463],[102,-463,218]]
def det(M):
    if not M: return 1
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in M[1:]])
               for i,a in enumerate(M[0]))
def minors(M):
    assert M==[list(row) for row in zip(*M)]
    m=[det([r[:i] for r in M[:i]]) for i in range(1,len(M)+1)]
    assert min(m)>0
    return m
for M in [Q,B,C]:
    print("leading minors", minors(M))

# Exact expansion of the polynomial in the signed, normalized traces x,y.
def quad(M,w):
    return sum(a*x*y for row,x in zip(M,w) for a,y in zip(row,w))
mon=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
P={}
for mat,offset in [(Q,0),(B,1)]:
    for i,row in enumerate(mat):
        for j,c in enumerate(row):
            a=2*(mon[i][0]+mon[j][0]+offset)
            b=2*(mon[i][1]+mon[j][1]+offset)
            for k,l in product(range(a+1),range(b+1)):
                e=(a+b-k-l,k+l)
                P[e]=P.get(e,0)+F(c*comb(a,k)*comb(b,l)*(-1)**l,2**(a+b))
P={k:v for k,v in P.items() if v}
print("nonzero coefficients (x exponent, y exponent)",{k:str(P[k]) for k in sorted(P)})
assert all((not i*j or max(i,j)<=4) and (i+j)%2==0 for i,j in P)
# Check degree <=8 polynomial on the diagonal by 9 exact evaluations.
for x in range(9):
    assert sum(c*x**(i+j) for (i,j),c in P.items())==2500+quad(C,[1,x*x,x**4])
m=[1,0,1,0,2,0,5,0,14]
expect=sum(c*m[i]*m[j] for (i,j),c in P.items())
assert expect==F(4917,4)
print("expectation",expect,"trace bound",1-expect/2500)

# Coefficients of F(X,Y), with X,Y squared absolute values.
D={(0,0):-171,(1,0):1308,(2,0):100,(3,0):-86,(1,1):-2198,
   (2,1):712,(2,2):-220,(0,1):-342,(0,2):336,(0,3):-69,(1,2):543}
assert sum(c*m[2*i]*m[2*j] for (i,j),c in D.items())==324
def triangular(pos):
    # 2400-F(t+h,t) or -F(t,t+h)
    poly=[[0]*4 for _ in range(5)]
    poly[0][0]=2400*pos
    for (i,j),c in D.items():
        if not pos: i,j=j,i
        for k in range(i+1):
            poly[i+j-k][k]-=c*comb(i,k)
    return poly
def intervals(breaks):
    v=[(0,1)]+[(r.numerator,r.denominator) for r in breaks]+[(1,0)]
    return list(zip(v,v[1:]))
def matrix(d,seg):
    # column i consists of coefficients of (a+b*r)^i(c+d'*r)^(d-i)
    (a,c),(b,e)=seg
    return [[sum(comb(i,k)*a**(i-k)*b**k*comb(d-i,j-k)*c**(d-i-j+k)*e**(j-k)
             for k in range(max(0,j-d+i),min(j,i)+1)) for i in range(d+1)]
             for j in range(d+1)]
ts=intervals([F(2,5),F(3,5),F(9,10),F(23,20),2,F(11,5)])
hs=intervals([F(13,5),F(14,5),F(13,4),F(17,5)])
for pos in (0,1):
    p=triangular(pos)
    print("positive side" if pos else "negative side")
    count=0
    for it in ts:
        mins=[]
        for ih in hs:
            M,N=matrix(4,it),matrix(3,ih)
            coeffs=[sum(row[i]*p[i][j]*col[j] for i,j in product(range(5),range(4)))
                    for row,col in product(M,N)]
            assert min(coeffs)>=0
            count+=len(coeffs)
            mins.append(min(c for c in coeffs if c))
        print("  minimum nonzero coefficient in each cell:", *mins)
    print("nonnegative coefficients",count)
print("one-sided bound",F(324,2400))

# Exact finite distribution with the specified even moments. Solve for weights.
nodes=[(0,26),(0,27),(4,4),(5,5),(11,44),(14,1000),(20,20),(21,21)]
nodes=[(F(x,10),F(y,10)) for x,y in nodes]
exps=[(0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1),(2,2)]
rows=[[(x**i*y**j+x**j*y**i)/2 for x,y in nodes]+[F(m[2*i]*m[2*j])] for i,j in exps]
a=[r.copy() for r in rows]
for j in range(8):
    k=next(i for i in range(j,8) if a[i][j])
    a[k],a[j]=a[j],a[k]
    a[j]=[t/a[j][j] for t in a[j]]
    for i in range(8):
        if i!=j:a[i]=[u-a[i][j]*v for u,v in zip(a[i],a[j])]
w=[r[-1] for r in a]
assert min(w)>0 and sum(w)==1
assert min(w)==F(14648386275,5705914020200359912)
for row in rows:assert sum(t*b for t,b in zip(row,w))==row[-1]
bound=sum(t for t,(x,y) in zip(w,nodes) if x!=y)
assert bound==F(1752277178103099275,6419153272725404901)<F(273,1000)
print("two-sided upper limit for this moment method",bound)

# Remainder of the equal-fourth-power argument, using arbitrary unknown
# restricted mass and first moment. The expression is affine in these two.
for mass,a in [(0,0),(1,0),(0,1)]:
    minus=[mass,a,3*F(a,2),F(1,2)+a]
    plus=[F(3,5)-mass,F(2,5)-a,F(3,5)-3*F(a,2),F(9,10)-a]
    S=9*F(23,5)
    for seq,k in [(minus,[15,-20,3]),(plus,[1,-6,3])]:
        S+=sum(c*d*seq[i+j] for i,c in enumerate(k) for j,d in enumerate(k) if i+j<4)
    assert S==224*mass-30
print("equal fourth powers, extra lower bound",F(30,224))
print("All exact checks passed.")
