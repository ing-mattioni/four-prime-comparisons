"""Independent check of the finite m=6q argument. Python standard library only."""
from collections import Counter
from math import comb, factorial
from multiple6 import discrepancy

if not __debug__:
    raise SystemExit("Enable assertions.")

def direct(q):
    # Compute the diagonal list straight from the graph.
    edges = [(i, i+1) for i in range(7)] + [(5, 8)]
    rows = [[1]+[0]*8,[0,1]+[0]*7]
    for _ in range(2,6*q+1):
        a,b = rows[-2:]
        c = [-v for v in a]
        for i,j in edges:
            c[i] += b[j]
            c[j] += b[i]
        rows.append(c)
    v=rows[-1]
    assert min(v)>=0 and v[1]==v[3]==v[5]==v[7]==0
    # Exponents are in units of two. Vertex six is D tensor D.
    weights = [0]*v[0]+[-1,0,1]*(v[2]+v[8])+[-2,-1,0,1,2]*v[4]+[-1,0,0,1]*v[6]
    assert len(weights)==6*q+1
    true = list(range(-3*q,3*q+1))
    # Count pair sums for the second elementary function.
    a=Counter(i+j for n,i in enumerate(true) for j in true[:n])
    a.subtract(i+j for n,i in enumerate(weights) for j in weights[:n])
    assert all(a[i]==a[-i] for i in list(a))
    # The character at weight k is P_k - P_(k-1), where P_k=Sym^(2k).
    return [sum((a[k]-a[k+1])*(-1)**(k-r)*comb(k+r,2*r)
                for k in range(r,6*q)) for r in range(6*q)]

def quotient(d):
    # Divide in ascending order by 4t-5t²+t³.
    h=[]
    for i in range(1,len(d)-2):
        c=d[i]+(5*h[-1] if i>1 else 0)-(h[-2] if i>2 else 0)
        assert c%4==0
        h.append(c//4)
    assert d[0]==0 and d[-1]==h[-1] and d[-2]==h[-2]-5*h[-1]
    return h

def certify(h):
    n=len(h)-1
    # Ordinary Bernstein ordinates on [0,4], all scaled by n!.
    v=[c*4**j*factorial(j)*factorial(n-j) for j,c in enumerate(h)]
    b=[sum(comb(i,j)*v[j] for j in range(i+1)) for i in range(n+1)]
    def walk(b,depth):
        if min(b)>0:
            return 1
        assert depth<9
        # de Casteljau at 1/2, child ordinates scaled by another 2^n.
        l,r=[],[]
        while b:
            l.append(b[0]<<(len(b)-1))
            r.append(b[-1]<<(len(b)-1))
            b=[x+y for x,y in zip(b,b[1:])]
        return walk(l,depth+1)+walk(r[::-1],depth+1)
    # Ordinary coefficients of h(4+z).
    assert all(sum(h[i]*comb(i,j)*4**(i-j) for i in range(j,n+1))>0
               for j in range(n+1))
    return walk(b,0)

leaves=0
for q in range(1,77):
    d=direct(q)
    assert d==discrepancy(q)
    h=quotient(d)
    if q <= (63 if q%2 else 68):
        leaves+=certify(h)
    else:
        numerator={65:176,67:172,70:188,72:178,74:174}.get(q,192)
        assert sum(c*numerator**j*256**(len(d)-1-j) for j,c in enumerate(d))<0
print("Direct graph and pair products agree for q=1..76.")
print("Independent de Casteljau check:",leaves,"leaves.")
