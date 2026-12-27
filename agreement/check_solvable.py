"""Finite projective counts and examples. Python >= 3.9, no dependencies."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd
if not __debug__: raise RuntimeError("Run without -O")

def mul(g,h):
    return tuple(g[i] for i in h)

def parity(g):
    return sum(a>b for i,a in enumerate(g) for b in g[i+1:])%2

def order(g):
    u=tuple(range(len(g)))
    h=g
    for i in range(1,13):
        if h==u:
            return i
        h=mul(h,g)
    raise AssertionError

def pair_map(g):
    """S4 -> S3 by permutations of the three partitions into two pairs."""
    return tuple((g[i]^g[0])-1 for i in range(1,4))

def cyclic(g):
    h=pair_map(g)
    assert parity(h)==0
    return h[0]

def sq(g):
    return {1:4,2:0,3:1,4:2}[order(g)]

S=list(permutations(range(4)))
A=[g for g in S if parity(g)==0]
for g,h in product(S,repeat=2):
    assert pair_map(mul(g,h))==mul(pair_map(g),pair_map(h))
    if not parity(g) and not parity(h):
        assert cyclic(mul(g,h))==(cyclic(g)+cyclic(h))%3

# j is the order of the common quotient.
rows=[
    (A,A,1,Q(1,16),Q(65,144)),
    (A,A,3,Q(3,16),Q(11,16)),
    (A,S,1,Q(3,32),Q(65,288)),
    (S,S,1,Q(9,64),Q(101,576)),
    (S,S,2,Q(5,32),Q(101,288)),
    (S,S,6,Q(7,32),Q(15,32)),
]
near=set()
for G,J,j,z,w in rows:
    pi={1:lambda g:0,2:parity,3:cyclic,6:pair_map}[j]
    H=[(g,h) for g,h in product(G,J) if pi(g)==pi(h)]
    assert len(H)*j==len(G)*len(J)
    Z=[(g,h) for g,h in H if sq(g)==sq(h)==0]
    W=[(g,h) for g,h in H if sq(g)==sq(h)!=0]
    assert (Q(len(Z),len(H)),Q(len(W),len(H)))==(z,w)
    left=Q(sum(sq(g)>sq(h) for g,h in H),len(H))
    right=1-z-w-left
    print("directions",left,right)
    if j==3:assert left==right==Q(1,16)
    else:assert min(left,right)>=Q(5,32)
    # All linear characters of H are products from the two projections.
    def chars(G):
        if len(G)==12:
            return 3,lambda g:2*cyclic(g)
        return 2,lambda g:3*parity(g)
    d,p=chars(G)
    e,r=chars(J)
    values={Q(sum((a*p(g)+b*r(h))%6==0 for g,h in W),len(H))
            for a,b in product(range(d),range(e))}
    assert max(values)==w
    print(f'({len(G)},{len(J)};{j})  Z={z}  W_ker='
          +','.join(map(str,sorted(values)))+f'  min d={1-z-w/2}')
    assert 1-z-w/4>Q(39,64) # n >= 2
    near |= {1-z-v/2 for v in values if 1-z-v/2<=Q(39,64)}
assert sorted(near)==[Q(15,32),Q(35,64),Q(39,64)]

# The A5 graph of an outer automorphism. Count conjugacy data from permutations.
def cycle5(g):return order(g)==5
S5=list(permutations(range(5)))
A5=[g for g in S5 if not parity(g)]
assert [sum(order(g)==i for g in A5) for i in [1,2,3,5]]==[1,15,20,24]
for g in A5:
    if cycle5(g):
        assert all(parity(h)==0 for h in S5 if mul(h,g)==mul(g,h))
        assert any(not parity(h) and mul(g,mul(h,g))==h for h in A5)
for n in (1,2,3):
    d=Q(2,5)+Q(7,20)*(1-Q(1,n))
    print("A5 twist order",n,"difference",d)
    if d<=Q(39,64): near.add(d)
assert sorted(near)==[Q(2,5),Q(15,32),Q(35,64),Q(23,40),Q(39,64)]

# Factor monic quartics modulo small odd primes by counting degree 1 and 2 factors.
def factor(a,b,p):
    assert gcd(6*(4*a**3+27*b*b),p)==1
    C,D,E=2*a,4*b,-a*a*pow(3,-1,p)
    n=sum((i**4+C*i*i+D*i+E)%p==0 for i in range(p))
    squares={i*i%p for i in range(p)}
    # X^2+rX+s divides iff reducing X^2=-rX-s gives zero.
    t=sum((r*r-4*s)%p not in squares and
          (-r**3+2*r*s-C*r+D)%p==0 and
          (-s*r*r+s*s-C*s+E)%p==0
          for r,s in product(range(p),repeat=2))
    rest=4-n-2*t
    assert rest in (0,3,4)
    return (1,)*n+(2,)*t+((rest,) if rest else ())

curves=[(-1,-1)]
assert [4*a**3+27*b*b for a,b in curves]==[23]
for p,D in [(5,[(4,)]),(7,[(1,3)])]:
    degrees=[factor(a,b,p) for a,b in curves]
    assert degrees==D
    print(f'p={p}: {degrees}')
# The cubic seeds in section 7. Both reductions are cubics without a root.
for a,b,c,target in [(1,-2,-1,49),(0,-39,13,81*17*13**2)]:
    disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert disc==target
    assert all((u**3+a*u**2+b*u+c)%2 for u in (0,1))
    print('cubic seed discriminant',disc,'irreducible modulo 2')
# 3 generates mod 17. Sending 3 to i gives a quartic character.
assert len({pow(3,j,17) for j in range(16)})==16
assert all(pow(pow(3,j,17),8,17)==(-1)**j % 17 for j in range(16))
print('All projective and local checks passed.')
