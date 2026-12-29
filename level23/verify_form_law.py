"""Finite check of FormLaw, using the norm-one group in F_p[s]/(s²+3).

For p > 3, p ≠ 23, enumerate every representation by the two forms.
This script tests the proposed law directly, without counting cubic roots.
"""
from math import isqrt
import sys


def mul(z, w, p):
    a, b = z
    c, d = w
    return ((a*c-3*b*d) % p, (a*d+b*c) % p)


def power(z, n, p):
    v = (1, 0)
    while n:
        if n & 1:
            v = mul(v, z, p)
        z = mul(z, z, p)
        n //= 2
    return v


def cube_test(X, Y, p):
    """Divide the target by the cube (2Y)^3 and test the resulting unit."""
    assert Y % p and (X*X+23*Y*Y) % p == 0
    inv = pow(2*Y, -1, p)
    w = (-X*inv % p, 3*Y*inv % p)
    assert (w[0]**2+3*w[1]**2) % p == 1
    order = p-1 if p % 3 == 1 else p+1
    t = power(w, order//3, p)
    assert power(t, 3, p) == (1, 0)
    return t == (1, 0)


def verify(bound, check=cube_test):
    assert bound >= 5
    prime = bytearray([1])*(bound+1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            prime[p*p::p] = bytes((bound-p*p)//p+1)
    counts = [[0, 0] for _ in range(bound+1)]
    # For a x² + xy + c y² = p, multiply by 4a and complete the square.
    # This loop includes all signs and checks the inverse change of variables.
    for a,c in ((1,6),(2,3)):
        Ymax = isqrt(4*a*bound//23)
        for Y in range(-Ymax, Ymax+1):
            Xmax = isqrt(4*a*bound-23*Y*Y)
            start = -Xmax+(Y+Xmax) % (2*a)
            for X in range(start, Xmax+1, 2*a):
                x = (X-Y)//(2*a)
                p = a*x*x+x*Y+c*Y*Y
                if p<=3 or p==23 or not prime[p]:
                    continue
                assert X*X+23*Y*Y == 4*a*p
                assert check(X, Y, p) == (a==1), (a,p,x,Y)
                counts[p][a-1] += 1
    totals = [0,0,0]
    for p in range(5,bound+1):
        if p==23 or not prime[p]:
            continue
        if pow(-23,(p-1)//2,p)==1:
            assert counts[p] in ([4,0],[0,2])
            totals[0 if counts[p][0] else 1] += 1
        else:
            assert counts[p] == [0,0]
            totals[2] += 1
    print("Bound inclusive:",bound)
    print("Primes above 3 other than 23:",sum(totals))
    print("Principal, secondary, inert:", *totals)
    print("Representations checked:",4*totals[0]+2*totals[1])


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 1_000_000)
