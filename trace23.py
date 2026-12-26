#!/usr/bin/env python3
"""Compare the arithmetic mod-4 recipe with a q-expansion at all good p <= N."""
from collections import Counter
from math import isqrt
import sys


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def primes(n):
    sieve = bytearray([1])*(n+1)
    for i in range(2, n+1):
        if sieve[i]:
            yield i
            for j in range(i*i, n+1, i):
                sieve[j] = 0


def series(n):
    # Euler's pentagonal number theorem for eta(z)eta(23z) = q times a product.
    terms = [(k*(3*k-1)//2, (-1 if k % 2 else 1))
             for k in range(-isqrt(n), isqrt(n)+1)]
    b = [0]*(n+1)
    for i, u in terms:
        for j, v in terms:
            if 1+i+23*j <= n:
                b[1+i+23*j] += u*v
    th = [0]*(n+1)
    m = isqrt(2*n)
    for x in range(-m,m+1):
        for y in range(-m,m+1):
            t = 2*x*x+x*y+3*y*y
            if t <= n:
                th[t] += 1
    nz = [(j, bj) for j, bj in enumerate(b) if bj]

    def coeff(i):
        u, v = 0, 0
        for j, bj in nz:
            if j > i:
                break
            u += bj*th[i-j]
            v += bj*b[i-j]
        return u, v
    return coeff


def arithmetic(p):
    # F_p[X]/(X^3-X-1), in the basis 1, X, X^2.
    def mul(a,b):
        x,y,z = a
        u,v,w = b
        c = y*w+z*v
        return ((x*u+c)%p, (x*v+y*u+c+z*w)%p, (x*w+y*v+z*u+z*w)%p)

    def bit(t):
        k = pow(t, (p-1)//2, p)
        check(k in (1,p-1), (p,t))
        return int(k!=1)

    m = p
    h, base = (1,0,0), (0,1,0)
    while m:
        if m % 2:
            h = mul(h,base)
        m //= 2
        base = mul(base,base)
    if h == (0,1,0):
        return "identity", ((p+1)%4, 0)
    if bit(-23):
        r = next(i for i in range(p) if (i**3-i-1)%p == 0)
        return "swap", (2*bit(23*(3*r*r-1)), 2*bit(r))
    # With x=X, y=X^p, z=-x-y, delta=(x-y)(x-z)(y-z).
    d,a,b = mul((-1,0,3),(2*h[0],1+2*h[1],2*h[2]))
    check(a==b==0 and (d*d+23)%p==0, ("orientation",p,d))
    return "cycle", ((-p+2*bit(d))%4,(p-1)%4)


def compare(n):
    coeff = series(n)
    counts = Counter()
    for p in primes(n):
        if p in (2,23):
            continue
        tag, pred = arithmetic(p)
        actual = tuple(t%4 for t in coeff(p))
        check(pred == actual, (p,tag,pred,actual))
        counts[tag] += 1
    print("All", sum(counts.values()), "good primes through",n,"agree mod 4.",dict(counts))


if __name__ == "__main__":
    compare(int(sys.argv[1]) if len(sys.argv)>1 else 20000)
