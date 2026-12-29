"""Finite cross-check for the level-23 paper. Python 3.9+, standard library.

The eta product is computed by Euler's pentagonal number theorem.
The cubic side uses the polynomial gcd with T^p - T. No theta counts,
binary quadratic forms or reciprocity criteria enter the comparison.
"""
from collections import Counter
from math import isqrt
from sys import argv


def primes(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for k in range(2, isqrt(n) + 1):
        if sieve[k]:
            sieve[k*k::k] = bytes((n - k*k)//k + 1)
    return (p for p, flag in enumerate(sieve) if flag)


def pentagonal(n):
    yield 0, 1
    k = 1
    while k*(3*k - 1)//2 <= n:
        for i in [k*(3*k - 1)//2, k*(3*k + 1)//2]:
            if i <= n:
                yield i, (-1)**k
        k += 1


def eta(n):
    a = [0] * (n + 1)
    first = list(pentagonal(n - 1))
    for j, t in pentagonal((n - 1)//23):
        for i, s in first:
            r = 1 + i + 23*j
            if r > n:
                break
            a[r] += s*t
    return a


def mul(x, y, p):
    # Coefficients in ascending order. T^3 = T + 1, T^4 = T^2 + T.
    a,b,c = x
    d,e,f = y
    u, v = b*f + c*e, c*f
    return ((a*d+u) % p, (a*e+b*d+u+v) % p, (a*f+b*e+c*d+v) % p)


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def count(p):
    t = (0,1,0)
    z = (1,0,0)
    for bit in bin(p)[2:]:
        z = mul(z, z, p)
        if bit == '1':
            z = mul(z, t, p)
    f = [p-1,p-1,0,1]
    g = trim([z[0],(z[1]-1) % p,z[2]])
    while g:
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            i = len(f)-len(g)
            k = f[-1]*inv % p
            for j,u in enumerate(g):
                f[i+j] = (f[i+j]-k*u) % p
            trim(f)
        f, g = g, f
    return len(f)-1


def main(n):
    if n < 2:
        raise ValueError('bound must be at least two')
    a = eta(n)
    tally = Counter()
    squares = {i*i % 23 for i in range(1,23)}
    # Triples are padded through degree two, including the linear case.
    den = {0:(1,1,1), 1:(1,0,-1), 2:(1,-1,0), 3:(1,-2,1)}
    for p in primes(n):
        r = count(p)
        if p <= 1000:
            direct = sum((x*x*x - x - 1) % p == 0 for x in range(p))
            if direct != r:
                raise ArithmeticError((p,'direct roots',direct,r))
        chi = 0 if p == 23 else (1 if p % 23 in squares else -1)
        if (r == 2) != (p == 23) or (1,-a[p],chi) != den[r]:
            raise ArithmeticError((p,r,a[p],chi))
        tally[r] += 1
        if p in (2,3,5,13,23,59,101):
            roots = [x for x in range(p) if (x*x*x-x-1) % p == 0]
            print(f'p={p:3}  roots={str(roots):15} a_p={a[p]:2}  chi={chi:2}')
    print(f'Primes through {n}: {sum(tally.values())}')
    for r in range(4):
        print(f'{r} distinct roots: {tally[r]}')
    print('All prime coefficients and denominator polynomials agree.')


if __name__ == '__main__':
    main(int(argv[1]) if len(argv) > 1 else 10**6)
