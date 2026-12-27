#!/usr/bin/env python3
"""Tower at 23. Three finite verification tasks, with no external packages.

Use a trace matrix for the quintic discriminant, then an independent
resultant via monic polynomial reduction. The finite coefficient comparison
checks the classical modular identity, not its proof for all primes.
"""
from itertools import product
from math import isqrt


def det(a):
    """Fraction-free elimination, with row swaps."""
    a = [list(r) for r in a]
    n = len(a)
    sign, prev = 1, 1
    for i in range(n - 1):
        pivot = next((k for k in range(i,n) if a[k][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for k in range(i + 1,n):
            for j in range(i + 1,n):
                num = a[i][i]*a[k][j] - a[k][i]*a[i][j]
                a[k][j], rem = divmod(num, prev)
                assert rem == 0
        prev = a[i][i]
    return sign*a[-1][-1]


def disc(f):
    sums = [5]
    for k in range(1,9):
        x = sum(f[i]*sums[k-i] for i in range(1,min(6,k)))
        sums.append(-x - (k*f[k] if k <= 5 else 0))
    d = det([sums[i:i+5] for i in range(5)])
    # In the quotient by f, form the multiplication matrix for f'.
    co = list(reversed(f))
    x = [i*co[i] for i in range(1,6)]
    rows = []
    for _ in range(5):
        rows.append(x)
        x = [a-b*x[-1] for a,b in zip([0]+x,co[:5])]
    assert det(rows) == d
    return d


def hunter():
    # Hermite bound: (2116/5)^(1/4) is less than 4.8.
    assert 2116*5**3 < 24**4
    a = 2
    count, hit = 0, []
    for b,c,d,e in product(range(-5,6), range(-12,13), range(-7,8), [-1,1]):
        if abs(a*a-2*b) >= 6 or abs(-a**3+3*a*b-3*c) >= 15:
            continue
        count += 1
        f = [1,a,b,c,d,e]
        value = disc(f)
        if value > 0 and value % 529 == 0:
            hit.append((f,value))
            assert isqrt(value)**2 != value
    assert count == 1500 and len(hit) == 1
    print("Hunter candidates",count,"positive discriminant multiples of 529",hit)


def cubic():
    def mul(x,y):
        a,b,c = x
        u,v,w = y
        return (a*u+b*w+c*v, a*v+b*u+b*w+c*v+c*w, a*w+b*v+c*u+c*w)

    def mod4(x):
        return tuple(j % 4 for j in x)

    squares = {mod4(mul(x,x)) for x in product(range(2),repeat=3)}
    t, w = (0,1,0), (-23,0,69)
    assert mul(t,w) == (69,46,0)
    for x in (t,w,mul(t,w)):
        assert mod4(x) not in squares
        assert det([x,mul(x,t),mul(x,(0,0,1))]) == (1 if x==t else 23**4)
    print("Cubic squares mod 4",sorted(squares))
    print("Excluded classes",list(map(mod4,[t,w,mul(t,w)])))


def coefficients(bound=2000):
    # q times Euler products for q and q^23. Descending update is exact.
    a = [0]*(bound+1)
    a[1] = 1
    for step in (1,23):
        for j in range(step,bound+1,step):
            for m in range(bound,j-1,-1):
                a[m] -= a[m-j]
    primes = [p for p in range(2,bound+1) if p != 23
              and all(p%d != 0 for d in range(2,isqrt(p)+1))]
    for p in primes:
        assert a[p] == sum((x*x*x-x-1)%p == 0 for x in range(p))-1
    print("Classical eta product and cubic roots agree at",len(primes),"good primes through",bound)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required.")
    hunter()
    cubic()
    coefficients()
