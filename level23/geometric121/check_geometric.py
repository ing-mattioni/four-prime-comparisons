"""Finite, exact cross-check of the cubic fields, with no Lean or CAS dependencies.

Compute the Frobenius on the full integer ring modulo p. Enumerate all
index n sublattices by Hermite normal form and retain the actual ideals.
Compare with the corrected arithmetic formula from the polynomial order.
"""
from collections import Counter
from itertools import permutations
from math import prod

PARAMETERS = (*range(1, 32, 2), 115, 127, 193, 461, 483, 7629, 13921)
BOUND = 64
PRIME_BOUND = 509
ONE, X, Y = (1, 0, 0), (0, 1, 0), (0, 0, 1)


def check(test, *args):
    if not test:
        raise ArithmeticError(args)


def factor(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(r, c)) for c in zip(*b)) for r in a)


def projectors():
    """Matrices use denominator 3. Check all six permutations on the two summands."""
    eye = (ONE, X, Y)
    line = ((1, 1, 1),)*3
    plane = tuple(tuple(3*x-1 for x in r) for r in eye)
    zero = ((0, 0, 0),)*3
    check(matmul(line, plane) == matmul(plane, line) == zero, "orthogonality")
    for a, rank in ((line, 1), (plane, 2)):
        check(sum(a[i][i] for i in range(3)) == 3*rank, "rank", rank)
        check(matmul(a, a) == tuple(tuple(3*x for x in r) for r in a), "idempotent", rank)
    for s in permutations(eye):
        fixed = sum(s[i][i] for i in range(3))
        for a, tr in ((line, 1), (plane, fixed-1)):
            b = matmul(a, s)
            check(b == matmul(s, a), "equivariance", s)
            check(sum(b[i][i] for i in range(3)) == 3*tr, "trace", s)


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


class Integers:
    """The basis is 1, x, y = (x²+t*x+t²-1)/a. A squarefree trace
    discriminant certifies maximality after checking ring closure."""

    def __init__(self, m):
        self.m = m
        fac = dict(factor(27*m*m-4))
        self.bad_poly = set(fac)
        self.n = prod(p for p, e in fac.items() if e % 2)
        a = self.index = prod(p**(e//2) for p, e in fac.items())
        t = -3*m * pow(2, -1, a) % a
        delta = m - t**3 + t
        check(delta % (a*a) == 0 and (3*t*t-1) % a == 0, "closure", m)
        q = delta // (a*a)
        r = (3*t*t-1) // a
        self.xx = (1-t*t, -t, a)
        self.xy = (a*q, 0, t)
        self.yy = (2*t*q, q, r)
        trace = tuple(sum(self.mul(v, u)[i] for i, u in enumerate((ONE, X, Y)))
                      for v in (ONE, X, Y))
        pairing = [[sum(a*b for a, b in zip(self.mul(u, v), trace))
                    for v in (ONE, X, Y)] for u in (ONE, X, Y)]
        check(det3(pairing) == -self.n, "trace discriminant", m)
        check(self.mul(X, self.xx) == (m, 1, 0), "defining equation", m)

    def mul(self, u, v):
        a, b, c = u
        d, e, f = v
        terms = (a*d, a*e+b*d, a*f+c*d)
        return tuple(k + b*e*r + (b*f+c*e)*s + c*f*t
                     for k, r, s, t in zip(terms, self.xx, self.xy, self.yy))

    def degrees(self, p):
        """dim ker(F^k-1) = sum gcd(f_i,k) for k=1,2,3. There are no
        nonzero fixed nilpotents. F acts by p-th powers in O/pO."""
        def power(v):
            u = ONE
            for b in bin(p)[2:]:
                u = self.mul(u, u)
                if b == '1':
                    u = self.mul(u, v)
                u = tuple(x % p for x in u)
            return u
        # The first column of every F^k-I is zero. Compute the rank by minors.
        frob = tuple(zip(ONE, power(X), power(Y)))
        def kernel_dim(f):
            v, w = [tuple((f[i][j] - int(i == j)) % p for i in range(3)) for j in (1, 2)]
            if any((v[i]*w[i-1] - v[i-1]*w[i]) % p for i in range(3)):
                return 1
            return 2 if any(v+w) else 3
        f2 = matmul(frob, frob)
        d1, d2, d3 = map(kernel_dim, (frob, f2, matmul(f2, frob)))
        b = d2-d1
        c = (d3-d1)//2
        a = d1-b-c
        check(min(a, b, c) >= 0 and d3 == d1+2*c, "Frobenius dimensions", self.m, p)
        return (1,)*a + (2,)*b + (3,)*c

    def ideal_count(self, norm):
        """Exhaust all triangular column bases [(a,0,0),(b,c,0),(d,e,f)].
        Test stability under both generators x and y, even at index primes."""
        u, t, j = self.xx
        z, _, s = self.xy
        w, q, r = self.yy
        count = tested = 0
        for a in range(1, norm+1):
            if norm % a:
                continue
            for c in range(1, norm//a+1):
                if norm % (a*c):
                    continue
                f = norm // (a*c)
                tested += a*a*c
                for b in range(a):
                    for e in range(c):
                        # Products by x and y of the first two columns can be reused.
                        products = ((u*c, b+t*c, j*c), (z*c, 0, b+s*c),
                                    (0, a, 0), (0, 0, a))
                        for d in range(a):
                            for i, k, l in (*products, (u*e+z*f, d+t*e, j*e+s*f),
                                           (z*e+w*f, q*f, d+s*e+r*f)):
                                if l % f:
                                    break
                                h = l//f
                                k -= h*e
                                if k % c or (i-d*h-b*(k//c)) % a:
                                    break
                            else:
                                count += 1
        return count, tested


def euler(order, p):
    """Trace and determinant from the corrected root recipe alone."""
    if order.n % p == 0:
        return 1, 0
    det = 1 if p == 2 or pow(-order.n, (p-1)//2, p) == 1 else -1
    if order.index % p == 0:
        return 1+det, det
    return sum((x*x*x - x - order.m) % p == 0 for x in range(p))-1, det


def compare(order, p, degrees):
    trace, det = euler(order, p)
    coeff = [1, 0, 0, 0]
    for f in degrees:
        for i in range(3, f-1, -1):
            coeff[i] -= coeff[i-f]
    check(1 <= sum(degrees) <= 3, "residue degrees", order.m, p)
    check(coeff == [1, -1-trace, trace+det, -det], "Euler", order.m, p, degrees)
    return trace, det


def main():
    projectors()
    print("Both rational projectors, ranks, orthogonality and traces under all 6 permutations: OK")
    primes = {n for n in range(2, PRIME_BOUND+1) if list(factor(n)) == [(n, 1)]}
    total = lattices = ideals = index_cases = 0
    types = Counter()
    for m in PARAMETERS:
        ring = Integers(m)
        factors = {}
        index_data = []
        for p in sorted(primes | ring.bad_poly):
            degs = ring.degrees(p)
            types[degs] += 1
            factors[p] = compare(ring, p, degs)
            if ring.index % p == 0:
                index_cases += 1
                index_data.append(f"{p} -> {degs}")
        def fourier(n):
            value = 1
            for p, e in factor(n):
                tr, det = factors[p]
                x, y = 0, 1
                for _ in range(e):
                    x, y = y, tr*y - det*x
                value *= y
            return value
        norms = set(range(1, BOUND+1)) | {p*p for p, _ in factor(ring.index)} | {ring.index}
        found = 0
        for n in sorted(norms):
            actual, tested = ring.ideal_count(n)
            expected = sum(fourier(d) for d in range(1, n+1) if n % d == 0)
            check(actual == expected, "ideals", m, n, actual, expected)
            found += actual
            lattices += tested
            total += 1
        ideals += found
        print(f"m={m:5d} D={-ring.n:8d} index={ring.index:3d} ideals={found:3d}"
              + ("  index primes and residue degrees: " + ", ".join(index_data) if index_data else ""))
    print(f"{len(PARAMETERS)} cubic fields, {sum(types.values())} local factors (p <= {PRIME_BOUND}"
          f" and all polynomial discriminant divisors), {index_cases} index cases")
    print("Residue degrees:", ", ".join(f"{d}: {types[d]}" for d in sorted(types)))
    print(f"{lattices} HNF lattices, {ideals} ideals, {total} norm counts (1 <= n <= {BOUND}, index and squares of its prime divisors)")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
