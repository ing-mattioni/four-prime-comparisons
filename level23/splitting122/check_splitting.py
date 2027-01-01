"""Exact finite checks for the splitting fields and the regular S3 action.

Start from the cubic integral bases and root recipe of v1.21. Form the
rank-six tensor order with the quadratic field. At every ramified prime,
enlarge the order and certify its local maximality before computing
residue degrees. Only Python's standard library and v1.21 are used.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from geometric121.check_geometric import Integers, PARAMETERS, PRIME_BOUND, check, euler, factor, matmul

NORM_BOUND = 256


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def inverse(a):
    n = len(a)
    rows = [list(map(Fraction, r+v)) for r, v in zip(a, eye(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for k, r in enumerate(rows):
            if k != j and r[j]:
                rows[k] = [x-r[j]*y for x, y in zip(r, rows[j])]
    return tuple(tuple(r[n:]) for r in rows)


def mixed_projectors():
    """Right column evaluation at g(i) gives two copies of the plane.
    Conjugate oblique rank-one idempotents on the multiplicity space
    back to the original six point coordinates. All operations exact."""
    group = tuple(permutations(range(3)))
    def sign(g):
        return (-1)**sum(x > y for i, x in enumerate(g) for y in g[i+1:])
    basis = tuple((1, sign(g)) + tuple(int(g[i] == j)-int(g[i] == 2)
                                     for i in (0, 1) for j in (0, 1)) for g in group)
    inv = inverse(basis)
    check(matmul(basis, inv) == eye(6), "regular basis")
    actions = []
    for g in group:
        act = tuple(eye(6)[group.index(tuple(g.index(h[i]) for i in range(3)))] for h in group)
        block = matmul(inv, matmul(act, basis))
        plane = tuple(tuple(int(g[j] == i)-int(g[2] == i) for j in (0, 1)) for i in (0, 1))
        expected = ((1, 0, 0, 0, 0, 0), (0, sign(g), 0, 0, 0, 0)) + tuple(
            (0, 0)+(r if k == 0 else (0, 0))+(r if k == 1 else (0, 0))
            for k in (0, 1) for r in plane)
        check(block == expected, "regular decomposition", g)
        actions.append(act)
    total = 0
    slopes = set()
    for a in range(0, 5):
        for b in range(-4, 5):
            if gcd(a, b) != 1 or (not a and b < 0):
                continue
            slopes.add((a, b))
            d = a*a + b*b
            for t in (-1, 0, 1):
                q = ((a*(a+t*b), a*(b-t*a)), (b*(a+t*b), b*(b-t*a)))
                qq = tuple(tuple(0 if i < 2 or j < 2 or (i+j) % 2 else q[i//2-1][j//2-1]
                                 for j in range(6)) for i in range(6))
                z = matmul(matmul(basis, qq), inv)
                check(matmul(z, z) == tuple(tuple(d*x for x in r) for r in z), "idempotency")
                check(sum(z[i][i] for i in range(6)) == 2*d, "projector rank")
                mixed = tuple(tuple(a*r[j]+b*r[j+2] for j in (2, 3)) for r in basis)
                check(matmul(z, mixed) == tuple(tuple(d*x for x in r) for r in mixed),
                      "projector image")
                for g, act in zip(group, actions):
                    c = matmul(act, z)
                    check(c == matmul(z, act), "equivariance", g, a, b, t)
                    trace = sum(g[i] == i for i in range(3))-1
                    check(sum(c[i][i] for i in range(6)) == d*trace, "mixed trace")
                total += 1
    print(f"S3: all 6 actions, {total} rank-two projectors, {len(slopes)} rational image lines on the multiplicity space")


def kernel(rows, p):
    """Basis of the kernel of the row matrix over the prime field."""
    a = [list(r) for r in rows]
    n = len(a[0])
    pivots = []
    for j in range(n):
        t = len(pivots)
        k = next((i for i in range(t, len(a)) if a[i][j] % p), None)
        if k is None:
            continue
        a[k], a[t] = a[t], a[k]
        inv = pow(a[t][j], -1, p)
        a[t] = [x*inv % p for x in a[t]]
        for i, r in enumerate(a):
            if i != t and r[j] % p:
                a[i] = [(x-r[j]*y) % p for x, y in zip(r, a[t])]
        pivots.append(j)
    basis = []
    for j in range(n):
        if j not in pivots:
            v = list(eye(n)[j])
            for i, c in enumerate(pivots):
                v[c] = -a[i][j] % p
            basis.append(tuple(v))
    return basis


def frobenius(n, mul, p):
    def power(v):
        u = v
        for bit in bin(p)[3:]:
            u = tuple(x % p for x in mul(u, u))
            if bit == '1':
                u = tuple(x % p for x in mul(u, v))
        return u
    return tuple(zip(*(power(v) for v in eye(n))))


class Sextic:
    """Basis 1,x,y,w,xw,yw with w=(1+sqrt(D))/2 and D<0."""
    def __init__(self, ring):
        self.cubic = ring
        check(ring.n % 4 == 3, "quadratic discriminant", ring.m)
        self.c = (ring.n + 1)//4

    def mul(self, u, v):
        m = self.cubic.mul
        a, b = u[:3], u[3:]
        r, s = v[:3], v[3:]
        t = m(b, s)
        return tuple(x-self.c*y for x, y in zip(m(a, r), t)) + tuple(
            x+y+z for x, y, z in zip(m(a, s), m(b, r), t))

    def ramified_basis(self, p):
        # If r is in the nilradical of the cubic reduction, r^2 is a
        # multiple of p. Thus r*(2w-1)/p has integral square. Normalize
        # one coefficient to 1/p, then replace that basis vector.
        radical = kernel(frobenius(3, self.cubic.mul, p), p)
        check(len(radical) == 1, "cubic radical", p)
        r, = radical
        check(not any(x % p for x in self.cubic.mul(r, r)), "nilpotence", p)
        v = tuple(-x for x in r) + tuple(2*x for x in r)
        j = next(i for i, x in enumerate(v) if x % p)
        u = tuple(x*pow(v[j], -1, p) % p for x in v)
        check(u[j] == 1, "basis correction", p)
        basis = [u if i == j else tuple(p*x for x in e) for i, e in enumerate(eye(6))]
        def coordinates(a, b):
            z = self.mul(a, b)
            z = tuple(p*z[j] if i == j else z[i]-u[i]*z[j] for i in range(6))
            check(not any(x % (p*p) for x in z), "order not closed", p)
            return tuple(x//(p*p) for x in z)
        table = [[coordinates(a, b) for b in basis] for a in basis]
        def enlarged(a, b):
            out = [0]*6
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    if x*y:
                        for k, c in enumerate(table[i][j]):
                            out[k] += x*y*c
            return tuple(out)
        return enlarged

    def degrees(self, p):
        # For p not dividing D the original tensor order has unit
        # discriminant D^5 locally. Otherwise prove p-maximality by
        # checking that the radical multiplier order equals the order.
        ram = self.cubic.n % p == 0
        mul = self.ramified_basis(p) if ram else self.mul
        f = frobenius(6, mul, p)
        radical = kernel(f, p)
        if ram:
            check(len(radical) == 3, "sextic radical", p)
            columns = []
            for u in radical:
                col = []
                for v in radical:
                    uv = mul(u, v)
                    check(not any(x % p for x in uv), "radical square", p)
                    # x/p multiplies I=rad(p) into itself only if x
                    # lies in I and (x*v)/p reduces to the radical
                    # for every radical generator v.
                    col.extend(sum(a*(b//p) for a, b in zip(row, uv)) % p for row in f)
                columns.append(col)
            check(not kernel(zip(*columns), p), "non-maximal order", p)
        else:
            check(not radical, "unexpected nilpotent", p)
        # dim ker(F^k-1) = sum_i gcd(k,f_i). Recover *all* multiplicities
        # by inversion using d | k, without assuming the splitting type.
        z = eye(6)
        dims = {}
        for k in range(1, 7):
            z = tuple(tuple(x % p for x in row) for row in matmul(z, f))
            dims[k] = len(kernel([[x-int(i == j) for j, x in enumerate(r)]
                                  for i, r in enumerate(z)], p))
        counts = {}
        for k in range(1, 7):
            phi = sum(gcd(k, j) == 1 for j in range(1, k+1))
            s = dims[k] - sum(v for d, v in counts.items() if k % d == 0)
            counts[k] = s
            check(s >= 0 and s % phi == 0, "fixed dimensions", p)
        deg = []
        for k in reversed(range(1, 7)):
            phi = sum(gcd(k, j) == 1 for j in range(1, k+1))
            mult = counts[k]//phi - sum(j % k == 0 for j in deg)
            check(mult >= 0, "residue degrees", p)
            deg.extend([k]*mult)
        check(sum(deg) == 6-len(radical), "residue rank", p)
        return tuple(deg)


def polymul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    while c[-1] == 0:
        c.pop()
    return c


def jacobi(n, primes):
    result = 1
    for p in primes:
        t = pow(n, (p-1)//2, p)
        result *= -1 if t == p-1 else t
    return result


def convolve(x, y):
    z = [0]*len(x)
    for i in range(1, len(x)):
        for j in range(1, (len(x)-1)//i+1):
            z[i*j] += x[i]*y[j]
    return z


def coefficients(ring, character, prime_data):
    # Left side from independent residue degrees of the sextic integer
    # ring. Right side from Jacobi values and plane Hecke recurrence.
    n = NORM_BOUND
    actual = [0]+[1]*n
    plane = [0]+[1]*n
    chi = [jacobi(i, character) for i in range(n+1)]
    for p, degs in prime_data.items():
        if p > n:
            continue
        tr, det = euler(ring, p)
        v, w, pe, e = 0, 1, p, 1
        counts = [1]+[0]*n.bit_length()
        for d in degs:
            for k in range(d, len(counts)):
                counts[k] += counts[k-d]
        while pe <= n:
            v, w = w, tr*w-det*v
            for i in range(pe, n+1, pe):
                if i % (pe*p):
                    actual[i] *= counts[e]
                    plane[i] *= w
            pe *= p
            e += 1
    expected = convolve(convolve([0]+[1]*n, chi), convolve(plane, plane))
    for k in range(1, n+1):
        check(actual[k] == expected[k], "coefficient", ring.m, k, actual[k], expected[k])
    return sum(actual)


def main():
    mixed_projectors()
    primes = {n for n in range(2, PRIME_BOUND+1) if list(factor(n)) == [(n, 1)]}
    total = index = ram = both = norms = 0
    types = Counter()
    for m in PARAMETERS:
        ring = Integers(m)
        field = Sextic(ring)
        ramified = [p for p, _ in factor(ring.n)]
        data = {}
        for p in sorted(primes | ring.bad_poly):
            degs = field.degrees(p)
            data[p] = degs
            types[degs] += 1
            lhs = [1]
            for d in degs:
                lhs = polymul(lhs, [1]+[0]*(d-1)+[-1])
            tr, det = euler(ring, p)
            chi = jacobi(p, ramified)
            check(chi == det, "quadratic character", m, p)
            plane = [1, -tr, det]
            rhs = polymul(polymul([1, -1], [1, -chi]), polymul(plane, plane))
            check(lhs == rhs, "local denominator", m, p, lhs, rhs)
            total += 1
            index += ring.index % p == 0
            ram += p in ramified
            both += p in ramified and ring.index % p == 0
        count = coefficients(ring, ramified, data)
        norms += NORM_BOUND
        print(f"m={m:5d} D={-ring.n:8d} index={ring.index:3d} ramified={ramified} ideal count up to {NORM_BOUND}={count}")
    print(f"{len(PARAMETERS)} splitting fields, {total} sextic factors (p <= {PRIME_BOUND} and all polynomial discriminant divisors)")
    print(f"Index cases={index}, ramified cases with maximality certificate={ram}, both={both}")
    print("Sextic residue degrees: " + ", ".join(f"{k}: {v}" for k, v in sorted(types.items())))
    print(f"{norms} Dirichlet coefficient comparisons, 1 <= n <= {NORM_BOUND}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
