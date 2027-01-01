"""Independent exact tests for projective Euler factors and Tate shifts.

Run with Python 3 from any directory. The old checkers provide integral
bases, arithmetic and a separate method of computing residue degrees.
The new counts use Frobenius ideals, without assuming the splitting type.
"""
from functools import reduce
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from splitting122.check_splitting import (
    Integers, PARAMETERS, Sextic, check, euler, eye, factor, frobenius, kernel, matmul, polymul,
)

BOUND = 43
DIMENSIONS = (0, 1, 2, 4)
ORDER = 32  # exceeds degree 6*(4+1) of the largest local denominator


def quadratic(c):
    # Basis 1,w with w^2=w-c.
    def mul(x, y):
        a, b = x
        d, e = y
        return a*d-c*b*e, a*e+b*d+b*e
    return mul


def map_counts(n, mul, p):
    """Compute dim over F_p of A / (x^(p^k)-x : x in A) for A = O/pO.

    In a local component of the algebra, x^(p^k)-x generates the radical
    as x ranges over nilpotents. The quotient retains just the residue
    fields that embed in F_(p^k). Its dimension counts the ring maps.
    """
    basis = eye(n)
    frob = frobenius(n, mul, p)
    curr = basis
    cache = {}
    counts = [0]
    for _ in range(ORDER):
        curr = tuple(tuple(a % p for a in row) for row in matmul(curr, frob))
        if curr not in cache:
            generators = [tuple(x-y for x, y in zip(v, b))
                          for v, b in zip(zip(*curr), basis)]
            rows = [mul(x, b) for x in generators for b in basis]
            cache[curr] = len(kernel(rows, p))
        counts.append(cache[curr])
    return counts


def lines(q, r):
    # Divide nonzero vectors into free orbits under the multiplicative group.
    result, rem = divmod(q**(r+1)-1, q-1)
    check(not rem, "projective orbit size", q, r)
    return result


def direct_lines(p, r):
    # Normalize a nonzero vector by setting its first nonzero entry to 1.
    seen = set()
    for v in product(range(p), repeat=r+1):
        a = next((x for x in v if x), 0)
        if a:
            b = pow(a, -1, p)
            seen.add(tuple(x*b % p for x in v))
    return len(seen)


def recover(c, n, p, r):
    """Read only degrees 1 through n of the projective point counts."""
    ds = []
    for k in range(1, n+1):
        mass, rem = divmod(c[k], sum(p**(k*j) for j in range(r+1)))
        check(not rem, "projective division", p, r, k)
        mult, rem = divmod(mass - sum(d for d in ds if k % d == 0), k)
        check(not rem and mult >= 0, "residue multiplicity", p, r, k)
        ds.extend([k]*mult)
    return sorted(ds)


def exp_series(c):
    """Z = exp(sum_{k>0} c[k] T^k / k), computed via Z' = (log Z)' Z."""
    z = [1]
    for j in range(1, len(c)):
        a, rem = divmod(sum(c[k]*z[j-k] for k in range(1, j+1)), j)
        check(not rem, "nonintegral exponential coefficient", j)
        z.append(a)
    return z


def multiply(*polys):
    return reduce(polymul, polys, [1])


def twist(poly, p, j):
    return [c*p**(i*j) for i, c in enumerate(poly)]


def run_case(name, n, mul, degrees, artin, p, m):
    counts = map_counts(n, mul, p)
    for k in range(1, ORDER+1):
        check(counts[k] == sum(d for d in degrees if k % d == 0),
              "ring maps", name, m, p, k)
    factors = {}
    for r in DIMENSIONS:
        points = [0] + [counts[k]*lines(p**k, r) for k in range(1, ORDER+1)]
        for k in range(1, ORDER+1):
            rhs_count = sum(d*p**(k*j) for d in degrees if k % d == 0 for j in range(r+1))
            check(points[k] == rhs_count, "weighted count", name, m, p, r, k)
        check(recover(points, n, p, r) == sorted(degrees), "recovery", name, m, p, r)
        lhs = multiply(*([1]+[0]*(d-1)+[-p**(d*j)]
                         for d in degrees for j in range(r+1)))
        rhs = multiply(*(twist(artin, p, j) for j in range(r+1)))
        check(lhs == rhs, "automorphic polynomial", name, m, p, r)
        check(twist(twist(artin, p, r), p, 2) == twist(artin, p, r+2),
              "Tate composition", name, m, p, r)
        coeffs = multiply(exp_series(points), lhs)
        check(not any(coeffs[1:ORDER+1]), "formal zeta", name, m, p, r)
        factors[r] = lhs
    return factors


def main():
    for p in (2, 3, 5, 7):
        for r in DIMENSIONS:
            check(direct_lines(p, r) == lines(p, r), "line enumeration", p, r)
    print("Direct enumeration of points of projective spaces: 16 cases passed")
    primes = {p for p in range(2, BOUND+1) if list(factor(p)) == [(p, 1)]}
    total = ram = index = both = 0
    for m in PARAMETERS:
        ring = Integers(m)
        sextic = Sextic(ring)
        quad_mul = quadratic(sextic.c)
        targets = primes | ring.bad_poly
        for p in sorted(targets):
            tr, det = euler(ring, p)
            line = [1, -1]
            alt = [1, -det]
            plane = [1, -tr, det]
            ef = {0: (1,), -1: (2,), 1: (1, 1)}[det]
            degree_l = sextic.degrees(p)
            mul_l = sextic.ramified_basis(p) if ring.n % p == 0 else sextic.mul
            e = run_case("E", 2, quad_mul, ef, multiply(line, alt), p, m)
            f = run_case("F", 3, ring.mul, ring.degrees(p), multiply(line, plane), p, m)
            l = run_case("L", 6, mul_l, degree_l, multiply(line, alt, plane, plane), p, m)
            for r in DIMENSIONS:
                q = multiply(*(twist(line, p, j) for j in range(r+1)))
                check(multiply(l[r], q, q) == multiply(e[r], f[r], f[r]),
                      "projective Brauer identity", m, p, r)
            total += 1
            ram += ring.n % p == 0
            index += ring.index % p == 0
            if ring.n % p == ring.index % p == 0:
                both += 1
                print(f"Simultaneous ramification and index divisor: m={m}, p={p}")
        print(f"m={m:5d} D={-ring.n:8d} index={ring.index:3d} primes={len(targets)} passed")
    checks = total*3*len(DIMENSIONS)
    print(f"{total} pairs (m,p), p <= {BOUND} or dividing the polynomial discriminant")
    print(f"Ramified={ram}, index={index}, both={both}")
    print(f"Fields E,F,L, projective dimensions {DIMENSIONS}, extension degrees 1..{ORDER}")
    print(f"{checks} recoveries, Euler products and Tate compositions each")
    print(f"{checks*ORDER} projective point counts and formal zeta coefficient checks each")
    print(f"{checks//3} projective Brauer identities")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
