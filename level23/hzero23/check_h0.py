"""Finite independent checks, using Python's standard library. Run with -B."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "unitary23"))
from radial import check, eta_coefficients, primes, roots, SQUARES

LIMIT = 100000


def projectors():
    # Matrices below are 3 times the candidate operator, so P²=P reads B²=3B.
    perms = list(permutations(range(3)))
    found = {}
    for a, b in product(range(-6, 7), repeat=2):
        m = [[a if i == j else b for j in range(3)] for i in range(3)]
        if any(sum(m[i][k]*m[k][j] for k in range(3)) != 3*m[i][j]
               for i, j in product(range(3), repeat=2)):
            continue
        for perm in perms:
            check(all(m[perm[i]][perm[j]] == m[i][j]
                      for i, j in product(range(3), repeat=2)), (a, b, perm))
        found[a, b] = [sum(m[i][perm[i]] for i in range(3)) for perm in perms]
    check(set(found) == {(0, 0), (3, 0), (1, 1), (2, -1)}, found)
    for i, perm in enumerate(perms):
        fixed = sum(j == v for j, v in enumerate(perm))
        check(found[1, 1][i] == 3 and found[2, -1][i] == 3*(fixed-1), perm)
    print("Rational projectors on grid 169, idempotents 4, permutations 6")


def mul(a, b):
    c = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def cubic():
    # Squarefree polynomial discriminant permits direct use of the reduction.
    eta = eta_coefficients(LIMIT)
    z = [0]*(LIMIT+1)
    z[1] = 1
    counts = Counter()
    direct = 0
    for p in primes(LIMIT):
        r = roots(p)
        if p <= 5000:
            check(r == sum((x*x*x - x - 1) % p == 0 for x in range(p)), (p, r))
            direct += 1
        check((p == 23) == (r == 2), (p, r))
        deg = {0: (3,), 1: (1, 2), 2: (1, 1), 3: (1, 1, 1)}[r]
        counts[deg] += 1
        poly = [1]
        for f in deg:
            poly = mul(poly, [1] + [0]*(f-1) + [-1])
            q = p**f
            for n in range(q, LIMIT+1, q):
                z[n] += z[n//q]
        chi = 0 if p == 23 else (1 if p % 23 in SQUARES else -1)
        plane = [1, -eta[p], chi] if chi else [1, -eta[p]]
        check(poly == mul([1, -1], plane), (p, poly, plane))
    # Independent Dirichlet convolution computed from the pentagonal eta series.
    convolution = [0]*(LIMIT+1)
    for d, e in enumerate(eta):
        if e:
            for n in range(d, LIMIT+1, d):
                convolution[n] += e
    for n in range(1, LIMIT+1):
        check(z[n] == convolution[n], (n, z[n], convolution[n]))
    print("Primes", sum(counts.values()), "direct root counts", direct, "bound", LIMIT)
    print("Residue degrees and counts", sorted(counts.items()))
    print("Ideal coefficients versus zeta times eta", LIMIT)


def arch():
    # Floating-point cross-check on a positive grid, not a proof of continuation.
    for i in range(1, 81):
        s = 1 + i/8
        g0 = math.gamma(s/2) * math.pi**(-s/2)
        g1 = math.gamma((s+1)/2) * math.pi**(-(s+1)/2)
        mellin = (math.sqrt(23)/(2*math.pi))**s * math.gamma(s)
        check(math.isclose(23**(s/2)*g0*g1, 2*mellin, rel_tol=2e-14), s)
        for w in range(-10, 11):
            check(math.isclose(23**(s/2), 23**(w/4)*23**((s-w/2)/2),
                               rel_tol=2e-14), (w,s))
    print("Gamma scale 80 values, conductor shifts 1680, tolerance 2e-14")


if __name__ == "__main__":
    projectors()
    cubic()
    arch()
    print("Discrepancies 0")
