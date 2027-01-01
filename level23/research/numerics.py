#!/usr/bin/env python3
"""Independent, deterministic arithmetic checks for the level-23 research modules.

Run with Python 3.9+ from the level23 directory:
    python3 research/numerics.py > research/numerics.txt

Only the standard library is used.  No Lean output, tables of number fields,
or precomputed Fourier coefficients are read.  Finite tests cannot establish
the universal theorems.  In particular the class-number check below is a
numerical consequence suggested by class field theory.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import isqrt, prod
from random import Random


MAX_M = 399
MAX_P = 997
MAX_N = 10_000
BLOCK = 64
MAX_RANK = 24
SAMPLES = 8
SEED = 23


def check(ok, *case):
    if not ok:
        raise AssertionError(case)


def primes(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if flags[p]]


def factor(n):
    """Positive integers in this application are at most 27*MAX_M**2."""
    fs = Counter()
    for p in range(2, isqrt(n) + 1):
        if p*p > n:
            break
        while n % p == 0:
            n //= p
            fs[p] += 1
    if n > 1:
        fs[n] += 1
    return fs


def class_number(d):
    """Count reduced primitive positive definite forms of odd fundamental d<0.

    For b>0, the forms with b and -b are both counted except on a boundary.
    Primitivity follows from squarefreeness of d.
    """
    check(d < 0 and d % 4 == 1, "quadratic discriminant", d)
    count = 0
    for a in range(1, isqrt(-d // 3) + 1):
        for b in range(1, a + 1, 2):
            c, rem = divmod(b*b - d, 4*a)
            if rem == 0 and c >= a:
                count += 1 if b == a or a == c else 2
    return count


def trim(f):
    while len(f) > 1 and not f[-1]:
        f.pop()
    return tuple(f)


def multiply(f, g):
    """Polynomials in ascending powers of T."""
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return trim(h)


def evaluate(f, t):
    v = 0
    for a in reversed(f):
        v = v*t + a
    return v


def cycles(perm):
    seen = set()
    for i in range(len(perm)):
        if i not in seen:
            orbit = []
            j = i
            while j not in seen:
                orbit.append(j)
                seen.add(j)
                j = perm[j]
            yield orbit


def cycle_poly(perm, signs):
    f = (1,)
    for orbit in cycles(perm):
        sign = prod(signs[i] for i in orbit)
        f = multiply(f, (1,) + (0,) * (len(orbit)-1) + (-sign,))
    return f


@dataclass(frozen=True)
class Zeta:
    """a+b*w in Z[w], with w^2+w+1=0."""
    a: int
    b: int = 0

    def __neg__(self):
        return Zeta(-self.a, -self.b)

    def __add__(self, x):
        if isinstance(x, int):
            return Zeta(self.a + x, self.b)
        return Zeta(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __mul__(self, x):
        if isinstance(x, int):
            return Zeta(self.a*x, self.b*x)
        return Zeta(self.a*x.a - self.b*x.b,
                    self.a*x.b + self.b*x.a - self.b*x.b)

    __rmul__ = __mul__

    def as_int_over(self, d):
        check(self.b == 0 and self.a % d == 0, "nonintegral coefficient", self, d)
        return self.a // d


def compose(g, h):
    """Apply h first, then g."""
    return tuple(g[i] for i in h)


def mul2(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


ID = (0, 1, 2)
ROT = (1, 2, 0)
SWAP = (1, 0, 2)
S3 = tuple(permutations(ID))
A3 = (ID, ROT, compose(ROT, ROT))
W = Zeta(0, 1)
CHAR = dict(zip(A3, (Zeta(1), W, W*W)))


def induced(g):
    """Use representatives 1,t and solve g*r_i = r_j*h for each column."""
    out = [[Zeta(0), Zeta(0)] for _ in range(2)]
    for i, rep in enumerate((ID, SWAP)):
        x = compose(g, rep)
        j = int(x not in A3)
        h = compose((ID, SWAP)[j], x)
        out[j][i] = CHAR[h]
    return tuple(map(tuple, out))


def std(g):
    """Augmentation plane in the basis e_0-e_2, e_1-e_2."""
    return tuple(tuple(int(g[j] == i) - int(g[2] == i)
                       for j in range(2)) for i in range(2))


def average_denominator(mats, group, g):
    """det(1-T*rho(g)*avg_I), with exact division by |I|."""
    terms = [mats[compose(g, u)] for u in group]
    (a, b), (c, d) = [[sum(m[i][j] for m in terms) for j in range(2)]
                      for i in range(2)]
    size = len(group)
    return trim([1, (-(a+d)).as_int_over(size),
                 (a*d + -(b*c)).as_int_over(size*size)])


def check_s3():
    mats = {g: induced(g) for g in S3}
    basis = ((Zeta(1), W*W), (W*W, Zeta(1)))
    check(W*W*W == Zeta(1) and W != Zeta(1), "character order")
    check(W*W*W*W != Zeta(1), "singular eigenbasis")
    for g in S3:
        check(mul2(std(g), basis) == mul2(basis, mats[g]), "intertwiner", g)
        for h in S3:
            check(mul2(mats[g], mats[h]) == mats[compose(g, h)], "group law", g, h)

    # In the permutation representation the invariant basis consists of
    # orbit sums. Removing its constant line gives the standard representation.
    subgroups = [(ID,), A3, S3] + [(ID, t) for t in S3 if t not in A3]
    factors = {}
    for inertia in subgroups:
        orbits = sorted({tuple(sorted({u[i] for u in inertia})) for i in ID})
        for g in S3:
            if {compose(g, u) for u in inertia} != {compose(u, g) for u in inertia}:
                continue
            perm = tuple(orbits.index(tuple(sorted(g[i] for i in orb))) for orb in orbits)
            f = average_denominator(mats, inertia, g)
            check(len(f) == len(orbits), "invariant rank", inertia, g)
            check(multiply(f, (1, -1)) == cycle_poly(perm, [1]*len(perm)),
                  "inertia orbit polynomial", inertia, g)
            for u in inertia:
                check(f == average_denominator(mats, inertia, compose(g, u)),
                      "change of Frobenius lift", g, u)
            factors[inertia, g] = f
    print("S3: 6 exact intertwining identities, 36 multiplication laws, character order 3.")
    print(f"Inertia: {len(subgroups)} subgroups, {len(factors)} normalizer pairs, "
          "all changes of lift checked.")
    return {
        "111": factors[(ID,), ID],
        "12": factors[(ID,), SWAP],
        "3": factors[(ID,), ROT],
        "ramified": factors[(ID, SWAP), ID],
    }


def remainder(f, g, p):
    f = list(f)
    inv = pow(g[-1], -1, p)
    while f and len(f) >= len(g):
        c = f[-1]*inv % p
        i = len(f) - len(g)
        for j, a in enumerate(g):
            f[i+j] = (f[i+j] - c*a) % p
        while f and not f[-1]:
            f.pop()
    return tuple(f)


def distinct_roots(m, p):
    """Degree of gcd(X^3-X-m,X^p-X) by quotient-ring arithmetic."""
    f = (-m % p, p-1, 0, 1)
    v = (1,)
    for bit in bin(p)[2:]:
        v = remainder(multiply(v, v), f, p)
        if bit == "1":
            v = remainder((0,) + v, f, p)
    g = list(v) + [0] * max(0, 2-len(v))
    g[1] = (g[1]-1) % p
    while g and not g[-1]:
        g.pop()
    while g:
        f, g = g, remainder(f, g, p)
    return len(f)-1


def symbol(d, p):
    """Quadratic character for a unit d, including p=2."""
    check(d % p, "expected a unit", p, d)
    if p == 2:
        return 1 if d % 8 in (1, 7) else -1
    return 1 if pow(d, (p-1)//2, p) == 1 else -1


def bad_prime(m, p, exponent, fundamental):
    """Split off the simple root, then inspect the remaining quadratic.

    At odd p dividing 4-27m^2 the simple root is 3m modulo p.
    After Hensel lifting s, the other factor is X^2+sX+s^2-1.
    Its discriminant 4-3s^2 has valuation v_p(4-27m^2).
    """
    s = 3*m % p
    t = -3*m * pow(2, -1, p) % p
    check(s != t and p > 3 and (3*t*t-1) % p == 0 and
          (s**3-s-m) % p == (t**3-t-m) % p == 0, "simple and double roots", m, p)
    mod = p
    for _ in range(exponent):
        s += mod * (-(s**3-s-m)//mod * pow(3*s*s-1, -1, p) % p)
        mod *= p
        check((s**3-s-m) % mod == 0, "Hensel lift", m, p, mod)
    unit, rem = divmod(4-3*s*s, p**exponent)
    check(not rem and unit % p != 0, "quadratic factor valuation", m, p)
    check((fundamental % p == 0) == bool(exponent % 2), "ramification", m, p)
    if exponent % 2:
        return "ramified"
    check(symbol(unit, p) == symbol(fundamental, p), "index prime", m, p)
    return "111" if symbol(unit, p) == 1 else "12"


def local(m, p, count, exponent, fundamental, denominators):
    """Compare field residue degrees and the induced Euler denominator."""
    if exponent:
        check(count == 2, "colliding roots", m, p)
        kind = bad_prime(m, p, exponent, fundamental)
    else:
        check(count in (0, 1, 3), "unramified root count", m, p)
        kind = {0: "3", 1: "12", 3: "111"}[count]
    den = denominators[kind]
    if kind == "ramified":
        degrees = [1, 1]
        check(den == (1, -1), "ramified denominator", m, p)
    else:
        degrees = [int(x) for x in kind]
        check(den == (1, 1-degrees.count(1), symbol(fundamental, p)),
              "trace or determinant", m, p)
    target = (1,)
    for f in degrees:
        target = multiply(target, (1,) + (0,)*(f-1) + (-1,))
    check(multiply((1, -1), den) == target, "cubic Euler denominator", m, p)
    return kind, den


def check_family(denominators):
    parameters = range(1, MAX_M+1, 2)
    small = primes(MAX_P)
    # A single direct scan over F_p serves all parameters at p.
    counts = {p: Counter((x**3-x) % p for x in range(p)) for p in small}
    kinds = Counter()
    collision_types = Counter()
    fields = {}
    squarefree = 0
    for m in parameters:
        disc = 4-27*m*m
        # The resultant with the derivative is -disc.  Multiplication by
        # 3X^2-1 on the basis 1,X,X^2 is a 3-by-3 integer matrix.
        resultant = determinant([[-1, 3*m, 0], [0, 2, 3*m], [3, 0, 2]])
        check(disc < 0 and disc == -resultant and disc % 8 == 1, "discriminant", m)
        factors = factor(-disc)
        square = prod(p**(e//2) for p, e in factors.items())
        d = disc // square**2
        check(d % 4 == 1 and d*square*square == disc, "fundamental discriminant", m)
        fields[m] = d
        squarefree += int(square == 1)
        conductor = 1
        for p in sorted(set(small) | set(factors)):
            count = distinct_roots(m, p)
            if p in counts:
                check(count == counts[p][m % p], "root scan versus gcd", m, p)
            kind, den = local(m, p, count, factors[p], d, denominators)
            kinds[kind] += 1
            if factors[p] > 1:
                collision_types[kind] += 1
            if kind == "ramified":
                conductor *= p**(2 - (len(den)-1))
        check(conductor == -d, "tame conductor from local codimensions", m)
        if square == 1:
            check(conductor == -disc, "squarefree conductor", m)
    block = [4*BLOCK+2*i+1 for i in range(BLOCK)]
    for m, n in combinations(block, 2):
        x = (4-27*m*m)*(4-27*n*n)
        check(isqrt(x)**2 != x and fields[m] != fields[n], "squareclass", m, n)
    classes = [class_number(d) for d in sorted(set(fields.values()))]
    check(all(h > 0 and h % 3 == 0 for h in classes), "class number multiple of 3")
    print(f"Odd m in [1,{MAX_M}]: {len(fields)} cubics, {squarefree} squarefree "
          f"polynomial discriminants, {len(classes)} distinct fundamental discriminants.")
    print(f"Distinctness block: {BLOCK} odd m in [{block[0]},{block[-1]}], "
          f"{BLOCK*(BLOCK-1)//2} nonsquare products.")
    print(f"Extra numerical check: {len(classes)} reduced-form class numbers, "
          f"range {min(classes)}..{max(classes)}, all divisible by 3.")
    print(f"Local checks: {len(small)} primes up to {MAX_P} for every m "
          f"({len(small)*len(fields)} direct counts vs gcd), plus all other discriminant primes.")
    print(f"Euler denominators: {sum(kinds.values())} pairs; "
          + ", ".join(f"{k}={kinds[k]}" for k in denominators) + ".")
    print(f"Of these, {sum(collision_types.values())} pairs have p^2 dividing the "
          "polynomial discriminant; " +
          ", ".join(f"{k}={collision_types[k]}" for k in denominators) + ".")
    print("Tame conductor predicted from invariant codimensions equals the "
          "absolute fundamental discriminant for every sampled m.")


def pentagonal(bound):
    yield 0, 1
    k = 1
    while k*(3*k-1) <= 2*bound:
        for i in (k*(3*k-1)//2, k*(3*k+1)//2):
            if i <= bound:
                yield i, (-1)**k
        k += 1


def eta_coefficients(n):
    """q times the two Euler products via the pentagonal number theorem."""
    a = [0]*(n+1)
    terms = list(pentagonal(n-1))
    for j, v in pentagonal((n-1)//23):
        for i, u in terms:
            index = 1+i+23*j
            if index > n:
                break
            a[index] += u*v
    return a


def eta_direct(n):
    """Literal product, truncated after degree n."""
    a = [0, 1] + [0]*(n-1)
    for step in (1, 23):
        for k in range(step, n+1, step):
            for i in range(n, k-1, -1):
                a[i] -= a[i-k]
    return a


def check_eta(denominators):
    a = eta_coefficients(MAX_N)
    cutoff = min(512, MAX_N)
    check(a[:cutoff+1] == eta_direct(cutoff), "direct eta product")
    ps = primes(MAX_N)
    b = [0] * (MAX_N+1)
    b[1] = 1
    for p in ps:
        roots = sum((x*x*x - x - 1) % p == 0 for x in range(p))
        check(a[p] == roots-1, "eta at prime", p)
        _, den = local(1, p, roots, int(p == 23), -23, denominators)
        # Multiply the inverse local series into a truncated Dirichlet series.
        q, prev, cur = p, 0, 1
        while q <= MAX_N:
            prev, cur = cur, -den[1]*cur - (den[2]*prev if len(den) == 3 else 0)
            for i in range(1, MAX_N//q+1):
                if i % p:
                    b[i*q] = b[i]*cur
            q *= p
    for n in range(1, MAX_N+1):
        check(a[n] == b[n], "eta versus local series", n, a[n], b[n])
        check(a[n]**2 <= 4*n, "normalized coefficient bound", n)
    print(f"m=1: literal eta product through {cutoff}; direct root counts "
          f"at {len(ps)} primes through {MAX_N}, including 23.")
    print(f"m=1: {MAX_N} positive-index coefficients from the eta product vs "
          "the induced Euler factors; a(n)^2 <= 4n throughout.")


def determinant(a):
    """Bareiss fraction-free elimination, with row swaps and singular cases."""
    a = [list(row) for row in a]
    n = len(a)
    if n == 0:
        return 1
    sign, previous = 1, 1
    for i in range(n-1):
        if not a[i][i]:
            pivot = next((k for k in range(i+1, n) if a[k][i]), None)
            if pivot is None:
                return 0
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for k in range(i+1, n):
            for j in range(i+1, n):
                x = a[i][i]*a[k][j] - a[k][i]*a[i][j]
                a[k][j], rem = divmod(x, previous)
                if rem:
                    raise ArithmeticError("non-exact Bareiss division")
        previous = a[i][i]
    return sign*a[-1][-1]


def verify_polynomial(matrix, scale, polynomial):
    """Both sides have degree at most n, so n+1 distinct values suffice."""
    n = len(matrix)
    check(len(polynomial) <= n+1, "degree", n)
    for t in range(-(n//2), n-n//2+1):
        a = [[(scale if i == j else 0) - t*x for j, x in enumerate(row)]
             for i, row in enumerate(matrix)]
        check(determinant(a) == scale**n * evaluate(polynomial, t),
              "determinant", scale, t, matrix, polynomial)


def signed_compose(g, h):
    p, s = g
    q, u = h
    return compose(p, q), tuple(u[i]*s[q[i]] for i in range(len(p)))


def signed_sum(elements, n):
    a = [[0]*n for _ in range(n)]
    for p, s in elements:
        for i in range(n):
            a[p[i]][i] += s[i]
    return a


def fixed_action(g, h):
    """For cyclic inertia <h>, build a basis of fixed vectors.

    Each h-cycle with positive sign product contributes one vector with
    coordinates +/-1. The commuting signed permutation g permutes these
    lines, possibly changing signs.
    """
    p, s = h
    q, u = g
    basis = []
    for orbit in cycles(p):
        if prod(s[i] for i in orbit) == 1:
            v = [0]*len(p)
            v[orbit[0]] = 1
            for i in orbit:
                v[p[i]] = v[i]*s[i]
            basis.append(v)
    perm, signs = [], []
    for v in basis:
        image = [0]*len(p)
        for i, a in enumerate(v):
            image[q[i]] = u[i]*a
        sign = next(x for x in image if x)
        perm.append(basis.index([sign*x for x in image]))
        signs.append(sign)
    check(sorted(perm) == list(range(len(basis))), "fixed basis permutation", g, h)
    return perm, signs


def check_signed():
    exhaustive, random_count, avg_count = 0, 0, 0
    for n in range(5):
        for g in product(permutations(range(n)), product((-1, 1), repeat=n)):
            verify_polynomial(signed_sum([g], n), 1, cycle_poly(*g))
            exhaustive += 1
    rng = Random(SEED)
    for n in range(1, MAX_RANK+1):
        identity = (tuple(range(n)), (1,)*n)
        for j in range(SAMPLES):
            g = (tuple(rng.sample(range(n), n)), tuple(rng.choice((-1, 1)) for _ in range(n)))
            verify_polynomial(signed_sum([g], n), 1, cycle_poly(*g))
            random_count += 1
            h = identity
            for _ in range(1+j):
                h = signed_compose(g, h)
            inertia = [identity]
            while signed_compose(h, inertia[-1]) != identity:
                inertia.append(signed_compose(h, inertia[-1]))
            if len(inertia) > 1:
                avg = signed_sum((signed_compose(g, u) for u in inertia), n)
                verify_polynomial(avg, len(inertia), cycle_poly(*fixed_action(g, h)))
                avg_count += 1
    print(f"Signed permutations: {exhaustive} exhaustive cases in ranks 0..4, "
          f"{random_count} seeded samples in ranks 1..{MAX_RANK} (seed {SEED}).")
    print(f"Nontrivial cyclic inertia: {avg_count} full-space averages vs "
          "signed cycle products on explicit invariant bases.")
    print("Each degree <= n polynomial identity was tested at n+1 distinct "
          "integers by fraction-free elimination.")


def main():
    print("Level 23 research checks | Python standard library | exact arithmetic")
    denominators = check_s3()
    print("Coefficients in ascending powers of T: " +
          ", ".join(f"{k}={v}" for k, v in denominators.items()))
    check_family(denominators)
    check_eta(denominators)
    check_signed()
    print("PASS. No discrepancies in these finite checks.")


if __name__ == "__main__":
    main()
