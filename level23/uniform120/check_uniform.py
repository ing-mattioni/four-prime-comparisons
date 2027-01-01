"""Independent finite tests for t^3-t-m and its two local inducing orders.

Only the Python standard library is used. All calculations are exact; no Lean
output, precomputed coefficient tables or floating point values are used.
"""
from collections import Counter
from itertools import product
from math import prod

PARAMETERS = (*range(1, 32, 2), 115, 127, 193, 461, 483)
LIMIT = 509
DEGREE = 12
# Powers of z = exp(pi*i/3) in the basis (1,z), with z^2=z-1.
ROOTS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def check(ok, *data):
    if not ok:
        raise ValueError(data)


def factors(n):
    d = 2
    while d*d <= n:
        while n % d == 0:
            yield d
            n //= d
        d += 1
    if n > 1:
        yield n


def jacobi(a, n):
    check(n > 0 and n % 2, a, n)
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def legendre(u, p):
    s = pow(u, (p-1)//2, p)
    return -1 if s == p-1 else s


def hensel(p, a, b, c, d):
    """Count Z_p roots. Zoom into each singular residue by x=r+p*y,
    divide out the content and repeat. Simple roots lift uniquely."""
    count = 0
    for r in range(p):
        f = ((a*r+b)*r+c)*r+d
        if f % p:
            continue
        df = (3*a*r+2*b)*r+c
        if df % p:
            count += 1
        else:
            t = (a*p**3, (3*a*r+b)*p*p, df*p, f)
            while all(x % p == 0 for x in t):
                t = tuple(x//p for x in t)
            count += hensel(p, *t)
    return count


def ramified_character(n, p):
    """Test omega_p(p^e*u) by cancelling p^e on the rational diagonal
    and evaluating the resulting unit idele by CRT modulo N."""
    q = n//p
    sign = jacobi(p, q)
    units = {*range(1, min(p, 64)), p-1,
             next(u for u in range(2, p) if legendre(u, p) == -1)}
    check({legendre(u, p) for u in units} == {-1, 1}, n, p)
    for u in units:
        for e in range(-2, 3):
            y = pow(p, -e, q)
            x = y + q*((u-y)*pow(q, -1, p) % p)
            value = legendre(u, p) * sign**(e % 2)
            check(jacobi(x, n) == value, n, p, e, u)
    return sign


def local(m, n, index, p):
    r = hensel(p, 1, 0, -1, -m)
    bad = n % p == 0
    det = jacobi(p, n)
    check(det == (1 if p == 2 else legendre(-n, p)), n, p)
    if bad:
        check(r == 1 and det == 0, m, p, r)
        a = 1
        sign = ramified_character(n, p)
        roots = (0, 0 if sign == 1 else 3)
    else:
        a = r-1
        sign = det
        roots = {-1: (2, 4), 0: (0, 3), 2: (0, 0)}[a]
    if index % p == 0:
        naive = sum((x*x*x-x-m) % p == 0 for x in range(p))
        check(naive == 2 and a == 1+det, m, p, r, a)
        print(f"  index prime {p}: roots mod p={naive}, roots in Z_p={r}, a_p={a}")
    check(ROOTS[sum(roots) % 6] == (sign, 0), m, p, roots)
    # Symmetric powers of the Frobenius roots on inertia invariants
    # versus the Euler recurrence. At bad p only the first line survives.
    prev, cur = 0, 1
    for k in range(1, DEGREE+1):
        prev, cur = cur, a*cur-det*prev
        terms = [ROOTS[((k-j)*roots[0]+j*roots[1]) % 6]
                 for j in range(1 if bad else k+1)]
        check(tuple(map(sum, zip(*terms))) == (cur, 0), m, p, k)
    return bad, sign, a, roots


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def det(g):
    a, b, c, d = g
    return a*d-b*c


def shifts(p, bad):
    return [(p, -i, 0, 1) for i in range(p)] + ([] if bad else [(1, 0, 0, p)])


def permutations(p, bad):
    """All residue classes of K, each with a second integral lift.
    Predict the action on the lines (-i,1), (1,0), then independently
    multiply adj(S_j)*k*S_i and check its quotient by p lies in K."""
    reps = shifts(p, bad)
    adj = [(d, -b, -c, a) for a, b, c, d in reps]
    classes = (((a, b, 0, 1) for a in range(1, p) for b in range(p)) if bad
               else (k for k in product(range(p), repeat=4) if det(k) % p))
    count = 0
    for a, b, c, d in classes:
        for k in ((a, b, c, d), (a+p, b-2*p, c+p, d-p)):
            images = set()
            for i, s in enumerate(reps):
                x, y = (a*i-b, d-c*i) if i < p else (-a, c)
                j = x*pow(y, -1, p) % p if y % p else p
                check(j < len(reps) and j not in images, p, k, i, j)
                images.add(j)
                h = mul(adj[j], mul(k, s))
                check(all(z % p == 0 for z in h), p, k, i, j, h)
                g = tuple(z//p for z in h)
                check(det(g) % p and (not bad or (g[2] % p, g[3] % p) == (0, 1)),
                      p, k, i, j, g)
            count += 1
    expected = p*(p-1) if bad else (p*p-1)*(p*p-p)
    check(count == 2*expected, p, count)
    return count, count*len(reps)


def valuation(t, p):
    check(t != 0, t, p)
    n = 0
    while t % p == 0:
        t //= p
        n += 1
    return n


def section(g, p, bad, roots, reverse):
    """Return p^(v(det g)/2) times the newvector at integral g.
    The two ramified sections live on complementary Iwahori cells.
    Their bottom pivots are d (standard) and c (reversed)."""
    _, _, c, d = g
    t = det(g)
    v = valuation(t, p)
    w = min(valuation(x, p) for x in (c, d) if x)
    scale = p**w
    alpha, beta = roots[::-1] if reverse else roots
    if bad:
        if bool(c//scale % p) != reverse:
            return 0, 0
        if reverse:
            # The first diagonal entry in the upper cell is -det(g)/c.
            scale *= legendre(-(t//p**v)*(c//scale), p)
        else:
            scale *= legendre(d//scale, p)
    x, y = ROOTS[(alpha*(v-w)+beta*w) % 6]
    return scale*x, scale*y


def compact_sum(f, p, g):
    """Unnormalized compact inner product <f,R(g)f> with the common
    determinant scale. Primitive bottom rows modulo p^(1+v(det g))
    up to unit scaling suffice: the bottom pivot has valuation <= v(det g).
    Return the numerator and the squared norm (both counting measures)."""
    size = p**(1+valuation(det(g), p))
    reps = [(1, 0, x, 1) for x in range(size)]
    reps.extend((0, 1, 1, y) for y in range(0, size, p))
    a = b = norm = 0
    for k in reps:
        u, v = f(k)
        check(v == 0 and abs(u) <= 1, p, k)
        if u:
            x, y = f(mul(k, g))
            a += u*x
            b += u*y
            norm += 1
    check(norm > 0, p, g)
    return (a, b), norm


def model(p, bad, sign, a, roots):
    reps = shifts(p, bad)
    matrices = [(1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 1, 1), (1, 0, p, 1),
                (p, 0, 0, p), (1, 0, p, p*p), (1, 0, 1, p*p), (p*p, 0, 0, 1),
                (p, 1, 0, p), (1, 2, 1, 2+p)] + reps
    sample = matrices[:4] + [reps[0], matrices[9]]
    if p <= 13:
        sample += matrices[4:9]
    averages = []
    for order in (False, True):
        def f(g):
            return section(g, p, bad, roots, order)

        for g in matrices:
            lhs = tuple(map(sum, zip(*(f(mul(g, s)) for s in reps))))
            check(lhs == tuple(p*a*x for x in f(g)), p, bad, order, roots, g, lhs)
            check(f(tuple(p*x for x in g)) == tuple(p*sign*x for x in f(g)),
                  p, bad, order, sign, g)
        averages.append([compact_sum(f, p, g) for g in sample])
    for g, ((x, u), (y, v)) in zip(sample, zip(*averages)):
        check(tuple(t*v for t in x) == tuple(t*u for t in y), p, bad, g, x, y)
    return 2*len(matrices), len(sample)


def main():
    primes = {p for p in range(2, LIMIT+1) if next(factors(p)) == p}
    models = set()
    counts = Counter()
    for m in PARAMETERS:
        vals = Counter(factors(27*m*m-4))
        n = prod(p for p, e in vals.items() if e % 2)
        index = prod(p**(e//2) for p, e in vals.items())
        check(n % 8 == 7 and n*index**2 == 27*m*m-4, m)
        ramified = {}
        print(f"m={m:3d} N={n:5d} index={index:2d}")
        for p in sorted(primes | vals.keys()):
            bad, sign, a, roots = local(m, n, index, p)
            counts['places'] += 1
            if bad:
                ramified[p] = sign
                counts[sign] += 1
            if p <= 61:
                models.add((p, bad, sign, a, roots))
        print("  ramified p:omega_p(p) " + " ".join(f"{p}:{s:+d}" for p, s in ramified.items()))
    check(counts[1] and counts[-1], counts)
    print(f"{len(PARAMETERS)} parameters, {counts['places']} (m,p) pairs "
          f"(all primes <= {LIMIT} plus discriminant divisors), "
          f"{DEGREE*counts['places']} Euler coefficients")
    print(f"Ramified uniformizers: +1 in {counts[1]} cases, -1 in {counts[-1]} cases")
    for args in sorted(models):
        h, c = model(*args)
        counts['Hecke'] += h
        counts['averages'] += c
    print(f"{len(models)} distinct local inputs through 61, {counts['Hecke']} tests each of "
          f"Hecke and center, {counts['averages']} normalized coefficient comparisons")
    ramified_primes = sorted({p for p, bad, *_ in models if bad})
    for bad, ps in ((False, [2, 3, 5, 7]), (True, ramified_primes)):
        tests = [permutations(p, bad) for p in ps]
        lifts, quotients = map(sum, zip(*tests))
        print(f"{'K1(p)' if bad else 'GL2(Z_p)'} at {ps}: "
              f"{lifts} permutations, {quotients} shift quotients")
    print("All finite tests passed.")


if __name__ == "__main__":
    main()
