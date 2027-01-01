"""Finite check from reduced forms, Gauss composition and cubic root counts.
Only the standard library is needed. No Fourier table or Lean output is read.
"""
from math import gcd, isqrt

LIMIT = 4096
PARAMETERS = [*range(1, 32, 2), 115, 127, 193, 461]


def require(test, *witness):
    if not test:
        raise ValueError(witness)


def field_level(m):
    n = 27*m*m - 4
    a = 1
    d = 3
    while d*d <= n:
        while n % (d*d) == 0:
            n //= d*d
            a *= d
        d += 2
    require(n % 8 == 7 and n*a*a == 27*m*m - 4, m)
    return n, a


def reduced(n):
    return [(a, b, (b*b+n)//(4*a)) for a in range(1, isqrt(n//3)+1)
            for b in range(1-a, a+1) if (b*b+n) % (4*a) == 0
            and ((b*b+n) > 4*a*a or ((b*b+n) == 4*a*a and b >= 0))]


def reduce_form(a, b, n):
    while True:
        b = a - (a-b) % (2*a)
        c, r = divmod(b*b+n, 4*a)
        require(not r, a, b, n)
        if c >= a:
            return a, abs(b) if c == a else b, c
        a, b = c, -b


def compose(f, g, n):
    # A primitive change of variables makes the leading terms coprime.
    a, b, c = f
    d, e, _ = g
    if d % 2 == 0 and c % 2 == 0 and (a+b) % 2 == 0:
        a, b, c = c, -b, a
    x = 0
    while gcd(a*x*x+b*x+c, d) != 1:
        x += 1
    a, b = a*x*x+b*x+c, -2*a*x-b
    B = b + 2*a*((e-b)//2*pow(a, -1, d) % d)
    return reduce_form(a*d, B, n)


def kernels(forms, n):
    # All index-three subgroups, independent of the cubic polynomial.
    pos = {q: i for i, q in enumerate(forms)}
    mul = [[pos[compose(f, g, n)] for g in forms] for f in forms]
    h = len(forms)
    for i, row in enumerate(mul):
        require(row[0] == i and sorted(row) == list(range(h)), n, i)
        require(all(v == mul[j][i] for j, v in enumerate(row)), n, i)
    cubes = frozenset(mul[mul[i][i]][i] for i in range(h))
    seen = {cubes}
    work = [cubes]
    while work:
        H = work.pop()
        if 3*len(H) == h:
            yield H
            continue
        require(3*len(H) < h, n, H)
        for i in range(h):
            if i in H:
                continue
            J = H | {mul[i][j] for j in H} | {mul[mul[i][i]][j] for j in H}
            if J not in seen:
                seen.add(J)
                work.append(J)


def lattice(q, n):
    a, b, c = q
    v = [0]*(LIMIT+1)
    # 4a Q(x,y) = (2a x + b y)^2 + n y^2.
    r = isqrt(4*a*LIMIT//n)
    for y in range(-r, r+1):
        s = isqrt(4*a*LIMIT-n*y*y)
        for x in range(-((s+b*y)//(2*a)), (s-b*y)//(2*a)+1):
            v[a*x*x+b*x*y+c*y*y] += 1
    return v


def primes():
    spf = list(range(LIMIT+1))
    for p in range(2, isqrt(LIMIT)+1):
        if spf[p] == p:
            for i in range(p*p, LIMIT+1, p):
                spf[i] = min(spf[i], p)
    return spf


def cubic(m, n, index, spf, roots):
    result = [0, 1]
    local = {}
    for i in range(2, LIMIT+1):
        p = spf[i]
        if i == p:
            if n % p == 0:
                t, det = 1, 0
            elif index % p == 0:
                det = 1 if pow(-n, (p-1)//2, p) == 1 else -1
                t = 1+det
                print(f"  index prime {p}, distinct roots {roots[p][m % p]}, a_p {t}, det {det}")
            else:
                t = roots[p][m % p]-1
                det = -1 if t == 0 else 1
            local[p] = t, det
        t, det = local[p]
        result.append(t*result[i//p] - (det*result[i//(p*p)] if i % (p*p) == 0 else 0))
    return result


def main():
    spf = primes()
    roots = {}
    for p in range(2, LIMIT+1):
        if spf[p] == p:
            counts = [0]*p
            for x in range(p):
                counts[(x*x*x-x) % p] += 1
            roots[p] = counts
    print("Cubic Euler recurrence vs reduced binary forms, exact integer arithmetic")
    tot = 0
    for m in PARAMETERS:
        n, index = field_level(m)
        qs = reduced(n)
        vs = [lattice(f, n) for f in qs]
        tests = list(kernels(qs, n))
        print(f"m={m:3d} N={n:5d} index={index:2d} classes={len(qs):3d} candidates={len(tests)}")
        a = cubic(m, n, index, spf, roots)
        # Average the two inverse order-three characters, divide by the two units.
        matching = 0
        for H in tests:
            weights = [2 if j in H else -1 for j in range(len(qs))]
            if all(sum(w*r for w, r in zip(weights, col)) == 4*v
                   for col, v in zip(zip(*vs), a)):
                matching += 1
        require(matching == 1, m, matching)
        tot += len(a)
    print(f"{len(PARAMETERS)} parameters, {len(roots)} primes through {LIMIT}, "
          f"{tot} coefficients including constant terms, one matching kernel per parameter.")


if __name__ == "__main__":
    main()
