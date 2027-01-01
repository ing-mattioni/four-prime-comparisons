"""Independent integer checks for the level 23 character and eta product."""

from collections import Counter
from math import gcd, isqrt

LIMIT = 10_000
# Exponents of a primitive cube root of unity, up to complex conjugation.
CLASS = {(1, 1, 6): 0, (2, 1, 3): 1, (2, -1, 3): 2}
# Coordinates in the basis (1, w) of Z[w], where w^2 + w + 1 = 0.
UNITY = ((1, 0), (0, 1), (-1, -1))
SQUARES = {x * x % 23 for x in range(1, 23)}


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def primes(limit):
    sieve = [True] * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for n in range(p * p, limit + 1, p):
                sieve[n] = False
    return [p for p in range(2, limit + 1) if sieve[p]]


def reduce_ideal(p, r):
    """Reduce the norm form of (p, theta - r), theta^2 - theta + 6 = 0."""
    a, b = p, 1 - 2 * r
    c, rem = divmod(b * b + 23, 4 * a)
    check(rem == 0 and gcd(a, b, c) == 1, (p, r, a, b, c))
    while True:
        # Translate x by m*y to put -a < b <= a, then rotate if needed.
        m = (a - b) // (2 * a)
        b, c = b + 2 * m * a, c + m * b + m * m * a
        if a <= c:
            if a == c and b < 0:
                b = -b
            break
        a, b, c = c, -b, a
    check(b * b - 4 * a * c == -23 and (a, b, c) in CLASS, (p, r, a, b, c))
    return (a, b, c)


def grouped_polynomial(p, forms):
    """Return the coefficients in ascending degree, padding to degree two."""
    labels = [CLASS[f] for f in forms]
    if not labels:
        # (p) is principal of norm p^2.
        return "inert", (1, 0, -1)
    if len(labels) == 1:
        check(p == 23 and labels == [0], (p, forms))
        return "ramified", (1, -1, 0)
    check(len(labels) == 2, (p, forms))
    # Multiply (1 - w^i T)(1 - w^j T) exactly.
    i, j = labels
    u, v = UNITY[i]
    x, y = UNITY[j]
    d, e = UNITY[(i + j) % 3]
    check(v + y == 0 and e == 0, (p, forms))
    return ("principal split" if i == 0 else "nonprincipal split"), (1, -u - x, d)


def pentagonal(limit):
    yield 0, 1
    k = 1
    while k * (3 * k - 1) // 2 <= limit:
        for j in (-1, 1):
            n = k * (3 * k + j) // 2
            if n <= limit:
                yield n, (-1) ** k
        k += 1


def eta_coefficients(limit):
    # eta(z) eta(23z) = q product_{m>=1} (1-q^m)(1-q^(23m)).
    coeff = [0] * (limit + 1)
    for j, t in pentagonal((limit - 1) // 23):
        for i, s in pentagonal(limit - 1 - 23 * j):
            coeff[1 + i + 23 * j] += s * t
    return coeff


def main():
    eta = eta_coefficients(LIMIT)
    euler = [0] * (LIMIT + 1)
    euler[1] = 1
    counts = Counter()
    reduced = Counter()
    special = {}
    for p in primes(LIMIT):
        forms = [reduce_ideal(p, r) for r in range(p) if (r * r - r + 6) % p == 0]
        reduced.update(forms)
        kind, poly = grouped_polynomial(p, forms)
        counts[kind] += 1
        roots = sum((x * x * x - x - 1) % p == 0 for x in range(p))
        chi = 0 if p == 23 else (1 if p % 23 in SQUARES else -1)
        check(poly == (1, 1 - roots, chi) and eta[p] == roots - 1,
              (p, forms, poly, roots, chi, eta[p]))
        if p in (2, 23):
            special[p] = (forms, poly, roots, eta[p])
        # Divide the partial Euler product by 1 + u T + v T^2 at T = p^(-s).
        _, u, v = poly
        for n in range(1, LIMIT // p + 1):
            euler[p * n] = -u * euler[n] - (v * euler[n // p] if n % p == 0 else 0)

    check(special[2] == ([(2, 1, 3), (2, -1, 3)], (1, 1, 1), 0, -1), special[2])
    check(special[23] == ([(1, 1, 6)], (1, -1, 0), 2, 1), special[23])
    for n in range(1, LIMIT + 1):
        check(euler[n] == eta[n], (n, euler[n], eta[n]))

    print(f"Checked {sum(counts.values())} rational primes up to {LIMIT}.")
    print(f"{counts['inert']} inert, {counts['principal split']} principal split, "
          f"{counts['nonprincipal split']} nonprincipal split, {counts['ramified']} ramified.")
    print("Reduced forms counted by ideal of prime norm")
    for f in CLASS:
        print(f"  {list(f)}  {reduced[f]}")
    print("All grouped Euler polynomials agree with cubic root counts and chi_23.")
    print("p = 2    1 + T + T^2    0 cubic roots    a_2 = -1")
    print("p = 23   1 - T          2 cubic roots    a_23 = 1")
    print(f"Euler product and eta product agree for 1 <= n <= {LIMIT}.")
    print("Discrepancies  0")


if __name__ == "__main__":
    main()
