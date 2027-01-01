"""Exact integer checks for the local matrix coefficients, without Lean."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'private23'))
from numerics import check, eta_coefficients, primes, SQUARES

BOUND, DEPTH = 1_000_000, 32


def multiply(x, y, p):
    # Reduce x*y modulo X^3-X-1, in ascending degree.
    a, b, c = x
    d, e, f = y
    u, v = b*f + c*e, c*f
    return ((a*d + u) % p, (a*e + b*d + u + v) % p, (a*f + b*e + c*d + v) % p)


def roots(p):
    # Degree of gcd(X^p-X, X^3-X-1). This counts distinct roots even at 23.
    t, x, n = (1, 0, 0), (0, 1, 0), p
    while n:
        if n & 1:
            t = multiply(t, x, p)
        x = multiply(x, x, p)
        n //= 2
    a, b = [p-1, p-1, 0, 1], [t[0], (t[1]-1) % p, t[2]]
    while b and not b[-1]:
        b.pop()
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            scale = a[-1]*inv % p
            for i, v in enumerate(b):
                a[shift+i] = (a[shift+i] - scale*v) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a)-1


def local(r, k):
    if r == 3:
        return k+1
    if r == 2:
        return 1
    if r == 1:
        return 1-k % 2
    return (1, -1, 0)[k % 3]


def main():
    eta = eta_coefficients(BOUND)
    hist = Counter()
    seen = 0
    for p in primes(BOUND):
        r = roots(p)
        hist[r] += 1
        check(r-1 == eta[p], (p, r, eta[p]))
        if p <= 5000:
            check(r == sum((x*x*x-x-1) % p == 0 for x in range(p)), (p, r))
        delta = int(p != 23)
        chi = delta * (1 if p % 23 in SQUARES else -1)
        check((r == 2) == (p == 23), (p, r))
        check((r == 1) == (chi == -1), (p, r, chi))
        power = p
        # The recurrence for (p+delta) p^(n/2) u_n has integer entries.
        prev, cur = p+delta, p*eta[p]
        check(cur == p*local(r, 1), (p, 1))
        for n in range(1, DEPTH+1):
            if power <= BOUND:
                check(eta[power] == local(r, n), (p, n, power))
                power *= p
                seen += 1
            if n > 1:
                prev, cur = cur, eta[p]*cur - chi*prev
                target = p*local(r, n) - delta*chi*local(r, n-2)
                check(cur == target, (p, n, target, cur))
            if p == 23:
                check(cur == 23, (p, n, cur))
    total = sum(hist.values())
    print(f"Prime bound {BOUND}, primes {total}, largest radial exponent {DEPTH}")
    print("Cubic root counts", sorted(hist.items()))
    print(f"Eta coefficients checked at {seen} prime powers up to {BOUND}")
    print(f"Exact radial values checked {total*DEPTH}, exponents 1 to {DEPTH}")
    print("Discrepancies 0")


if __name__ == "__main__":
    main()
