"""Reproduce the two character sums in the level-25 comparison (Python 3).

Run python3 trace25.py for the certificate or give any good primes as arguments.
The geometric and modular computations are independent.
"""
from math import isqrt
from sys import argv


def row(p):
    if p <= 2 or p == 5 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError(f"{p} is not a prime away from 2 and 5")
    chi = [-1] * p
    for i in range(1, p):
        chi[i * i % p] = 1
    chi[0] = 0

    # Both families have split multiplicative reduction at infinity.
    total = common = 1
    for t in range(p):
        a = -sum(chi[(4*x**3 + (1-6*t+t*t)*x*x
                      + (2*t*t-2*t)*x + t*t) % p] for x in range(p))
        b = -sum(chi[(x * (x*x + (16*t*t-24*t-2)*x
                           + (8*t+1)**3)) % p] for x in range(p))
        total += a*b
        if t == 0 or (t*t - 11*t - 1) % p == 0:
            assert abs(a) == abs(b) == 1
            common += a*b
    return p, total, common, -total-p*common


def eta(c, n):
    """F_c as formal q-series truncated after degree n."""
    coeff = [0] * (n + 1)
    if c + 1 <= n:
        coeff[c + 1] = 1
    for step, exponent in ((1, 4-c), (5, 4), (25, c)):
        for _ in range(exponent):
            for d in range(step, n+1, step):
                for i in range(n, d-1, -1):
                    coeff[i] -= coeff[i-d]
    return coeff


def verify_modular_form(n):
    from itertools import permutations
    # The five F_c have distinct leading terms q^(c+1).
    basis = [eta(c, n) for c in range(5)]
    T = [[-4, 1, 0, 0, 0], [0, 4, -2, 1, 0], [0, 10, -4, 2, 0],
         [0, 25, -10, 4, 0], [0, 0, 0, 5, -4]]
    for j in range(5):
        for i in range(1, 6):
            expected = basis[j][2*i] + (8*basis[j][i//2] if i % 2 == 0 else 0)
            assert expected == sum(T[k][j] * basis[k][i] for k in range(5))
    # Verify the degree-five characteristic polynomial at six arguments.
    for z in range(6):
        determinant = 0
        for perm in permutations(range(5)):
            prod = 1
            for i, j in enumerate(perm):
                prod *= (z if i == j else 0) - T[i][j]
                prod *= (-1)**sum(h > j for h in perm[:i])
            determinant += prod
        assert determinant == (z-4)*(z-1)*(z+1)*(z+4)**2
    v = [1, 3, 0, -15, -25]
    assert [sum(a*b for a, b in zip(line, v)) for line in T] == [-x for x in v]
    f = [sum(a*b for a, b in zip(coef, v)) for coef in zip(*basis)]
    assert f[:14] == [0, 1, -1, -7, -7, 0, 7, -6, 15, 22, 0, -43, 49, 28]
    return f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are enabled.")
    results = [row(p) for p in (list(map(int, argv[1:])) or (3, 7, 11, 13))]
    coefficients = verify_modular_form(max(13, *(r[0] for r in results)))
    print("p,total,common,trace,a_p")
    for result in results:
        p, total, common, trace = result
        assert common == 3 + (1 if p % 5 in (1, 4) else -1)
        assert trace == coefficients[p]
        print(*result, coefficients[p], sep=",")
