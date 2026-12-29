"""Finite check of the coefficient formula using the utilities in check_primes.py."""
from collections import Counter
from sys import argv
from check_primes import count, eta, primes


def local(r, k):
    if r == 3:
        return k + 1
    if r == 2:
        return 1
    if r == 1:
        return 1 - k % 2
    return (1, -1, 0)[k % 3]


def main(n):
    if n < 1:
        raise ValueError('bound must be positive')
    a = eta(n)
    b = [1] * (n + 1)
    nprimes = powers = 0
    for p in primes(n):
        r = count(p)
        nprimes += 1
        q, k = p, 1
        while q <= n:
            powers += 1
            v = local(r, k)
            for m in range(1, n // q + 1):
                if m % p:
                    b[m * q] *= v
            q, k = p * q, k + 1
    for i in range(1, n + 1):
        if a[i] != b[i]:
            raise ArithmeticError((i, a[i], b[i]))
    print(f'Checked all {n} positive indices including {nprimes} primes and {powers - nprimes} higher prime powers.')
    print('No discrepancies between the eta expansion and the product from cubic root counts.')
    print('Coefficient frequencies:', sorted(Counter(a[1:]).items()))


if __name__ == '__main__':
    main(int(argv[1]) if len(argv) > 1 else 10**6)
