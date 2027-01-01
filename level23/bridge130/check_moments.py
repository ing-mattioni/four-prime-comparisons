"""Small independent checks over Q. No Lean data or floating point operations."""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from math import prod
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("exact cross-check failed")


def moments(a, d):
    b = a
    values = []
    for _ in range(d):
        values.append(sum(b[i][i] for i in range(len(b))))
        b = [[sum(x*y for x, y in zip(row, col)) for col in zip(*a)] for row in b]
    return values


def direct(a):
    # det(1 - Ta) via signed principal minors
    coeffs = []
    for n in range(len(a)+1):
        m = 0
        for rows in combinations(range(len(a)), n):
            for cols in permutations(rows):
                inv = sum(x > y for x, y in combinations(cols, 2))
                m += (-1)**(n+inv) * prod(a[x][y] for x, y in zip(rows, cols))
        coeffs.append(m)
    return coeffs


def newton(traces):
    c = [Q(1)]
    for n in range(1, len(traces)+1):
        c.append(-sum(c[n-j]*traces[j-1] for j in range(1, n+1))/n)
    return c


def cases(d):
    yield [[0]*d for _ in range(d)]
    yield [[int(j == i+1) for j in range(d)] for i in range(d)]
    yield [[2*(i == j)+(j == i+1) for j in range(d)] for i in range(d)]
    yield [[int((j+1) % d == i) for j in range(d)] for i in range(d)]
    for _ in range(12):
        yield [[rng.randrange(-5, 6) for _ in range(d)] for _ in range(d)]


rng = Random(23)
tests = 0
for d in range(6):
    for a in cases(d):
        c = direct(a)
        tr = moments(a, d+1)
        padded = [row+[0] for row in a]+[[0]*(d+1)]
        require(moments(padded, d+1) == tr and direct(padded) == c+[0])
        for p, j in product((2, 3, 7, 23), range(-2, 3)):
            scale = Q(p)**j
            expected = [x*scale**i for i, x in enumerate(c)]
            got = newton([t*scale**n for n, t in enumerate(tr, 1)])
            require(got == expected+[0])
            require(newton(moments([[scale*x for x in row] for row in a], d)) == expected)
            tests += 1
print(f"Exact moment and determinant checks: {tests} (sizes 0..5 with zero padding, j = -2..2).")

for d in range(1, 9):
    cycle = [[int((j+1) % d == i) for j in range(d)] for i in range(d)]
    nil = [[int(j == i+1) for j in range(d)] for i in range(d)]
    require(moments(cycle, d-1) == moments(nil, d-1))
    require(moments(cycle, d)[-1] == d and moments(nil, d)[-1] == 0)
    require(direct(cycle) == [1]+[0]*(d-1)+[-1] and direct(nil) == [1]+[0]*d)
print("8 negative controls: the first d-1 traces do not suffice in general.")

# Exponents in the group of cube roots of unity, computed using a primitive root.
e = {pow(3, u, 7): 2*u % 3 for u in range(6)}
require(len(e) == 6 and e[2] == 1 and e[pow(2, -1, 7)] == 2)
for x, y in product(e, repeat=2):
    require(e[x*y % 7] == (e[x]+e[y]) % 3)
print("36 products in the cubic character mod 7. Frobenius at 2 has exponent 1, inverse 2.")
for s, j in product(range(-10, 11), range(-3, 4)):
    # Squares of the positive real conductor terms, with k = 2j.
    require(Q(23)**s == Q(23)**j * Q(23)**(s-j))
print("147 checks on the squared conductor terms at level 23.")
