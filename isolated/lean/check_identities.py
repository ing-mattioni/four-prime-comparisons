"""Independent check of every generated identity by integer convolution.

No Lean, SymPy, radix encoding, interpolation table or recurrence is used.
The trace comes directly from the binomial formula for the Chebyshev polynomial.
The script is optional and uses only the Python standard library.
"""
from pathlib import Path
from itertools import zip_longest
from math import comb
from ast import literal_eval
import re


def plus(*terms):
    return [sum(col) for col in zip_longest(*terms, fillvalue=0)]


def times(*terms):
    product = [1]
    for poly in terms:
        out = [0] * (len(product) + len(poly) - 1)
        for j, b in enumerate(poly):
            for i, a in enumerate(product):
                out[i + j] += a * b
        product = out
    return product


def eval_at(p, x):
    acc = [0]
    for a in reversed(p):
        acc = plus([a], times(acc, x))
    return acc


def polynomial_pair(m):
    # Q(t) with p_m(x) = x^e Q(x^2).
    q = [(-1)**j * comb(m-j, j) for j in reversed(range(m//2 + 1))]
    nodes = (1, 4) if m % 2 else (0, 1, 4)
    h = [0]  # 12 times the unique interpolant.
    for a in nodes:
        basis = times(*([-b, 1] for b in nodes if b != a))
        factor, rem = divmod(12 * eval_at(q, [a])[0], eval_at(basis, [a])[0])
        if rem:
            raise ValueError(f"Interpolation scale failed at degree {m}")
        h = plus(h, times([factor], basis))
    t = [0, 1]
    g = times([-2, 1], [-2, 1])
    y = times(t if m % 2 else [1], h, h)
    hg = eval_at(h, g)
    z = times(g if m % 2 else [1], hg, hg)
    return (plus(times([12], q), times([-1], h)),
            plus(times([4, -1], y, y), times([-576], y), times([144], t, z)))


def unpack(s):
    return [a-b for a, b in literal_eval(s)]


def check():
    source = Path(__file__).resolve().parent / "Isolated"
    pattern = re.compile(r"private def w(\d+) : Cert := ⟨\d+, (\d+),\s*(\[.*?\]),\s*(\[.*?\])⟩")
    expected = set(range(17, 66, 2)) | set(range(18, 257, 2))
    node_product = times([0, 1], [-1, 1], [-4, 1])
    seen = set()
    for path in sorted(source.glob("Finite*.lean")):
        for index, n, a, b in pattern.findall(path.read_text(encoding="utf-8")):
            m = int(index)
            if int(n) <= 0 or m in seen or m not in expected:
                raise ValueError(f"Invalid record for degree {m}")
            f, g = polynomial_pair(m)
            delta = plus(times(unpack(a), f), times(unpack(b), g),
                         times([-int(n)], node_product, node_product))
            if any(delta):
                raise ValueError(f"Nonzero coefficient in identity for degree {m}")
            seen.add(m)
    if seen != expected:
        raise ValueError(f"Missing degrees: {sorted(expected - seen)}")
    print(f"PASS: {len(seen)} exact coefficientwise checks. "
          f"Odd {sum(m%2 for m in seen)}, even {sum(1-m%2 for m in seen)}.")


if __name__ == "__main__":
    check()
