"""Esempi numerici della guida v1.30.0. Richiede solo Python 3."""
from fractions import Fraction


def f(m, x):
    return x**3 - x - m


def roots(m, n):
    return [x for x in range(n) if f(m, x) % n == 0]


def eta23(n):
    """Troncamento esatto di q prod (1-q^i)(1-q^(23i)) modulo q^(n+1)."""
    coeff = [0, 1] + [0] * (n - 1)
    for step in (1, 23):
        for i in range(step, n + 1, step):
            for j in range(n, i - 1, -1):
                coeff[j] -= coeff[j - i]
    return coeff


def main():
    a = eta23(59)
    for p, expected in [(11, [6]), (13, []), (59, [4, 13, 42]), (23, [3, 10])]:
        assert roots(1, p) == expected
        assert a[p] == len(expected) - 1
        print(f"m=1  p={p}  radici={expected}  a_p={a[p]}")
    sq = sorted({x*x % 11 for x in range(11)})
    assert sq == [0, 1, 3, 4, 5, 9]
    print("Quadrati modulo 11", sq)
    for m, c, b, d, z in [(115, -2, 4, -2951, []), (127, 2, 7, -3599, [4, 5])]:
        assert all((f(m, x) - (x-c)**2*(x-b)) % 11 == 0 for x in range(11))
        assert set(roots(m, 11)) == {c % 11, b}
        assert 4 - 27*m*m == 11**2*d
        assert all(d % (i*i) for i in range(2, abs(d)+1))
        assert d % 11 in ([8] if m == 115 else [9])
        chi = 1 if d % 11 in sq else -1
        ap = 1 + chi
        # Ideali di norma 11 nel campo quadratico. Si riduce modulo 11
        # il polinomio minimo della base (1+sqrt(D))/2.
        assert d % 4 == 1
        assert sum((x*x-x+(1-d)//4) % 11 == 0 for x in range(11)) == ap
        a121 = ap**2 - chi
        assert all(f(m, c+11*y) == 121*(-1 + y + 3*c*y*y + 11*y**3) for y in range(121))
        checks = [y for y in range(11) if f(m, c+11*y) % 1331 == 0]
        assert checks == z
        assert (3*b**2-1) % 11 == 3
        assert len(roots(m, 121)) == 12
        assert len(roots(m, 1331)) == 1 + 11*len(z)
        assert (ap, a121) == ((0, 1) if m == 115 else (2, 3))
        print(f"m={m}  radici mod 11={roots(m,11)}  D={d}  D mod 11={d%11}  a_11={ap}  a_121={a121}")
        print(f"  y mod 11={z}  radici mod 121={len(roots(m,121))}  radici mod 1331={len(roots(m,1331))}")
    assert f(127,46) == 73*1331
    for eigenvalues, det_expected in [([1,-1], -1), ([1,1], 1), ([0,0], 0)]:
        t1 = sum(eigenvalues)
        t2 = sum(x*x for x in eigenvalues)
        assert Fraction(t1*t1-t2, 2) == det_expected
    print("Tutti i controlli superati.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Avviare senza -O")
    main()
