"""Finite numerical checks of the completed L-function, using Python 3.9+.

Both halves of the integral are sampled independently in u = log(t).
The product and quadrature never invoke inversion or the functional equation.
All truncations and tolerance tests below are numerical checks, not interval
certificates or inputs to the Lean proofs.
"""
import cmath
from math import exp, expm1, factorial, fsum, isclose, pi, prod, sqrt

from check_primes import eta


RATE = 2 * pi / sqrt(23)
LIMIT = 4
PANELS = 256
FACTORS = 2048
TERMS = 32768
TOL = 1e-11


def profile(t):
    """F(it/sqrt(23)) = q times the two Euler products."""
    d = RATE * t
    # For |log(t)| <= 4, d >= 0.02399. The sum of omitted q-powers
    # in both products is <= 2 exp(-(FACTORS+1)d)/(1-exp(-d)) < 5e-20.
    return exp(-d) * prod((-expm1(-j * d)) * (-expm1(-23 * j * d))
                          for j in range(1, FACTORS + 1))


def grid():
    """Trapezoid nodes covering [exp(-4), exp(4)] in the t variable."""
    h = 2 * LIMIT / PANELS
    return [(u, profile(exp(u))) for u in (j * h - LIMIT for j in range(PANELS + 1))]


def mellin(nodes, s):
    """Approximate the integral of exp(s*u) F(i exp(u)/sqrt(23)) du."""
    # For -5 <= Re(s) <= 6, the exact upper tail is bounded by the
    # integral of exp(6*u - RATE*exp(u)) from u=4. Its tangent bound
    # exp(24 - RATE*exp(4))/(RATE*exp(4) - 6) is below 1e-21. Inversion
    # gives the same estimate for the omitted lower tail. Neither tail
    # is used to evaluate a sample. Grid doubling tests discretization.
    h = 2 * LIMIT / (len(nodes) - 1)
    terms = [v * cmath.exp(s * u) for u, v in nodes]
    terms[0] *= 0.5
    terms[-1] *= 0.5
    return h * complex(fsum(z.real for z in terms), fsum(z.imag for z in terms))


def compare(label, left, right):
    if not cmath.isclose(left, right, rel_tol=0.0, abs_tol=TOL):
        raise ArithmeticError((label, left, right))


def main():
    # Test the inversion with relative tolerance even for small values.
    for j in range(1, 33):
        t = exp(j / 8)
        x, y = profile(1 / t), t * profile(t)
        if not (x > 0 and y > 0 and isclose(x, y, rel_tol=TOL, abs_tol=0.0)):
            raise ArithmeticError(("inversion", t, x, y))
    nodes = grid()
    samples = (0, 1.5, 5, 6, 0.5 + 3j, 2.25 + 1.25j, -1.5 + 2.25j, -2 + 5j)
    for s in samples:
        for z in (s, 1 - s):
            compare(("mesh refinement", z), mellin(nodes, z), mellin(nodes[::2], z))
        compare(("functional equation", s), mellin(nodes, s), mellin(nodes, 1 - s))

    # Check every displayed decimal in the preprint's table.
    table = (
        (0, 0.281199574),
        (5, 5.998801406),
        (6, 23.326605341),
        (2.25 + 1.25j, 0.264062760 + 0.235848917j),
        (-2 + 5j, 0.007313992 + 0.027981659j),
    )
    for s, expected in table:
        for z in (s, 1 - s):
            value = mellin(nodes, z)
            if complex(round(value.real, 9), round(value.imag, 9)) != expected:
                raise ArithmeticError(("preprint value", z, value, expected))

    # Obtain coefficients independently, via Euler's pentagonal expansion.
    a = eta(TERMS)
    for k in (5, 6):
        prefactor = factorial(k - 1) / RATE**k
        # The elementary bound |a_n| <= tau(n) <= n controls this tail.
        tail = prefactor / ((k - 2) * TERMS**(k - 2))
        if tail >= TOL / 100:
            raise ArithmeticError(("Dirichlet tail bound", k, tail))
        series = fsum(a[n] / n**k for n in range(1, TERMS + 1))
        compare(("Dirichlet series", k), mellin(nodes, k), prefactor * series)

    print(f"Fricke inversion passed at 32 points with relative tolerance {TOL:g}.")
    print(f"Direct eta products with {FACTORS} factors per product.")
    print(f"Mellin quadrature on [-{LIMIT}, {LIMIT}] in log(t) with {PANELS // 2} and {PANELS} panels.")
    print(f"Mesh refinement passed at {2 * len(samples)} arguments.")
    print(f"Functional equation passed for {len(samples)} pairs, including 4 complex pairs.")
    print(f"Both sides of all {len(table)} preprint rows agreed to nine decimal places.")
    print(f"Completed Dirichlet series through n = {TERMS} agreed at s = 5 and 6.")
    print(f"Absolute tolerance for all Mellin comparisons: {TOL:g}.")


if __name__ == "__main__":
    main()
