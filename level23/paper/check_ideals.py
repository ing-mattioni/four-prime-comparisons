"""Count ideals by testing lattices for stability under multiplication by alpha.

In the basis (1, alpha, alpha^2) of the ring of integers, with alpha^3 = alpha + 1,
multiplication by alpha sends (x,y,z) to (z,x+z,y). Every index-n sublattice
has a unique triangular Hermite basis (a,0,0), (u,b,0), (v,w,c), where
a,b,c > 0, abc = n, 0 <= u,v < a and 0 <= w < b. Since alpha generates the
ring, stability of these three vectors is necessary and sufficient for an ideal.

The check uses no root counts, local Euler factors or Hecke recurrence.
"""
from sys import argv


def eta_coefficients(limit):
    """Expand q times the product of (1-q^j)(1-q^(23j)) modulo q^(limit+1)."""
    coeff = [0] * (limit + 1)
    coeff[1] = 1
    for step in (1, 23):
        for j in range(step, limit + 1, step):
            for i in range(limit, j - 1, -1):
                coeff[i] -= coeff[i - j]
    return coeff


def count_ideals(n):
    lattices = ideals = 0
    for a in range(1, n + 1):
        if n % a:
            continue
        for b in range(1, n // a + 1):
            if (n // a) % b:
                continue
            c = n // (a * b)
            lattices += a * a * b
            for u in range(a):
                # The image (0,a,0) of the first vector uses only the first two.
                if a % b or (a // b * u) % a:
                    continue
                for w in range(b):
                    for v in range(a):
                        # Test the images of the other two by triangular substitution.
                        for x, y, z in ((0, u, b), (c, v + c, w)):
                            k, r = divmod(z, c)
                            if r:
                                break
                            j, r = divmod(y - k * w, b)
                            if r or (x - k * v - j * u) % a:
                                break
                        else:
                            ideals += 1
    return lattices, ideals


def main(bound):
    if bound < 1:
        raise ValueError("bound must be positive")
    limit = max(bound, 23**2)
    coeff = eta_coefficients(limit)
    divisor_sum = [0] * (limit + 1)
    tau = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            divisor_sum[n] += coeff[d]
            tau[n] += 1
    for n in range(1, limit + 1):
        if abs(coeff[n]) > tau[n]:
            raise ArithmeticError(("divisor bound", n, coeff[n], tau[n]))
    total = 0
    counts = {}
    for n in sorted(set(range(1, bound + 1)) | {23**2}):
        lattices, ideals = count_ideals(n)
        total += lattices
        counts[n] = ideals
        if ideals != divisor_sum[n]:
            raise ArithmeticError(("ideal count", n, ideals, divisor_sum[n]))
    extra = " and 529" if bound < 529 else ""
    print(f"Checked ideals of every norm from 1 to {bound}{extra}.")
    print(f"Hermite lattices covered: {total}. Ideals found: {sum(counts.values())}.")
    print("Selected (norm, count) pairs:", [(n, counts[n]) for n in
          (1, 2, 4, 5, 8, 23, 59, 115, 177, 529) if n in counts])
    print("Every ideal count agrees with the divisor sum of the eta coefficients.")
    print(f"Verified |a_n| <= tau(n) for every n from 1 to {limit}.")


if __name__ == "__main__":
    main(int(argv[1]) if len(argv) > 1 else 200)
