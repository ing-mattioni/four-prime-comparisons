"""Esempi della guida 'Due primi, una cubica e una forma modulare'.

Uso: python3 esempi.py (Python 3.9 o successivo, sola libreria standard).
I controlli sono finiti. Per ogni risultato si calcolano i due membri
con procedure separate, senza importare codice dal progetto Lean.
"""

from math import cos, exp, isclose, isqrt, pi, prod, sqrt


def verifica(nome, ottenuto, atteso):
    if ottenuto != atteso:
        raise ArithmeticError(f"{nome} — ottenuto {ottenuto!r}, atteso {atteso!r}")


def resti(p):
    return [(x**3 - x - 1) % p for x in range(p)]


def radici(p):
    return [x for x, r in enumerate(resti(p)) if r == 0]


def pentagonali(m):
    """Coefficienti non nulli di C(q) fino a q^m."""
    c = {0: 1}
    k = 1
    while k * (3 * k - 1) // 2 <= m:
        for segno in (-1, 1):
            j = k * (3 * k + segno) // 2
            if j <= m:
                c[j] = (-1)**k
        k += 1
    return c


def coefficiente(n):
    """Espansione sparsa di q C(q) C(q^23) per un solo indice positivo."""
    c = pentagonali(n - 1)
    return sum(v * c.get(n - 1 - 23 * j, 0)
               for j, v in pentagonali((n - 1) // 23).items())


def prodotto_diretto(n):
    """Moltiplicazione troncata di tutti i fattori con esponente <= n."""
    a = [0, 1] + [0] * (n - 1)
    for j in range(1, n + 1):
        for d in (j, 23 * j):
            for k in range(n, d - 1, -1):
                a[k] -= a[k - d]
    return a


def rappresentazioni(a, n):
    """Si enumerano tutte le y con 23 y^2 <= 4 a n, poi le due scelte di X."""
    lim = isqrt(4 * a * n // 23)
    punti = set()
    for y in range(-lim, lim + 1):
        d = 4 * a * n - 23 * y * y
        t = isqrt(d)
        if t * t == d:
            for x0 in (-t, t):
                if (x0 - y) % (2 * a) == 0:
                    punti.add(((x0 - y) // (2 * a), y))
    return punti


def somma_divisori(n):
    return sum(coefficiente(d) for d in range(1, n + 1) if n % d == 0)


def g(u):
    """Valutazione numerica indipendente dei due lati del grafico di pagina 9."""
    t = exp(u)
    q = exp(-2 * pi * t / sqrt(23))
    return sqrt(t) * q * prod((1 - q**k) * (1 - q**(23*k)) for k in range(1, 512))


def main():
    verifica("resti modulo 13", resti(13), [12, 12, 5, 10, 7, 2, 1, 10, 9, 4, 1, 6, 12])
    verifica("resti modulo 5", resti(5), [4, 4, 0, 3, 4])
    a = prodotto_diretto(1357)
    for n in range(1, len(a)):
        verifica(f"espansione al grado {n}", coefficiente(n), a[n])
    print("Espansioni diretta e pentagonale concordi dall'indice 1 al 1357.")

    for p, attese in ((2, []), (3, []), (5, [2]), (13, []), (23, [3, 10]), (59, [4, 13, 42])):
        xs = radici(p)
        verifica(f"radici modulo {p}", xs, attese)
        verifica(f"coefficiente al primo {p}", a[p], len(xs) - 1)
        r1, r2 = (len(rappresentazioni(i, p)) for i in (1, 2))
        verifica(f"forme per {p}", r1 - r2, 2*a[p])
        print(f"p = {p:2}, radici {str(xs):>11}, (r1, r2) = {(r1,r2)}, a_p = {a[p]:2}")
    verifica("ellisse di 59", rappresentazioni(1, 59), {(5, 2), (-5, -2), (-7, 2), (7, -2)})
    verifica("ellisse di 13", rappresentazioni(2, 13), {(2, 1), (-2, -1)})

    verifica("u^2 = -3 modulo 13", (6**2 + 3) % 13, 0)
    verifica("A valutato in 6", (-4 * (9 - 3*6)) % 13, 10)
    verifica("cubi modulo 13", {x**3 % 13 for x in range(13)}, {0, 1, 5, 8, 12})
    x, y = 9, 17
    verifica("parte scalare del cubo", (x**3 - 9*x*y*y + 24) % 59, 0)
    verifica("coefficiente di u", (3*x*x*y - 3*y**3 - 12) % 59, 0)
    verifica("fattorizzazione modulo 23", [((t-3)*(t-10)**2) % 23 for t in range(23)], resti(23))
    print("Test cubici e fattorizzazione al primo ramificato verificati.")

    for p, riga in ((59, [1,2,3,4,5,6]), (5, [1,0,1,0,1,0]),
                    (2, [1,-1,0,1,-1,0]), (13, [1,-1,0,1,-1,0]), (23, [1]*6)):
        verifica(f"potenze di {p}", [coefficiente(p**k) for k in range(6)], riga)
    for n, valore in ((4, 0), (25, 1), (169, 0), (1357, 2), (320252, 0), (640504, 3)):
        verifica(f"coefficiente {n}", coefficiente(n), valore)
        print(f"a({n}) = {valore}")
    for n, valore in ((59, 3), (59**2, 6), (529, 3), (169, 0), (1357, 6)):
        verifica(f"somma sui divisori di {n}", somma_divisori(n), valore)
        print(f"Somma sui divisori di {n} = {valore}")
    for k in range(23):
        u = k / 10
        if not isclose(g(u), g(-u), rel_tol=1e-12, abs_tol=1e-15):
            raise ArithmeticError(f"simmetria del grafico per u = {u}")
    print("Profilo della forma eta, simmetria verificata in 23 confronti numerici.")
    for k in range(121):
        x = 2*pi*k / 120
        if not isclose(3+4*cos(x)+cos(2*x), 2*(1+cos(x))**2, abs_tol=4e-15):
            raise ArithmeticError(f"identità trigonometrica per x = {x}")
    print("Identità trigonometrica di pagina 11 controllata in 121 punti.")

    # Verifica dei fattori locali della zeta nelle quattro situazioni di pagina 6.
    # Per r = 1/p, s = 2 + it, si ha p^(-s) = r^2 exp(-it log p).
    def modulo_locale(p, gradi, s):
        return prod(1 / abs(1 - p**(-d*s)) for d in gradi)
    for p, gradi in ((13, (3,)), (5, (1, 2)), (59, (1, 1, 1)), (23, (1, 1))):
        for j in range(101):
            valori = [modulo_locale(p, gradi, 2 + 1j*i*j/10) for i in range(3)]
            if valori[0]**3 * valori[1]**4 * valori[2] < 1 - 1e-13:
                raise ArithmeticError(f"disuguaglianza locale per p = {p}, t = {j/10}")
    print("Disuguaglianza locale di pagina 11 controllata in 404 casi numerici.")
    print("Tutti i controlli finiti sono riusciti.")


if __name__ == "__main__":
    main()
