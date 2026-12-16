"""Small harmonic witnesses with ordered anchors, checked over boxes by integers."""

from fractions import Fraction as F
from math import comb, factorial, lcm, isqrt
from pathlib import Path
import sys
import json

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "separation"))
from kernel import P, powers, bernmatrix, split, check, sep

U = F(167641622410, 10**9)
CAP = F(7915, 10000)
END = F(6457, 10000)


def polynomial(cert, T, m, x0):
    """Two-variable one-point lower estimates, with t as a third variable."""
    h = cert["h"]
    c, e = cert["c"]
    d = len(h) - 1
    check(c >= 0 and e >= 0 and all(k >= 0 for k in h[1:]), "signs")
    leg = sep.legendre(d)
    f = [F(0)]
    for a, z in zip(h, leg):
        f = sep.padd(f, [a * v for v in z])
    poly = sep.padd([F(1)], [F(0)] + [-v for v in sep.compose(f, [1, 0, F(-1, 2)])])
    good, pieces, _, _ = sep.prove_nonneg(poly, F(0), F(2), False)
    check(good, "univariate minorant")
    print(f"Degree {d} minorant, {pieces} pieces.", flush=True)

    r = P({(1, 0, 0): F(1)})
    s = P({(0, 1, 0): F(1)})
    t = P({(0, 0, 1): F(1)})
    a = 1 - F(1, 2) * r * r
    b = 1 - F(1, 2) * s * s
    A = powers(F(1, 2) * (a + b), d)
    B = powers(F(1, 2) * (a - b), d)
    p = powers(F(1, 2) * (1 + t), d)
    q = powers(F(1, 2) * (1 - t), d)
    D = powers(p[1] * q[1] - q[1] * A[2] - p[1] * B[2], d // 2)

    # Real part scaled by p^floor(j/2) q^(j/2), including odd j.
    angle = {}
    for j in range(d + 1):
        angle[j] = sum(
            (-1) ** k * comb(j, 2 * k) * B[j - 2 * k] * p[j // 2 - k] * D[k]
            for k in range(j // 2 + 1)
        )
    L = P(0)
    cost = P(0)
    for lj, w in cert["ws"].items():
        l, j = map(int, lj.split(","))
        check(lj == f"{l},{j}" and 1 <= l <= d and 0 <= j <= l and h[l] > 0, "mode")
        deriv = sum(
            leg[l][i] * F(factorial(i), factorial(i - j)) * A[i - j] * p[(l - i) // 2]
            for i in range(j, l + 1)
            if leg[l][i] != 0
        )
        L += w * deriv * angle[j]
        norm = F(factorial(l + j), (1 + (j > 0)) * factorial(l - j))
        cost += w * w * norm / (2 * h[l]) * p[l - j % 2] * q[j]

    scale = 10**14
    f0 = F(isqrt(int(scale**2 / (2 - 2 * T))), scale)
    z = powers((t - T) * F(1, 1 - T), 3)
    lower = f0 * sum(F(comb(2 * k, k), 4**k) * z[k] for k in range(len(z)))
    base = (
        (1 + (c + e) * F(1, 2) * (1 + t)) * lower
        + 171 * h[0]
        - F(19, 2) * sum(h[1:])
        - U
        - cost
    )
    R = r * r * r
    S = s * s * s
    part = R * S * L + r * r * S + s * s * R + c * (b - t * a) * S + e * (a - t * b) * R
    beta = cert["beta"] + cert.get("rise", F(0)) * (t - T)
    lam = cert["s"]
    check(lam >= 0, "slope")
    return R * S * (base + m * beta) + (19 - m) * part, part - R * S * (
        beta + lam * (a - x0)
    )


def layers(poly, T, xhi, yhi):
    n, m, d = [max(e[k] for e in poly) for k in range(3)]
    check(n == m and 0 < END and END * END <= 2 - 2 * CAP, "chord box")
    l = lcm(*(x.denominator for x in poly.values()))
    q = [[[0] * (n + 1) for _ in range(n + 1)] for _ in range(d + 1)]
    for (i, j, k), v in poly.items():
        q[k][i][j] = v.numerator * (l // v.denominator)
    x = bernmatrix(n, END, xhi)
    y = bernmatrix(n, END, yhi)
    t = bernmatrix(d, T, CAP)

    def transform(A, M):
        return [
            [sum(a * b for a, b in zip(row, col) if a and b) for row in M]
            for col in zip(*A)
        ]

    q = [transform(transform(a, x), y) for a in q]
    for row in t:
        yield [
            [sum(q[k][i][j] * a for k, a in enumerate(row)) for j in range(n + 1)]
            for i in range(n + 1)
        ]


def positive(q, lo, hi, bot, top, depth=0):
    # Rows are the r coordinate, columns are s. On actual pairs
    # |x-y| <= |X-Y| <= 4/5. This condition is independent of t.
    if bot * bot - hi * hi > F(8, 5) or lo * lo - top * top > F(8, 5):
        return 0
    if all(min(row) > 0 for row in q):
        return 1
    check(depth < 36, "unproved layer")
    a, b = zip(*(split(row) for row in q))
    # transpose after splitting on the column variable
    mid = (bot + top) / 2
    return positive(list(zip(*a)), bot, mid, lo, hi, depth + 1) + positive(
        list(zip(*b)), mid, top, lo, hi, depth + 1
    )


def one(name, T, m, low, x0, y0):
    check(2 - 2 * T <= F(16, 25), "uniform cut")
    cert = json.loads((here / f"{name}.json").read_text(), parse_float=F)
    check(cert["t"] == T and cert["m"] == m and cert["lo"] == x0, "case labels")
    print(name, flush=True)
    a, b = polynomial(cert, T, m, x0)
    endpoint = json.loads((here / f"{name}_hi.json").read_text(), parse_float=F)
    check(endpoint["m"] == m and endpoint["lo"] == x0 and endpoint["t"] == CAP,
          "upper endpoint labels")
    aa, bb = polynomial(endpoint, T, m, x0)
    t = P({(0,0,1):F(1)})
    a = (CAP-t)*a + (t-T)*aa
    b = (CAP-t)*b + (t-T)*bb

    def chord(y):
        return F(isqrt(int(10**14 * (2 - 2 * y))) + 1, 10**7)

    for z, hi, hj in [(a, F(2), F(2)), (b, chord(low), chord(y0))]:
        nums = []
        for i, k in enumerate(layers(z, T, hi, hj)):
            try:
                nums.append(positive(k, END, hi, END, hj))
            except ValueError:
                print("failed layer", i, hi, hj, flush=True)
                raise
        print(f"{len(nums)} Bernstein layers and {sum(nums)} rectangles.", flush=True)


def verify(name):
    cert = json.loads((here / f"{name}.json").read_text(), parse_float=F)
    assert cert['m'] == 1
    assert (cert["t"], cert["lo"], cert["ylo"]) == (F(".786"),F(".779"),F(".44"))
    assert -1 < cert['ylo'] < cert['lo'] < cert['t'] <= CAP
    one(name, cert['t'], 1, cert['lo'], cert['lo'], cert['ylo'])
    print("PASS excluded triple products >=", cert['t'], cert['lo'], cert['ylo'])

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for path in sys.argv[1:]:
        verify(path)
