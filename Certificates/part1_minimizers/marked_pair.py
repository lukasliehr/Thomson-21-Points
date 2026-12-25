"""Exact polynomials in the chords r, s and the product t of a marked pair, Bernstein subdivision in integers, and
the inequality of AnalyticArguments/part1_minimizers.md, Section 3."""
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm


def check(ok, why):
    if not ok:
        raise ValueError(why)


# ---- one variable: coefficient lists, lowest power first -----------------------------------------
def legendre(d):
    P = [[F(1)], [F(0), F(1)]]
    for k in range(2, d + 1):
        a = [F(0)] + [F(2 * k - 1, k) * c for c in P[k - 1]]
        b = [F(k - 1, k) * c for c in P[k - 2]] + [F(0), F(0)]
        P.append([a[i] - b[i] for i in range(k + 1)])
    return P[:d + 1]


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(n)]


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def compose(p, g):
    out = [F(0)]
    for c in reversed(p):
        out = padd(pmul(out, g), [c])
    return out


def nonnegative(p, a, b, depth=40):
    """Proves p >= 0 on [a, b] by subdivision in the Bernstein basis."""
    n = len(p) - 1
    q = compose(p, [a, b - a])
    q += [F(0)] * (n + 1 - len(q))
    stack = [([sum(F(comb(i, j), comb(n, j)) * q[j] for j in range(i + 1)) for i in range(n + 1)], 0)]
    while stack:
        c, level = stack.pop()
        if min(c) >= 0:
            continue
        check(c[0] >= 0 and c[-1] >= 0 and level < depth, 'a polynomial in one variable is not nonnegative')
        left, right = [], []
        while c:
            left.append(c[0])
            right.append(c[-1])
            c = [(x + y) / 2 for x, y in zip(c, c[1:])]
        stack += [(left, level + 1), (right[::-1], level + 1)]


def minorant(h, extra=F(0), end=F(2)):
    """g + extra <= f on the products 1 - r^2/2 with chords 0 < r <= end, for g = sum h_l P_l with h_l >= 0 for l >= 1."""
    check(all(k >= 0 for k in h[1:]), 'signs')
    g = [extra]
    for a, m in zip(h, legendre(len(h) - 1)):
        g = padd(g, [a * v for v in m])
    nonnegative(padd([F(1)], [F(0)] + [-v for v in compose(g, [1, 0, F(-1, 2)])]), F(0), end)  # 1 - r g(1 - r^2/2)


# ---- three variables r, s, t -----------------------------------------------------------------------
class P(dict):
    def __init__(self, a):
        super().__init__(a if isinstance(a, dict) else {(0, 0, 0): F(a)})

    def __add__(a, b):
        c = P(a)
        for k, v in P(b).items():
            c[k] = c.get(k, 0) + v
            if c[k] == 0:
                del c[k]
        return c

    def __mul__(a, b):
        if not isinstance(b, P):
            return P({k: v * b for k, v in a.items()})
        c = {}
        for (i, j, k), v in a.items():
            for (p, q, r), w in b.items():
                c[i + p, j + q, k + r] = c.get((i + p, j + q, k + r), 0) + v * w
        return P({k: v for k, v in c.items() if v})

    __radd__ = __add__
    __rmul__ = __mul__

    def __sub__(a, b):
        return a + (-1 * b)

    def __rsub__(a, b):
        return b + (-1 * a)


r, s, t = (P({e: F(1)}) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
u, v = 1 - F(1, 2) * r * r, 1 - F(1, 2) * s * s


def powers(z, n):
    out = [P(1)]
    for _ in range(n):
        out.append(out[-1] * z)
    return out


def squares(h, weights, step):
    """The function L_z and the cost C for the weights {'l,k': w}. step 2: even k only, the factor of the mode is
    p^(l/2) q^(k/2). step 1: all k, the factor is p^((l - k mod 2)/2) q^(k/2)."""
    d, leg = len(h) - 1, legendre(len(h) - 1)
    A, B = powers(F(1, 2) * (u + v), d), powers(F(1, 2) * (u - v), d)
    p, q = powers(F(1, 2) * (1 + t), d), powers(F(1, 2) * (1 - t), d)
    G = powers(p[1] * q[1] - q[1] * A[2] - p[1] * B[2], d // 2)
    # Real part of the k-th power, multiplied by p^floor(k/2) q^(k/2).
    angle = {k: sum((-1)**i * comb(k, 2 * i) * B[k - 2 * i] * p[k // 2 - i] * G[i] for i in range(k // 2 + 1))
             for k in range(0, d + 1, step)}
    L, C = P(0), P(0)
    for name, w in weights.items():
        l, k = map(int, name.split(','))
        check(name == f'{l},{k}' and 1 <= l <= d and 0 <= k <= l and k % step == 0 and h[l] > 0, 'mode')
        derivative = sum(leg[l][i] * F(factorial(i), factorial(i - k)) * A[i - k] * p[(l - i) // 2]
                         for i in range(k, l + 1) if leg[l][i] != 0)
        L += w * derivative * angle[k]
        C += w * w * F(factorial(l + k), (1 + (k > 0)) * factorial(l - k)) / (2 * h[l]) * p[l - k % 2] * q[k]
    return L, C


def taylor(T):
    """The cubic Taylor polynomial of f at T, a lower bound for t >= T, with a scale rounded down."""
    f0 = F(isqrt(int(10**28 / (2 - 2 * T))), 10**14)
    z = powers((t - T) * F(1, 1 - T), 3)
    return f0 * sum(F(comb(2 * k, k), 4**k) * z[k] for k in range(4))


def bernstein(n, lo, hi):
    """Rows convert monomials to Bernstein coefficients on [lo, hi], scaled by a positive integer."""
    den = lcm(lo.denominator, hi.denominator)
    a, b, d = int(den * lo), int(den * (hi - lo)), factorial(n)
    return [[den**(n - j) * sum(comb(j, k) * a**(j - k) * b**k * comb(i, k) * (d // comb(n, k)) for k in range(1 + min(i, j)))
             for j in range(n + 1)] for i in range(n + 1)]


def layers(poly, T, TOP, box_r, box_s):
    """The coefficients of the Bernstein polynomials in t on [T, TOP], as integer Bernstein matrices in r and s."""
    n, m, d = [max(e[k] for e in poly) for k in range(3)]
    check(n == m, 'degrees')
    l = lcm(*(x.denominator for x in poly.values()))
    q = [[[0] * (n + 1) for _ in range(n + 1)] for _ in range(d + 1)]
    for (i, j, k), x in poly.items():
        q[k][i][j] = x.numerator * (l // x.denominator)
    x, y, z = bernstein(n, *box_r), bernstein(n, *box_s), bernstein(d, T, TOP)

    def transform(A, M):
        return [[sum(a * b for a, b in zip(row, col) if a and b) for row in M] for col in zip(*A)]
    q = [transform(transform(a, x), y) for a in q]
    for row in z:
        yield [[sum(q[k][i][j] * a for k, a in enumerate(row)) for j in range(n + 1)] for i in range(n + 1)]


def split(row):
    """The coefficients on both halves, multiplied by a common power of two."""
    n = len(row)
    a, b = [], []
    for k in range(n):
        a.append(row[0] << (n - 1 - k))
        b.append(row[-1] << (n - 1 - k))
        row = [x + y for x, y in zip(row, row[1:])]
    return a, b[::-1]
