"""Lower bounds for the energy as sums over triples, with rational numbers.
AnalyticArguments/part1_minimizers.md, Sections 2 and 6. Used by counts.py, caps.py and power_sum.py. A polynomial
inequality on the possible products of a triple is an inequality on the part of a cube where the Gram determinant is >= 0.

All certificates consist of integers in units of 2^-scale:
    matrices A with the positive semidefinite forms A A^T, for the rooted forms and for functions of classes
    zonal    square roots of the coefficients of the Legendre polynomials P_1, P_2, ...
    st, lin  Chebyshev coefficients of the multipliers of the forces, and of functions that move costs between triples
    approx   polynomials for f and f' on an interval of the products, with their errors
    linear   the four numbers alpha, beta, gamma, delta, constant the bound for a triple"""
import json
import math
import subprocess
from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

import marked_pair

if not __debug__:
    raise RuntimeError('Assertions required')
here = Path(__file__).resolve().parent
X, Y, Z = fmpq_mpoly_ctx.get(['X', 'Y', 'Z']).gens()
one = X * 0 + 1
N = 21
U = Q(167641622410, 10**9)


# ---- polynomials --------------------------------------------------------------------------------
def rational(x):
    x = Fraction(x)
    return Q(x.numerator, x.denominator)


def cheb(t, n):
    """T_0, ..., T_n"""
    r = [one, t]
    while len(r) <= n:
        r.append(2 * t * r[-1] - r[-2])
    return r


def legendre(t, n):
    p = [one, t]
    for k in range(2, n + 1):
        p.append(((2 * k - 1) * t * p[-1] - (k - 1) * p[-2]) * Q(1, k))
    return p


def series(x, c):
    """The sum of c_k T_k(x)."""
    return sum(a * b for a, b in zip(c, cheb(x, len(c) - 1)))


def gram(A, unit):
    """A A^T for a square matrix of integers in units of 1/unit."""
    assert all(len(r) == len(A) for r in A)
    return [[Q(sum(x * y for x, y in zip(r, s)), unit**2) for r in A] for s in A]


def determinant(u, v, w):
    return 1 + 2 * u * v * w - u * u - v * v - w * w


def tensor(p, degree):
    """The Bernstein coefficients of p on [0,1]^3 as integers, and their common denominator."""
    raw = p.to_dict()
    den = lcm(*(int(z.denominator) for z in raw.values()))
    v = {tuple(map(int, k)): int(y.numerator) * (den // int(y.denominator)) for k, y in raw.items()}
    for n in degree:
        D = lcm(*(comb(n, k) for k in range(n + 1)))
        A = [[D * comb(i, j) // comb(n, j) for i in range(n + 1)] for j in range(n + 1)]
        den *= D
        columns = {}
        for (i, j, k), value in v.items():
            columns.setdefault((j, k), []).append((i, value))
        v = {}
        for (j, k), a in columns.items():
            out = [0] * (n + 1)
            for i, y in a:
                for h in range(i, n + 1):
                    out[h] += A[i][h] * y
            v.update({(j, k, h): y for h, y in enumerate(out) if y})
    return [v.get(ijk, 0) for ijk in product(*(range(n + 1) for n in degree))], den


def loss(P, D):
    """A number l >= 0 with P >= -l on the part of [0,1]^3 where D >= 0, and the number of boxes of the proof. The
    coefficients of P are rounded down, those of D up. bernstein.cpp subdivides the cube."""
    degree = [max(int(p), int(d)) for p, d in zip(P.degrees(), D.degrees())]
    (A, da), (G, dg) = tensor(P, degree), tensor(D, degree)
    e = 46
    while max(map(abs, A)) * (1 << e) > (1 << 60) * da:
        e -= 1
    assert e > 26
    data = [n + 1 for n in degree] + [(x << e) // da for x in A] + [-((-x << 46) // dg) for x in G]
    assert max(map(abs, data)) < 1 << 61
    run = subprocess.run(here / 'build/bernstein', input=' '.join(map(str, data)), text=True, check=True, capture_output=True)
    value, boxes = map(int, run.stdout.split())
    assert value >= 0 and boxes > 0
    return Q(value, 1 << e), boxes


def nonnegative(p, lo, hi):
    """Proves p >= 0 on [lo, hi] for a polynomial in X."""
    a = p.to_dict()
    assert a and all(i[1] == i[2] == 0 for i in a)
    c = [Fraction(0)] * (max(int(i[0]) for i in a) + 1)
    for i, v in a.items():
        c[int(i[0])] = Fraction(int(v.numerator), int(v.denominator))
    marked_pair.nonnegative(c, lo, hi)


def root(x, up):
    """A rational bound for the square root of x."""
    d = 2**40
    return Fraction(math.isqrt(int(x.numerator) * d * d // int(x.denominator)) + int(up), d)


def read(name):
    return json.loads((here / 'certificates' / (name + '.json')).read_text())


# ---- all points equal: the classes are the numbers of contacts in a triple ------------------------
class OneClass:
    """Products are divided into [-1, theta] and [theta, cap]. Section 6, "One class of points"."""

    def __init__(self, name):
        data = self.data = read(name)
        unit = 2**data['scale']

        def number(v):
            return Q(v, unit)
        assert data['n'] == N and not data['factors']
        theta, cap = rational(data['theta']), rational(data['cap'])
        assert -1 < theta < cap < 1 and cap >= Q(7915, 10**4)
        self.box = [(Q(-1), theta), (theta, cap)]
        self.count = comb(N, 3)
        self.roots = [gram(A, unit) for A in data['roots']]
        self.split = data['noncontact']  # rows of each matrix that belong to noncontacts, the others to contacts
        assert len(self.split) == len(self.roots)
        assert all(0 < n < len(A) and k + max(n, len(A) - n) <= 13 for k, (A, n) in enumerate(zip(self.roots, self.split)))
        self.zonal = [number(z)**2 for z in data['zonal']]
        assert len(self.zonal) <= 24 and len(data['linear']) == 4
        self.constant = number(data['constant'])
        self.linear = [number(z) for z in data['linear']]
        self.force = [[number(z) for z in v] for v in data['st']]
        assert len(self.force) == len(data['approx']) == 2 and max(map(len, self.force)) <= 24
        # On both intervals h bounds (1 + (1+t) g(t)) f(t) from below up to ep, and q is within er of f'.
        self.radial = []
        for (lo, hi), rec, g in zip(self.box, data['approx'], self.force):
            h, q = ([number(z) for z in rec[k]] for k in ('h', 'q'))
            ep, er = number(rec['ep']), number(rec['er'])
            assert ep >= 0 and er >= 0 and len(h) <= 25 and len(q) <= 24
            self.radial.append((h, q, ep, er))
            left, right = root(2 - 2 * hi, False), root(2 - 2 * lo, True)
            w = 1 - X**2 * Q(1, 2)
            z = (2 * w - hi - lo) * Q(1) / (hi - lo)
            nonnegative(1 + (1 + w) * series(z, g) - X * (series(z, h) - ep), left, right)
            nonnegative(1 - X**3 * (series(z, q) - er), left, right)
            nonnegative(X**3 * (series(z, q) + er) - 1, left, right)

    def rooted(self, u, v, w):
        """The sum of Q_k B_k(u)^T F_k B_k(v)."""
        (t, a, H), (s, b, K) = u, v
        A, B = w - t * s, (1 - t * t) * (1 - s * s)
        R, value = [one, A], 0
        for k, F in enumerate(self.roots):
            if k >= 2:
                R.append(2 * A * R[-1] - B * R[-2])
            p = self.split[k]
            rows, cols = (range(p, len(F)) if c else range(p) for c in (a, b))
            value += R[k] * sum(H[i] * sum(F[r][q] * K[j] for j, q in enumerate(cols)) for i, r in enumerate(rows))
        return value

    def triple(self, j):
        """The function of a triple with j contacts, and the determinant."""
        a, b, c, d = self.linear
        P = -self.constant + a * Q(j, N - 2) + b * int(j == 3) + c * (j * (j - 1) // 2) + d * Q(1, self.count)
        slots, coords = [], []
        for i, x in enumerate((X, Y, Z)):
            contact = int(i >= 3 - j)
            lo, hi = self.box[contact]
            t, y = lo + (hi - lo) * x, 2 * x - 1
            slots.append((t, contact, cheb(y, 12)))
            coords.append(y)
            h, q, ep, er = self.radial[contact]
            own = series(y, h) - ep - 2 * self.rooted(slots[-1], slots[-1], one)
            own -= 2 * sum(z * p for z, p in zip(self.zonal, legendre(t, len(self.zonal))[1:]))
            P += own * Q(1, N - 2)
        for i in range(3):
            h = (i + 1) % 3
            w = slots[(i + 2) % 3][0]
            P -= 2 * self.rooted(slots[i], slots[h], w)
            for x, y in ((i, h), (h, i)):
                g = self.force[slots[x][1]]
                _, q, _, er = self.radial[slots[y][1]]
                P += (w - slots[i][0] * slots[h][0]) * series(coords[x], g) * series(coords[y], q)
                P -= sum(map(abs, g)) * er
        return P, determinant(*(x[0] for x in slots))

    def losses(self, allowances, extra=()):
        """Losses of the classes 0 to 3, and of further functions."""
        out, boxes = [], 0
        for (P, D), a in zip([self.triple(j) for j in range(4)] + list(extra), allowances, strict=True):
            value, n = loss(P + a, D)
            out.append(value + a)
            boxes += n
        return out, boxes

    def base(self):
        return self.count * self.constant - N * sum(self.zonal)


# ---- one marked point: a set of d points and the others --------------------------------------------
class MarkedPoint:
    """Excludes that the products of a point with d others are at least theta, or if exact is false and d = 3, that
    all products except three are at most theta. Section 6, "Degrees"."""

    def __init__(self, name):
        data = read(name)
        self.d, unit = data['d'], 2**data['scale']
        d = self.d
        assert data['n'] == N and d in (3, 8, 9) and data['exact'] == 0 and not data.get('link')
        self.theta, self.cap = a, b = rational(data['theta']), rational(data['cap'])
        assert -1 < a < b < 1 and b >= Q(7915, 10**4)
        # Products: marked point to the set, marked point to the others, two other points.
        self.bounds = [(a if d > 3 else Q(-1), b), (Q(-1), a if d == 3 else b), (Q(-1), b)]
        self.count = [comb(d, 2), d * (N - 1 - d), comb(N - 1 - d, 2), comb(N - 1, 3)]
        assert sum(self.count) == comb(N, 3)

        def number(v):
            return Q(v, unit)
        self.C = [number(v) for v in data['C']]
        self.F = [[gram(A, unit) for A in bank] for bank in data['F']]  # root = marked point, root = other point
        assert len(self.C) == 4 and len(self.F) == 2
        assert all(1 <= len(bank) <= 13 and all(len(bank) - j <= len(M) <= 2 * (len(bank) - j) for j, M in enumerate(bank)) for bank in self.F)
        self.Z = [gram(A, unit) for A in data['Z']]
        assert 1 <= len(self.Z) <= 24 and all(len(A) == 3 for A in self.Z)
        self.lin = {k: [number(v) for v in x] for k, x in data['lin'].items()}
        assert all(1 <= len(self.lin[k]) <= 23 for k in 'abhrosw')

        def approx(pair):
            c, e = pair
            assert e >= 0 and 1 <= len(c) <= 25
            return [number(v) for v in c], number(e)
        self.inv, self.err = approx(data['inverse'])
        self.rad = [approx(v) for v in data['radial']]
        assert len(self.inv) <= 24 and len(self.rad) == 3
        lo, hi = root(2 - 2 * b, False), Fraction(2)
        w = 1 - X**2 * Q(1, 2)
        g = self.coord(w)
        nonnegative(1 - X**3 * (series(g, self.inv) - self.err), lo, hi)
        nonnegative(X**3 * (series(g, self.inv) + self.err) - 1, lo, hi)
        for (h, ep), ends in zip(self.rad, ('rw', 'ow', 'ss')):
            f = 1 - (1 + w) * Q(1, 2) * sum(series(g, self.lin[s]) for s in ends)
            nonnegative(f - X * (series(g, h) - ep), lo, hi)

    def coord(self, t):
        return (2 * t + 1 - self.cap) * Q(1) / (1 + self.cap)

    def z(self, i, j, u):
        return sum(B[i][j] * p + (B[i][i] + B[j][j]) * Q(1, 2 * (N - 1)) for B, p in zip(self.Z, legendre(u, len(self.Z))[1:]))

    def rooted(self, pole, u, v, w, fu, fv):
        a, b = w - u * v, (1 - u * u) * (1 - v * v)
        Qk, g = [one, a], self.F[0 if pole else 1]
        l, r = cheb(self.coord(u), len(g)), cheb(self.coord(v), len(g))
        out = 0
        for k, B in enumerate(g):
            if k >= 2:
                Qk.append(2 * a * Qk[-1] - b * Qk[-2])
            d = len(g) - k
            h = len(B) - d
            A, C = l[:d] + [f * fu for f in l[:h]], r[:d] + [f * fv for f in r[:h]]
            out += Qk[k] * sum(c * sum(x * y for x, y in zip(row, C)) for row, c in zip(B, A))
        return out

    def triple(self, p):
        """p = 0, 1, 2: the marked point and two, one, no points of the set. p = 3: without the marked point."""
        k = [(0, 0, 2), (0, 1, 2), (1, 1, 2), (2, 2, 2)][p]
        variables = (X, Y, Z)
        u = [lo + (hi - lo) * w for (lo, hi), w in zip([self.bounds[t] for t in k], variables)]
        z = [self.coord(v) for v in u]
        B = [Q(1, N - 3)] * 3 if p == 3 else [Q(1, N - 2)] * 2 + [Q(0)]
        P = -self.C[p]
        for j, t in enumerate(k):
            h, ep = self.rad[t]
            P += B[j] * (series(z[j], h) - ep)
            if t == 2:
                extra = series(z[j], [Q(0)] + self.lin['h'])
                P += -B[j] * (extra + self.z(1, 1, u[j])) if p == 3 else extra + self.z(1, 1, u[j]) - self.z(k[0], k[1], u[j])
            else:
                extra = series(2 * variables[j] - 1, [Q(0)] + self.lin['ab'[t]])
                c = N - 1 - self.d - int(t == 1) if k[1 - j] == 0 else -(self.d - int(t == 0))
                P -= B[j] * (c * extra + self.z(2, t, u[j]))
        for i, j, l in [(0, 1, 2), (0, 2, 1), (1, 2, 0)]:
            pole = p != 3 and l == 2

            def flag(y):
                return int(k[y] == 0 if pole else k[y] != 2)
            P -= 2 * self.rooted(pole, u[i], u[j], u[l], flag(i), flag(j))
            for r, s in [(i, j), (j, i)]:
                if B[r]:
                    P -= B[r] * self.rooted(pole, u[r], u[r], one, flag(r), flag(r))
                g = self.lin[('r' if k[r] == 0 else 'o') if pole else ('s' if k[r] == 2 else 'w')]
                P -= (u[l] - u[i] * u[j]) * series(z[r], g) * series(z[s], self.inv)
                P -= self.err * sum(map(abs, g))
        return P, determinant(*u)

    def prove(self):
        """The lower bound for the energy is above U. Returns the number of boxes."""
        value, boxes = sum(r * s for r, s in zip(self.C, self.count)), 0
        for p, m in enumerate(self.count):
            l, n = loss(*self.triple(p))
            value -= m * l
            boxes += n
        assert value > U
        return boxes
